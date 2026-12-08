"""Reviewed adapters for older EI implementations with different gate semantics."""

from __future__ import annotations

import ast
import json
import shutil
import tempfile
from pathlib import Path

from . import regression


def load_registry() -> dict:
    return json.loads(Path(__file__).with_name("reviewed_adapters.json").read_text())


def inspect_reviewed(package: Path) -> dict | None:
    registry = load_registry()
    for spec in registry["entries"]:
        model = package / spec["file"]
        if not model.is_file():
            continue
        try:
            body = regression.function(model.read_text(), spec["function"])
        except (ValueError, SyntaxError):
            continue
        if regression.fingerprint(body) != spec["ast_sha256"]:
            continue
        findings = [f for f in regression.scan_semantic_ei_guards(package)
                    if f["file"] == spec["file"] and f["top_function"] == spec["function"]]
        if (len(findings) != 1 or findings[0]["guard_expr"] != spec["guard_expr"]
                or findings[0]["suggested_guard"] != spec["suggested_guard"]):
            raise ValueError("Reviewed guard is no longer uniquely identified")
        return dict(spec, finding=findings[0])
    return None


def replay_reviewed(package: Path, adapter: dict, image: str, timeout: int) -> dict:
    if inspect_reviewed(package) != adapter:
        raise ValueError("Reviewed adapter no longer matches source")
    audit = ast.parse((package / "audit_bn_cm.py").read_text())
    gates = [ast.unparse(n.value) for n in ast.walk(audit)
             if isinstance(n, ast.keyword) and n.arg == "peel_ok"]
    original = regression.run_audit(package, image, timeout,
                                    trace_module=Path(adapter["file"]).stem,
                                    trace_func=adapter["function"], require_trace=True)
    with tempfile.TemporaryDirectory(prefix="ei-legacy-guard-fix-") as temporary:
        patched = Path(temporary) / "package"
        shutil.copytree(package, patched, ignore=shutil.ignore_patterns("__pycache__"))
        model = patched / adapter["file"]
        model.write_text(regression.patch_semantic_guard(model.read_text(), adapter["finding"]))
        corrected = regression.run_audit(patched, image, timeout,
                                         trace_module=Path(adapter["file"]).stem,
                                         trace_func=adapter["function"], require_trace=True)
    return {"mode": "L2_semantic_ast", "adapter": adapter, "gate_expressions": gates,
            "original": original, "patched": corrected,
            "patch": f"{adapter['function']}: {adapter['guard_expr']} -> {adapter['suggested_guard']}"}
