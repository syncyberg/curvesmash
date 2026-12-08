"""Three-layer (L1 exact AST, L2 semantic AST, L3 independent Decimal) regression audit.

Incorporates lessons from 454 historical CurveSmash BN254 PR reviews:
  - L1: exact AST match on model_bn254_v6.py::EI (buggy, C*F<1e2 fix, or no-cutoff fix).
  - L2: variable/file-name-agnostic semantic AST scan across ALL *.py files detecting
    initial-degree guards `if deg < K: ... exp(-(deg * surv))` (catching variants such as
    PR #6195's model_bn254_macro.py::peel_EI_exact::solve_h or minified/renamed forks).
  - L3: independent 60-digit zero-truncation Decimal reference solver on the candidate's
    live (lf, lg, exc, nf, ng, TEXC_REL) operating point (zero candidate code on host).
  - Auxiliary audits: simulator AW/w_mid, live default-vs-OP parameter mismatch (#5889),
    hardcoded/lax zero-flag checks (#6138/#6270), post-purge tracking caveat (#5707),
    TEXC_REL threshold drift, and clear separation of adjacent non-EI bugs (#5921/#6087).
"""

from __future__ import annotations

import ast
import hashlib
import json
import resource
import shutil
import subprocess
import tempfile
import uuid
from pathlib import Path

from . import percolation_ref

MODEL = "model_bn254_v6.py"
TRACE_PREFIX = "EI_AUDIT_TRACE:"


def _make_runner(module_stem: str = "model_bn254_v6", func_name: str = "EI") -> str:
    return (
        "import importlib, json, runpy, sys\n"
        f"mod = importlib.import_module({module_stem!r})\n"
        f"original = getattr(mod, {func_name!r}, None)\n"
        "if callable(original):\n"
        "    def traced(*args, **kwargs):\n"
        "        result = original(*args, **kwargs)\n"
        "        event = dict(args=args, kwargs=kwargs, texc_rel=getattr(mod, 'TEXC_REL', None), result=result)\n"
        "        print('EI_AUDIT_TRACE:' + json.dumps(event), file=sys.stderr, flush=True)\n"
        "        return result\n"
        f"    setattr(mod, {func_name!r}, traced)\n"
        "runpy.run_path('audit_bn_cm.py', run_name='__main__')\n"
    )


def function(source: str, name: str):
    matches = [node for node in ast.parse(source).body
               if isinstance(node, ast.FunctionDef) and node.name == name]
    if len(matches) != 1:
        raise ValueError(f"Expected exactly one {name} function")
    return matches[0]


def fingerprint(node) -> str:
    return hashlib.sha256(ast.dump(node, include_attributes=False).encode()).hexdigest()


def patch_guard(source: str) -> str:
    body = function(source, "EI")
    target = ast.dump(ast.parse("C < 1e2", mode="eval").body, include_attributes=False)
    guards = [node for node in ast.walk(body) if isinstance(node, ast.If)
              and ast.dump(node.test, include_attributes=False) == target]
    if len(guards) != 1:
        raise ValueError("Known EI guard is not unique")
    node = guards[0].test
    lines = source.encode().splitlines(keepends=True)
    start = sum(map(len, lines[:node.lineno - 1])) + node.col_offset
    end = sum(map(len, lines[:node.end_lineno - 1])) + node.end_col_offset
    result = source.encode()[:start] + b"C * F < 1e2" + source.encode()[end:]
    return result.decode()


def _remove_guard_ast(source: str) -> str:
    """Return baseline source with `if C < 1e2:` wrapper replaced by its unconditional body."""
    body = function(source, "EI")
    target = ast.dump(ast.parse("C < 1e2", mode="eval").body, include_attributes=False)
    guards = [node for node in ast.walk(body) if isinstance(node, ast.If)
              and ast.dump(node.test, include_attributes=False) == target]
    if len(guards) != 1:
        raise ValueError("Known EI guard is not unique")
    node = guards[0]
    lines = source.encode().splitlines(keepends=True)
    start = sum(map(len, lines[:node.lineno - 1])) + node.col_offset
    end = sum(map(len, lines[:node.end_lineno - 1])) + node.end_col_offset
    replacement = ast.unparse(node.body[0]).encode()
    return (source.encode()[:start] + replacement + source.encode()[end:]).decode()


def _flatten_mul(expr: ast.AST) -> tuple[bool, list[ast.AST]]:
    """Extract (is_negated, multiplicative_factors) from an expression like `-C * F` or `-(c * omh)`."""
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.USub):
        neg, factors = _flatten_mul(expr.operand)
        return (not neg), factors
    if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.Mult):
        n1, f1 = _flatten_mul(expr.left)
        n2, f2 = _flatten_mul(expr.right)
        return (n1 ^ n2), f1 + f2
    return False, [expr]


def _is_exp_call(node: ast.AST) -> bool:
    if not isinstance(node, ast.Call) or len(node.args) != 1:
        return False
    fn = node.func
    if isinstance(fn, ast.Name) and fn.id == "exp":
        return True
    if isinstance(fn, ast.Attribute) and fn.attr == "exp":
        return True
    return False


def _extract_upper_bound_guard(test: ast.AST) -> tuple[ast.AST, str, float] | None:
    """Match `expr < K`, `expr <= K`, `K > expr`, or `K >= expr` for numeric constant K >= 1."""
    if not isinstance(test, ast.Compare) or len(test.ops) != 1 or len(test.comparators) != 1:
        return None
    left, op, right = test.left, test.ops[0], test.comparators[0]
    if isinstance(op, (ast.Lt, ast.LtE)) and isinstance(right, ast.Constant) and isinstance(right.value, (int, float)) and not isinstance(right.value, bool):
        if float(right.value) >= 1.0:
            return left, ("<" if isinstance(op, ast.Lt) else "<="), float(right.value)
    if isinstance(op, (ast.Gt, ast.GtE)) and isinstance(left, ast.Constant) and isinstance(left.value, (int, float)) and not isinstance(left.value, bool):
        if float(left.value) >= 1.0:
            return right, ("<" if isinstance(op, ast.Gt) else "<="), float(left.value)
    return None


def _is_numeric_constant(node: ast.AST) -> bool:
    return isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and not isinstance(node.value, bool)


def scan_semantic_ei_guards(candidate: Path) -> list[dict]:
    """L2 scanner: inspect ALL *.py files for initial-degree guards `if deg < K: ... exp(-(deg * surv))`.

    Catches both V109/V112 (`model_bn254_v6.py::EI`, `if C<1e2: B+=H*exp(-C*F)`) and
    independent implementations such as PR #6195 (`model_bn254_macro.py::peel_EI_exact::solve_h`,
    `if c < 100.0: total += wt * exp(-c * omh)`), while ignoring properly guarded expressions
    (`if C * F < 1e2`) and single-factor guards (`if B < 1e2: ... exp(-B)`).
    """
    findings: list[dict] = []
    for py_file in sorted(candidate.glob("*.py")):
        try:
            src = py_file.read_text()
            tree = ast.parse(src)
        except (OSError, SyntaxError, UnicodeDecodeError):
            continue

        def visit_fn(node: ast.AST, stack: list[str]):
            for child in ast.iter_child_nodes(node):
                if isinstance(child, ast.FunctionDef):
                    visit_fn(child, stack + [child.name])
                elif isinstance(child, ast.If):
                    parsed = _extract_upper_bound_guard(child.test)
                    if parsed is not None:
                        guard_lhs, op_str, bound_val = parsed
                        _, guard_factors = _flatten_mul(guard_lhs)
                        guard_dumps = [ast.dump(f, include_attributes=False) for f in guard_factors]
                        for sub in ast.walk(ast.Module(body=child.body, type_ignores=[])):
                            if not _is_exp_call(sub):
                                continue
                            is_neg, exp_factors = _flatten_mul(sub.args[0])
                            if not is_neg or len(exp_factors) < 2:
                                continue
                            exp_dumps = [ast.dump(f, include_attributes=False) for f in exp_factors]
                            # Require every guard factor to appear in exp_factors, leaving >=1
                            # non-constant survival factor unguarded!
                            remaining = list(exp_dumps)
                            remaining_nodes = list(exp_factors)
                            matched_all = True
                            for gd in guard_dumps:
                                if gd in remaining:
                                    idx = remaining.index(gd)
                                    remaining.pop(idx)
                                    remaining_nodes.pop(idx)
                                else:
                                    matched_all = False
                                    break
                            surv_nodes = [n for n in remaining_nodes if not _is_numeric_constant(n)]
                            if matched_all and surv_nodes:
                                full_mag = " * ".join(f"({ast.unparse(f)})" if isinstance(f, (ast.BinOp, ast.UnaryOp)) else ast.unparse(f)
                                                      for f in exp_factors)
                                # Preserve original numeric literal text for minimal patch
                                orig_test = ast.unparse(child.test)
                                rhs_text = ast.unparse(child.test.comparators[0]) if isinstance(child.test.ops[0], (ast.Lt, ast.LtE)) else ast.unparse(child.test.left)
                                suggested = f"{full_mag} {op_str} {rhs_text}"
                                findings.append({
                                    "file": py_file.name,
                                    "top_function": stack[0] if stack else None,
                                    "function_path": ".".join(stack) if stack else "<module>",
                                    "lineno": child.test.lineno,
                                    "col_offset": child.test.col_offset,
                                    "end_lineno": child.test.end_lineno,
                                    "end_col_offset": child.test.end_col_offset,
                                    "guard_expr": orig_test,
                                    "guard_bound": bound_val,
                                    "exp_call": ast.unparse(sub),
                                    "unguarded_factors": [ast.unparse(n) for n in surv_nodes],
                                    "suggested_guard": suggested,
                                })
                                break
                    visit_fn(child, stack)
                else:
                    visit_fn(child, stack)

        visit_fn(tree, [])
    return findings


def patch_semantic_guard(source: str, finding: dict) -> str:
    """Apply a surgical byte-offset guard replacement for an L2 semantic finding."""
    raw = source.encode()
    lines = raw.splitlines(keepends=True)
    start = sum(map(len, lines[:finding["lineno"] - 1])) + finding["col_offset"]
    end = sum(map(len, lines[:finding["end_lineno"] - 1])) + finding["end_col_offset"]
    return (raw[:start] + finding["suggested_guard"].encode() + raw[end:]).decode()


def _extract_fn_defaults(fn_node: ast.FunctionDef) -> dict:
    """Extract literal default keyword arguments from a function definition (e.g. Lf, Lg, Nf, Ng, excess, t_dense)."""
    args = fn_node.args
    names = [a.arg for a in args.args]
    defaults = args.defaults
    offset = len(names) - len(defaults)
    out = {}
    for name, val in zip(names[offset:], defaults):
        try:
            out[name] = ast.literal_eval(val)
        except (ValueError, TypeError):
            pass
    return out


def inspect_simulator_and_adjacent(candidate: Path, baseline: Path, op: dict) -> dict:
    """Inspect middle-prime simulator flags, default-vs-OP mismatch (#5889), fake-zero flags
    (#6138/#6270), and separate adjacent non-EI patterns (#5921/#6087)."""
    sim_info: dict = {
        "status": "not_found",
        "files_checked": [],
        "aw_constants": [],
        "t_dense_defaults": [],
        "live_defaults": {},
        "live_param_mismatch": False,
        "live_param_diffs": {},
        "suspicious_zero_flags": [],
        "w_mid_present": False,
        "post_purge_caveat_pr5707": (
            "Static w_mid=0 or lowered AW alone does not verify full purge/trim/merge/export "
            "tracking (see historical PR #5707); full multi-scale stochastic replay is outside this audit."
        ),
    }
    adjacent_notes: list[str] = []

    for py_file in sorted(candidate.glob("*.py")):
        try:
            src = py_file.read_text()
            tree = ast.parse(src)
        except (OSError, SyntaxError, UnicodeDecodeError):
            continue

        # Check adjacent lower-band hardcoded h=0.4 (including minified `.4`) in descent files (#5921/#6087) — kept strictly separate from EI!
        if "descent" in py_file.name and "peel_h" in src:
            has_const_04 = any(
                isinstance(n, ast.Constant)
                and not isinstance(n.value, bool)
                and isinstance(n.value, (int, float))
                and abs(float(n.value) - 0.4) < 1e-12
                for n in ast.walk(tree)
            )
            if has_const_04:
                adjacent_notes.append(
                    f"{py_file.name}: contains lower-band hardcoded 0.4 alongside peel_h "
                    "(separate log-availability assumption per PR #5921/#6087, distinct from the EI C<100 guard bug)."
                )

        # Look for simulator / w_mid / AW / t_dense patterns across all .py files
        has_sim_markers = any(tok in src for tok in ("verify_live_filtsim", "t_dense", "w_mid_prod_per_side_zero", "w_mid"))
        if not has_sim_markers:
            continue
        sim_info["files_checked"].append(py_file.name)

        if "w_mid" in src:
            sim_info["w_mid_present"] = True

        for node in ast.walk(tree):
            if isinstance(node, ast.FunctionDef):
                defs = _extract_fn_defaults(node)
                if "t_dense" in defs:
                    sim_info["t_dense_defaults"].append({"file": py_file.name, "function": node.name, "t_dense": defs["t_dense"]})
                if "filtsim" in node.name or {"Lf", "Lg", "excess"}.issubset(defs.keys()) or {"lf", "lg", "excess"}.issubset(defs.keys()):
                    fn_defaults = {
                        k: v for k, v in defs.items() if k in {"Lf", "Lg", "lf", "lg", "Nf", "Ng", "excess", "exc", "t_dense"}
                    }
                    # Extract AW constants and body-hardcoded legacy defaults (e.g. `u,v,Cf,Cg,Bd=64.,64.,373.92,462.41,.105 if ...`)
                    for sub in ast.walk(node):
                        if (isinstance(sub, ast.Assign) and isinstance(sub.value, ast.Constant)
                                and isinstance(sub.value.value, (int, float))
                                and any(isinstance(t, ast.Name) and t.id == "AW" for t in sub.targets)):
                            sim_info["aw_constants"].append(sub.value.value)
                        if (isinstance(sub, ast.Assign) and isinstance(sub.value, ast.Tuple)
                                and len(sub.targets) == 1 and isinstance(sub.targets[0], ast.Tuple)
                                and len(sub.targets[0].elts) == len(sub.value.elts)):
                            alias_map = {"u": "Lf", "v": "Lg", "Lf": "Lf", "Lg": "Lg", "lf": "lf", "lg": "lg",
                                         "Cf": "Nf", "Cg": "Ng", "Nf": "Nf", "Ng": "Ng", "Bd": "excess", "excess": "excess"}
                            for t_el, v_el in zip(sub.targets[0].elts, sub.value.elts):
                                if not (isinstance(t_el, ast.Name) and t_el.id in alias_map):
                                    continue
                                lit = None
                                if _is_numeric_constant(v_el):
                                    lit = float(v_el.value)
                                elif isinstance(v_el, ast.IfExp):
                                    if _is_numeric_constant(v_el.body):
                                        lit = float(v_el.body.value)
                                    elif _is_numeric_constant(v_el.orelse):
                                        lit = float(v_el.orelse.value)
                                if lit is not None:
                                    fn_defaults.setdefault(alias_map[t_el.id], lit)
                    sim_info["live_defaults"][f"{py_file.name}:{node.name}"] = fn_defaults
                    # Check exact AST match with baseline verify_live_filtsim_z6 when applicable
                    if node.name == "verify_live_filtsim_z6" and (baseline / "verify_bn254_v6.py").exists():
                        try:
                            old_node = function((baseline / "verify_bn254_v6.py").read_text(), "verify_live_filtsim_z6")
                            sim_info["same_function_as_baseline"] = (fingerprint(node) == fingerprint(old_node))
                        except (ValueError, SyntaxError):
                            pass

            # Detect hardcoded w_mid_prod_per_side_zero = True (#6138) or lax w_mid < 0.25 (#6270)
            if isinstance(node, ast.Assign):
                for t in node.targets:
                    if isinstance(t, ast.Name) and "w_mid" in t.id and "zero" in t.id:
                        val_str = ast.unparse(node.value)
                        if isinstance(node.value, ast.Constant) and node.value.value is True:
                            sim_info["suspicious_zero_flags"].append(
                                f"{py_file.name}:{node.lineno}: hardcoded `{t.id} = True` (cf. PR #6138)"
                            )
                        elif "<" in val_str and ("0.25" in val_str or ".25" in val_str):
                            sim_info["suspicious_zero_flags"].append(
                                f"{py_file.name}:{node.lineno}: lax zero flag `{t.id} = {val_str}` (cf. PR #6270)"
                            )
            if isinstance(node, ast.keyword) and node.arg and "w_mid" in node.arg and "zero" in node.arg:
                val_str = ast.unparse(node.value)
                if isinstance(node.value, ast.Constant) and node.value.value is True:
                    sim_info["suspicious_zero_flags"].append(
                        f"{py_file.name}:{node.lineno}: hardcoded `{node.arg}=True` (cf. PR #6138)"
                    )
                elif "<" in val_str and ("0.25" in val_str or ".25" in val_str):
                    sim_info["suspicious_zero_flags"].append(
                        f"{py_file.name}:{node.lineno}: lax zero flag `{node.arg}={val_str}` (cf. PR #6270)"
                    )

    # Compare simulator live defaults against declared OP (#5889 check)
    for fn_key, defs in sim_info["live_defaults"].items():
        diffs = {}
        for sim_k, op_k in (("Lf", "lf"), ("lf", "lf"), ("Lg", "lg"), ("lg", "lg"), ("excess", "exc"), ("exc", "exc")):
            if sim_k in defs and op_k in op and defs[sim_k] != op[op_k]:
                diffs[op_k] = {"simulator_default": defs[sim_k], "op_claimed": op[op_k]}
        if diffs:
            sim_info["live_param_mismatch"] = True
            sim_info["live_param_diffs"][fn_key] = diffs

    if sim_info["files_checked"]:
        sim_info["status"] = "static_only_not_full_filtsim_replay"
    sim_info["adjacent_non_ei_notes"] = adjacent_notes
    return sim_info


def inspect_source(candidate: Path, baseline: Path) -> dict:
    before = (baseline / MODEL).read_text()
    old_fp = fingerprint(function(before, "EI"))
    fixed_fp = fingerprint(function(patch_guard(before), "EI"))
    no_cutoff_fp = fingerprint(function(_remove_guard_ast(before), "EI"))

    cand_model = candidate / MODEL
    new_fp = None
    relation = "ei_changed_requires_review"
    op: dict = {}
    threshold = None
    model_file_used = None

    if cand_model.exists():
        after = cand_model.read_text()
        model_file_used = MODEL
        try:
            new_fp = fingerprint(function(after, "EI"))
            relation = (
                "same_buggy_ei" if new_fp == old_fp else
                "known_fixed_ei" if new_fp == fixed_fp else
                "known_fixed_ei_no_cutoff" if new_fp == no_cutoff_fp else
                "ei_changed_requires_review"
            )
        except (ValueError, SyntaxError):
            relation = "ei_changed_requires_review"

    # Extract OP and TEXC_REL from model_bn254_v6.py (or fallback to any model_*.py if renamed)
    search_files = [cand_model] if cand_model.exists() else sorted(candidate.glob("model_*.py"))
    for mf in search_files:
        try:
            tree = ast.parse(mf.read_text())
        except (OSError, SyntaxError, UnicodeDecodeError):
            continue
        for node in tree.body:
            if not isinstance(node, ast.Assign):
                continue
            names = [target.id for target in node.targets if isinstance(target, ast.Name)]
            if "TEXC_REL" in names and threshold is None:
                try:
                    threshold = ast.literal_eval(node.value)
                except (ValueError, TypeError):
                    pass
            if "OP" in names and isinstance(node.value, ast.Call) and not op:
                model_file_used = model_file_used or mf.name
                for keyword in node.value.keywords:
                    if keyword.arg in {"lf", "lg", "exc", "W"}:
                        try:
                            op[keyword.arg] = ast.literal_eval(keyword.value)
                        except (ValueError, TypeError):
                            pass

    semantic_findings = scan_semantic_ei_guards(candidate)
    simulator = inspect_simulator_and_adjacent(candidate, baseline, op)

    return {
        "ei_relation": relation,
        "ei_ast_sha256": new_fp,
        "baseline_ei_ast_sha256": old_fp,
        "model_file": model_file_used,
        "operation": op,
        "texc_rel_literal": threshold,
        "semantic_ei_findings": semantic_findings,
        "simulator": simulator,
    }


def image_identity(image: str) -> dict:
    if not shutil.which("docker"):
        raise RuntimeError("Docker is required for dynamic replay; use --static-only for source inspection")
    proc = subprocess.run(["docker", "image", "inspect", image], capture_output=True, text=True, timeout=20)
    if proc.returncode:
        raise RuntimeError("Docker daemon or pinned Python image is unavailable; no host execution fallback")
    entry = json.loads(proc.stdout)[0]
    return {"requested": image, "id": entry["Id"], "repo_digests": entry.get("RepoDigests", [])}


def run_audit(
    package: Path,
    image: str,
    timeout: int = 180,
    trace_module: str = "model_bn254_v6",
    trace_func: str = "EI",
    require_trace: bool = True,
) -> dict:
    name = "ei-audit-" + uuid.uuid4().hex[:16]
    runner = _make_runner(trace_module, trace_func)
    command = ["docker", "run", "--rm", "--pull=never", "--name", name,
               "--network=none", "--read-only", "--cap-drop=ALL",
               "--security-opt=no-new-privileges", "--pids-limit=64",
               "--memory=2g", "--cpus=2", "--user=65534:65534",
               "--tmpfs=/tmp:rw,noexec,nosuid,size=64m", "--log-driver=none",
               "--mount", f"type=bind,src={package.resolve()},dst=/work,readonly",
               "--workdir=/work", "--env=PYTHONDONTWRITEBYTECODE=1",
               "--env=HOME=/tmp", "--env=PYTHONHASHSEED=0", "--interactive",
               image, "python", "-c", runner]

    def limit_logs():
        resource.setrlimit(resource.RLIMIT_FSIZE, (4 * 1024 * 1024, 4 * 1024 * 1024))

    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        try:
            proc = subprocess.run(command, input=b"{}\n", stdout=out, stderr=err,
                                  timeout=timeout, preexec_fn=limit_logs)
        finally:
            subprocess.run(["docker", "rm", "-f", name], capture_output=True, timeout=20)
        out.seek(0)
        err.seek(0)
        stdout, stderr = out.read().decode(), err.read().decode()
    try:
        payload = json.loads(stdout)
    except json.JSONDecodeError as exc:
        raise RuntimeError(f"Audit produced no valid JSON (rc={proc.returncode}): {stderr[-2000:]}") from exc
    checks = payload.get("checks", {})
    if (not checks or "peel_ok" not in checks or any(type(v) is not bool for v in checks.values())
            or payload.get("all_ok") is not all(checks.values())):
        raise ValueError("Audit output schema or check consistency changed")

    traces = [json.loads(line[len(TRACE_PREFIX):]) for line in stderr.splitlines()
              if line.startswith(TRACE_PREFIX)]
    la_peel = (payload.get("la") or {}).get("peel")
    matched = [t for t in traces if t.get("result") == la_peel]
    ei_call = None
    if matched:
        # Deduplicate identical calls (in case audit_bn_cm calls compute_ledger twice with identical inputs)
        unique_calls = {json.dumps({"a": m["args"], "k": m["kwargs"], "t": m["texc_rel"]}, sort_keys=True): m for m in matched}
        if len(unique_calls) != 1:
            raise ValueError("Multiple distinct live EI calls matched la.peel; cannot disambiguate inputs")
        ei_call = next(iter(unique_calls.values()))
    elif require_trace:
        raise ValueError("Could not confirm a live EI call matching the audit ledger")

    return {
        "returncode": proc.returncode,
        "all_ok": payload["all_ok"],
        "failed_checks": [k for k, v in checks.items() if not v],
        "checks": checks,
        "la_peel": la_peel,
        "ei_call": ei_call,
        "trace_count": len(traces),
        "geometry": payload.get("geometry"),
        "ledger": payload.get("ledger"),
        "op": payload.get("op"),
        "stderr": stderr,
    }


def replay_pair(package: Path, image: str, timeout: int = 180) -> dict:
    original = run_audit(package, image, timeout)
    with tempfile.TemporaryDirectory(prefix="ei-guard-fix-") as temporary:
        patched = Path(temporary) / "package"
        shutil.copytree(package, patched, ignore=shutil.ignore_patterns("__pycache__"))
        model = patched / MODEL
        source = model.read_text()
        model.write_text(patch_guard(source))
        modified = run_audit(patched, image, timeout)
    return {
        "mode": "L1_exact_ast",
        "original": original,
        "patched": modified,
        "patch": "EI: C < 1e2 -> C * F < 1e2",
    }


def replay_semantic_pair(package: Path, finding: dict, image: str, timeout: int = 180) -> dict:
    """Controlled before/after Docker replay for an L2 semantic finding (any filename/function)."""
    mod_stem = Path(finding["file"]).stem
    fn_name = finding["top_function"] or "EI"
    original = run_audit(package, image, timeout, trace_module=mod_stem, trace_func=fn_name, require_trace=False)
    with tempfile.TemporaryDirectory(prefix="ei-semantic-fix-") as temporary:
        patched = Path(temporary) / "package"
        shutil.copytree(package, patched, ignore=shutil.ignore_patterns("__pycache__"))
        target = patched / finding["file"]
        target.write_text(patch_semantic_guard(target.read_text(), finding))
        modified = run_audit(patched, image, timeout, trace_module=mod_stem, trace_func=fn_name, require_trace=False)
    return {
        "mode": "L2_semantic_ast",
        "finding": finding,
        "original": original,
        "patched": modified,
        "patch": f"{finding['file']}:{finding['lineno']} {finding['guard_expr']} -> {finding['suggested_guard']}",
    }


def classify(pair: dict) -> str:
    original, patched = pair["original"], pair["patched"]
    if original["returncode"] != 0 or original["all_ok"] is not True:
        return "original_audit_failed_requires_review"
    if original.get("ei_call") is None or patched.get("ei_call") is None:
        return "inputs_changed_requires_review"
    for key in ("args", "kwargs", "texc_rel"):
        if original["ei_call"][key] != patched["ei_call"][key]:
            return "inputs_changed_requires_review"

    is_semantic = pair.get("mode") == "L2_semantic_ast"
    prefix = "semantic_bug_reproduced" if is_semantic else "same_bug_reproduced"

    if not patched["checks"]["peel_ok"] and patched["returncode"] != 0:
        if original["la_peel"] == patched["la_peel"]:
            return "inconsistent_gate_requires_review"
        if patched["failed_checks"] == ["peel_ok"]:
            return prefix
        return f"{prefix}_with_other_failures"
    if patched["checks"]["peel_ok"] and patched["returncode"] == 0 and patched["all_ok"]:
        return "bug_present_but_corrected_gate_passes"
    return "patched_audit_requires_review"


def verdict_exit_code(verdict: str) -> int:
    """Shared exit-code contract across single-leader and batch audits:
    1 = reproduced bug or L3 gate failure, 0 = recognized clean fix/pass, 2 = unresolved/review."""
    if (verdict.startswith(("same_bug_reproduced", "semantic_bug_reproduced"))
            or verdict == "independent_l3_discrepancy_fails_gate"):
        return 1
    if verdict in {"known_guard_fix_present", "bug_present_but_corrected_gate_passes"}:
        return 0
    return 2


def aggregate_exit_code(results: list[dict]) -> int:
    codes = {verdict_exit_code(r["verdict"]) for r in results}
    return 1 if 1 in codes else 2 if 2 in codes or not codes else 0


def tool_sha256(package_dir: Path | None = None) -> dict[str, str]:
    """Deterministic SHA-256 inventory of all audit code and reviewed registry JSON files."""
    base = package_dir or Path(__file__).parent
    return {
        p.name: hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted(base.iterdir())
        if p.is_file() and p.suffix in {".py", ".json"}
    }


def cross_check_l3(run_result: dict, fallback_op: dict | None = None, fallback_texc: float | None = None) -> dict:
    """Layer 3 (L3): independent 60-digit zero-truncation Decimal check on live audit inputs.

    Operates purely on JSON scalar numbers emitted by the sandboxed run (never imports candidate code).
    """
    ei_call = run_result.get("ei_call") or {}
    args = ei_call.get("args") or []
    kwargs = ei_call.get("kwargs") or {}
    geom = run_result.get("geometry") or {}
    op = run_result.get("op") or fallback_op or {}

    lf = args[0] if len(args) >= 1 else kwargs.get("lf", op.get("lf"))
    lg = args[1] if len(args) >= 2 else kwargs.get("lg", op.get("lg"))
    exc = args[2] if len(args) >= 3 else kwargs.get("exc", op.get("exc"))
    nf = kwargs.get("nf", geom.get("nf_rel"))
    ng = kwargs.get("ng", geom.get("ng_rel"))
    texc = ei_call.get("texc_rel") if ei_call.get("texc_rel") is not None else fallback_texc
    reported = run_result.get("la_peel") or {}

    if any(v is None for v in (lf, lg, exc, nf, ng, texc)) or "h" not in reported:
        return {"status": "skipped_missing_inputs"}

    ref = percolation_ref.solve_ei_reference(
        float(lf), float(lg), float(exc), float(nf), float(ng), float(texc)
    )
    rep_omh = 1.0 - float(reported["h"])
    ref_omh = ref["one_minus_h"]
    omh_ratio = (rep_omh / ref_omh) if ref_omh > 0 else None
    rep_ec = reported.get("exc_crit")
    ec_ratio = (ref["exc_crit"] / float(rep_ec)) if (rep_ec and float(rep_ec) > 0 and ref["exc_crit"]) else None
    abs_diff_h = abs(float(reported["h"]) - ref["h"])
    abs_diff_surp = abs(float(reported["surplus_u"]) - ref["surplus_u"]) if "surplus_u" in reported else None

    if abs_diff_h < 1e-5 and bool(reported.get("stalls")) == ref["stalls"]:
        status = "matches_zero_truncation_reference"
    elif (not reported.get("stalls")) and (not ref["peel_ok_reference"]) and omh_ratio is not None and omh_ratio > 1.5:
        status = "optimistic_discrepancy_fails_reference_gate"
    elif omh_ratio is not None and omh_ratio > 1.5 and ref["peel_ok_reference"]:
        status = "optimistic_discrepancy_within_gate"
    else:
        status = "diverges_requires_review"

    return {
        "status": status,
        "inputs": {"lf": lf, "lg": lg, "exc": exc, "nf": nf, "ng": ng, "texc_rel": texc},
        "reported_peel": reported,
        "reference_60digit": ref,
        "abs_diff_h": abs_diff_h,
        "abs_diff_surplus_u": abs_diff_surp,
        "one_minus_h_inflation_ratio": omh_ratio,
        "exc_crit_ratio": ec_ratio,
    }


def inspect_threshold_drift(
    baseline_texc: float | None,
    candidate_texc: float | None,
    original_peel: dict | None,
    patched_peel: dict | None = None,
) -> dict:
    """Track TEXC_REL drift relative to baseline and surplus_u / TEXC_REL ratios."""
    drift: dict = {
        "baseline_texc_rel": baseline_texc,
        "candidate_texc_rel": candidate_texc,
        "texc_rel_changed": (baseline_texc is not None and candidate_texc is not None and candidate_texc != baseline_texc),
        "texc_rel_relaxed": (baseline_texc is not None and candidate_texc is not None and candidate_texc < baseline_texc),
    }
    if candidate_texc and candidate_texc > 0:
        if original_peel and "surplus_u" in original_peel:
            drift["original_surplus_over_texc_rel"] = float(original_peel["surplus_u"]) / float(candidate_texc)
        if patched_peel and "surplus_u" in patched_peel:
            drift["patched_surplus_over_texc_rel"] = float(patched_peel["surplus_u"]) / float(candidate_texc)
            drift["patched_below_texc_rel"] = float(patched_peel["surplus_u"]) < float(candidate_texc)
            drift["patched_below_10x_texc_rel"] = float(patched_peel["surplus_u"]) <= 10.0 * float(candidate_texc)
    return drift
