"""Audit a frozen set of BN254 GT-DLP submissions without modifying their source snapshots."""

from __future__ import annotations

import argparse
import concurrent.futures
import datetime as dt
import hashlib
import json
import math
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

from . import adapters, regression, reporting, source
from .__main__ import BASELINE, DEFAULT_IMAGE, ROOT, save

OBSERVATION_LABELS = reporting.OBSERVATION_LABELS
verdict_exit_code = regression.verdict_exit_code
aggregate_exit_code = regression.aggregate_exit_code


def select_submissions(catalog: dict, ids: list[str], all_valid: bool) -> list[dict]:
    """Reuse the identity, completeness, score, and status validation of the primary leader tool."""
    source.select_leaders(catalog["benchmark"], catalog)
    rows = catalog["submissions"]
    if len({r["id"] for r in rows}) != len(rows):
        raise ValueError("Duplicate submission IDs in catalog")
    if all_valid:
        selected = [r for r in rows if (r.get("judgment") or {}).get("valid") is True
                    and r.get("status") in {"review", "accepted", "approved", "published"}]
    else:
        requested = set(ids)
        selected = [r for r in rows if r["id"] in requested]
        if {r["id"] for r in selected} != requested:
            raise ValueError("A requested submission is missing from the frozen catalog")
    if not selected:
        raise ValueError("No submissions selected")
    for row in selected:
        if not re.fullmatch(r"[0-9a-fA-F-]{36}", row["id"]):
            raise ValueError("Unsupported submission ID")
        if not re.fullmatch(r"[0-9a-f]{40}", row.get("evaluatedCommitSha") or ""):
            raise ValueError("Selected submission has no immutable evaluated commit")
    return sorted(selected, key=lambda r: (r.get("createdAt") or "", r["id"]))


def verify_snapshot(directory: Path, manifest: dict, commit: str) -> None:
    if manifest.get("commit") != commit:
        raise ValueError("Snapshot commit mismatch")
    if set(p.name for p in directory.iterdir()) != set(manifest["files"]):
        raise ValueError("Snapshot file set changed")
    for name, expected in manifest["files"].items():
        data = (directory / name).read_bytes()
        if (len(data) != expected["size"]
                or hashlib.sha256(data).hexdigest() != expected["sha256"]
                or source.git_blob_sha(data) != expected["git_sha"]):
            raise ValueError(f"Snapshot integrity failure: {name}")


def get_snapshot(row: dict, cache: Path) -> tuple[Path, dict]:
    parent = cache / row["evaluatedCommitSha"]
    directory = parent / "snapshot"
    manifest_path = parent / "snapshot-manifest.json"
    if directory.exists() or manifest_path.exists():
        if not directory.exists() or not manifest_path.exists():
            raise ValueError("Incomplete cached snapshot; use a fresh cache directory")
        manifest = json.loads(manifest_path.read_text())
    else:
        parent.mkdir(parents=True, exist_ok=True)
        manifest = source.download_snapshot(row, directory)
    verify_snapshot(directory, manifest, row["evaluatedCommitSha"])
    return directory, manifest


def finite(value) -> bool:
    return isinstance(value, (int, float)) and not isinstance(value, bool) and math.isfinite(value)


def reviewed_scope(row: dict, manifest: dict) -> dict | None:
    """Reuse a manual scope review only for its exact commit and complete file hashes."""
    registry = json.loads(Path(__file__).with_name("reviewed_scope.json").read_text())
    for entry in registry["entries"]:
        if (entry["submission_id"] == row["id"]
                and entry["commit"] == row["evaluatedCommitSha"]
                and entry["path"] == manifest["path"]
                and entry["files_sha256"] == {
                    name: info["sha256"] for name, info in manifest["files"].items()}):
            return entry
    return None


def impact_metrics(pair: dict) -> dict:
    """Measure changes in the submitted model at unchanged parameters; never infer a repaired attack score."""
    before, after = pair["original"], pair["patched"]
    old, new = before.get("la_peel") or {}, after.get("la_peel") or {}
    call = after.get("ei_call") or {}
    inputs = call.get("args") or []
    kwargs = call.get("kwargs") or {}
    texc = call.get("texc_rel")
    result = {
        "original_peel": old,
        "corrected_peel": new,
        "live_inputs": call,
        "original_checks": len(before.get("checks", {})),
        "corrected_failed_checks": after.get("failed_checks", []),
        "gate_expressions": pair.get("gate_expressions"),
        "gate_scope": pair.get("adapter", {}).get("gate_scope", "EI surplus and excess gate"),
        "repaired_score": None,
        "original_ledger": before.get("ledger"),
        "corrected_ledger": after.get("ledger"),
    }
    old_claim = (before.get("ledger") or {}).get("claim")
    new_claim = (after.get("ledger") or {}).get("claim")
    if finite(old_claim) and finite(new_claim):
        result["unretuned_ledger_claim_delta"] = new_claim - old_claim
    if finite(old.get("h")) and finite(new.get("h")):
        old_survival, new_survival = 1 - old["h"], 1 - new["h"]
        result.update(
            original_survival=old_survival,
            corrected_survival=new_survival,
            survival_inflation=(old_survival / new_survival if new_survival > 0 else None),
        )
    if finite(old.get("surplus_u")) and finite(new.get("surplus_u")):
        result["surplus_delta"] = new["surplus_u"] - old["surplus_u"]
        result["surplus_inflation"] = old["surplus_u"] / new["surplus_u"] if new["surplus_u"] > 0 else None
    if finite(texc) and texc > 0 and finite(new.get("surplus_u")):
        result["stall_threshold"] = 10 * texc
        result["corrected_surplus_over_stall_threshold"] = new["surplus_u"] / (10 * texc)
    exc_actual = inputs[2] if len(inputs) >= 3 else kwargs.get("exc")
    if finite(exc_actual) and finite(new.get("exc_crit")):
        result["actual_excess"] = exc_actual
        result["corrected_critical_excess_minus_actual"] = new["exc_crit"] - exc_actual
    if finite(old.get("exc_crit")) and old["exc_crit"] > 0 and finite(new.get("exc_crit")):
        result["critical_excess_ratio"] = new["exc_crit"] / old["exc_crit"]
    return result


def classify_impact(pair: dict) -> tuple[str, str]:
    """Describe observed effects without overriding the shared regression.classify verdict."""
    verdict = regression.classify(pair)
    if verdict.startswith(("same_bug_reproduced", "semantic_bug_reproduced")):
        return "affected_gate_failure", verdict
    if verdict == "bug_present_but_corrected_gate_passes":
        return "bug_present_gate_passes", verdict
    if verdict == "original_audit_failed_requires_review":
        return verdict, verdict
    after = pair["patched"]
    if (verdict == "patched_audit_requires_review"
            and pair["original"].get("ei_call") is not None
            and after.get("ei_call") is not None
            and after["returncode"] != 0 and after["all_ok"] is False
            and after["checks"]["peel_ok"] is True and after["failed_checks"]):
        return "affected_other_checks_failure", "other_checks_fail_after_same_input_guard_fix"
    return "inconclusive", verdict


def align_verdict(result: dict, static_only: bool = False) -> None:
    """Apply the primary three-layer verdict contract while retaining supplemental impact_observation."""
    if "impact_observation" not in result:
        result["impact_observation"] = result["classification"]
    verdict = "inconclusive"
    if result.get("source_integrity_after") is True and not result.get("error"):
        if "replay" in result:
            pair = result["replay"]
            mode = "L2_semantic_ast" if result.get("reviewed_adapter") else pair.get("mode")
            result["classification_mode"] = mode
            verdict = regression.classify(dict(pair, mode=mode))
            result["replay_verdict"] = verdict
        elif "live_audit" in result:
            live = result["live_audit"]
            l3_live = (result.get("l3_crosscheck") or {}).get("original") or {}
            relation = (result.get("source_inspection") or {}).get("ei_relation")
            if l3_live.get("status") == "optimistic_discrepancy_fails_reference_gate":
                verdict = "independent_l3_discrepancy_fails_gate"
            elif (relation in {"known_fixed_ei", "known_fixed_ei_no_cutoff"}
                  and live.get("returncode") == 0 and live.get("all_ok") is True
                  and l3_live.get("status") == "matches_zero_truncation_reference"):
                verdict = "known_guard_fix_present"
            else:
                verdict = "implementation_changed_requires_review"
        else:
            static = result.get("source_inspection") or {}
            relation = static.get("ei_relation")
            verdict = "implementation_changed_requires_review"
            if static_only:
                if relation in {"known_fixed_ei", "known_fixed_ei_no_cutoff"}:
                    verdict = "known_guard_fix_present"
                elif relation == "same_buggy_ei" or static.get("semantic_ei_findings"):
                    verdict = "same_bug_present_impact_not_tested"
    result["verdict"] = result["classification"] = verdict
    result["verdict_source"] = "leaderboard_audit.regression.classify and shared L1/L2/L3 rules"


def audit_one(
    row: dict,
    directory: Path,
    cache: Path,
    image: str | None,
    timeout: int,
    baseline_texc: float | None = 2e-6,
) -> dict:
    result = {
        "submission": source.compact(row),
        "classification": "inconclusive",
        "submission_url": f"{source.API}/submissions/{row['id']}",
    }
    package, manifest = None, None
    try:
        package, manifest = get_snapshot(row, cache)
        result.update(snapshot=manifest, snapshot_directory=str(package.resolve()))
        static = regression.inspect_source(package, BASELINE)
        result["source_inspection"] = static
        relation = static["ei_relation"]
        scope = reviewed_scope(row, manifest)
        adapter = adapters.inspect_reviewed(package)
        if adapter is not None:
            result["reviewed_adapter"] = adapter
        if relation == "same_buggy_ei" or adapter is not None:
            result["classification"] = "bug_present_impact_unmeasured"
            if image is not None:
                pair = (adapters.replay_reviewed(package, adapter, image, timeout)
                        if adapter is not None else regression.replay_pair(package, image, timeout))
                result["replay"] = pair
                classification, verdict = classify_impact(pair)
                result["replay_verdict"] = verdict
                result["impact"] = impact_metrics(pair)
                result["classification"] = classification
                l3_orig = regression.cross_check_l3(
                    pair["original"], static.get("operation"), static.get("texc_rel_literal")
                )
                l3_patched = regression.cross_check_l3(
                    pair["patched"], static.get("operation"), static.get("texc_rel_literal")
                )
                result["l3_crosscheck"] = {"original": l3_orig, "patched": l3_patched}
                texc_live = (pair["original"].get("ei_call") or {}).get("texc_rel") or static.get("texc_rel_literal")
                result["threshold_drift"] = regression.inspect_threshold_drift(
                    baseline_texc, texc_live, pair["original"].get("la_peel"), pair["patched"].get("la_peel")
                )
        elif relation in {"known_fixed_ei", "known_fixed_ei_no_cutoff"}:
            result["classification"] = "known_fix_present"
            if image is not None:
                live = regression.run_audit(package, image, timeout, require_trace=False)
                l3_live = regression.cross_check_l3(live, static.get("operation"), static.get("texc_rel_literal"))
                result["live_audit"] = live
                result["l3_crosscheck"] = {"original": l3_live}
                texc_live = (live.get("ei_call") or {}).get("texc_rel") or static.get("texc_rel_literal")
                result["threshold_drift"] = regression.inspect_threshold_drift(
                    baseline_texc, texc_live, live.get("la_peel")
                )
        elif static["semantic_ei_findings"]:
            result["classification"] = "suspicious_guard_requires_review"
        elif scope is not None:
            result["classification"] = "reviewed_not_applicable"
            result["scope_review"] = scope
        else:
            result["classification"] = "no_pattern_detected_requires_review"
    except Exception as exc:
        result["error"] = f"{type(exc).__name__}: {exc}"
        result["classification"] = "inconclusive"
    finally:
        if package is not None and manifest is not None:
            try:
                verify_snapshot(package, manifest, row["evaluatedCommitSha"])
                result["source_integrity_after"] = True
            except Exception as exc:
                result.update(classification="inconclusive", source_integrity_after=False, integrity_error=str(exc))
        align_verdict(result, static_only=image is None)
        save(directory / f"{row['id']}.json", result)
    return result


def _run() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    selection = parser.add_mutually_exclusive_group(required=True)
    selection.add_argument("--all-valid", action="store_true")
    selection.add_argument("--leader", action="store_true", help="Delegate to the primary three-layer leader audit")
    selection.add_argument("--submission-id", action="append", default=[])
    parser.add_argument("--catalog", type=Path, help="Frozen JSON with benchmark and submissions")
    parser.add_argument("--static-only", action="store_true")
    parser.add_argument("--workers", type=int, default=None, choices=range(1, 5))
    parser.add_argument("--timeout", type=int, default=180)
    parser.add_argument("--image", default=DEFAULT_IMAGE)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--report-dir", type=Path, default=ROOT / "leaderboard_audit/results/reports")
    args = parser.parse_args()
    if args.leader:
        if args.catalog or args.cache or args.workers is not None:
            parser.error("--catalog, --cache and --workers are batch-only options")
        command = [
            sys.executable, str(ROOT / "scripts/check_leader.py"),
            "--image", args.image, "--timeout", str(args.timeout),
            "--report-dir", str(args.report_dir),
        ]
        if args.output:
            command += ["--output", str(args.output)]
        if args.static_only:
            command.append("--static-only")
        return subprocess.run(command, check=False).returncode

    workers = args.workers if args.workers is not None else 2
    args.output = args.output or ROOT / "leaderboard_audit/results/batch"
    now = dt.datetime.now(dt.timezone.utc)
    directory = args.output.resolve() / now.strftime("%Y%m%dT%H%M%S.%fZ")
    directory.mkdir(parents=True)
    if args.catalog:
        catalog = json.loads(args.catalog.read_text())
    else:
        catalog = source.read_json(f"{source.API}/benchmarks/{source.BENCHMARK}/submissions")
        catalog["benchmark"] = source.read_json(f"{source.API}/benchmarks/{source.BENCHMARK}")["benchmark"]
        catalog["observed_at"] = dt.datetime.now(dt.timezone.utc).isoformat()
    rows = select_submissions(catalog, args.submission_id, args.all_valid)
    save(directory / "catalog.json", catalog)
    source.verify_baseline(BASELINE)
    base_texc = regression.inspect_source(BASELINE, BASELINE).get("texc_rel_literal")
    report = {
        "schema_version": 2,
        "started_at": now.isoformat(),
        "authority": "Three-layer L1/L2/L3 leader audit (shared regression.classify & exit codes)",
        "catalog_observed_at": catalog.get("observed_at", "unknown; supplied snapshot"),
        "selected_count": len(rows),
        "selection_ids": [r["id"] for r in rows],
        "evidence_directory": str(directory),
        "results": [],
        "tool_sha256": regression.tool_sha256(),
    }
    image = None
    if not args.static_only:
        report["execution"] = regression.image_identity(args.image)
        image = report["execution"]["id"]
        controls = regression.replay_pair(BASELINE, image, args.timeout)
        save(directory / "baseline-controls.json", controls)
        if regression.classify(controls) != "same_bug_reproduced":
            raise RuntimeError("Baseline control failed; refusing to classify the batch")
    cache = (args.cache or args.output / "cache").resolve()
    print(f"Auditing {len(rows)} pinned submissions; evidence: {directory}", flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        futures = {pool.submit(audit_one, row, directory, cache, image, args.timeout, base_texc): row for row in rows}
        for future in concurrent.futures.as_completed(futures):
            result = future.result()
            report["results"].append(result)
            save(directory / "progress.json", report)
            print(f"[{len(report['results'])}/{len(rows)}] {result['submission']['id']}: {result['verdict']}", flush=True)
    report["results"].sort(key=lambda r: (r["submission"].get("createdAt") or "", r["submission"]["id"]))
    source.verify_baseline(BASELINE)
    report["finished_at"] = dt.datetime.now(dt.timezone.utc).isoformat()
    target = reporting.write_batch_report(report, args.report_dir.resolve())
    report["markdown_report"] = str(target)
    report["exit_code"] = aggregate_exit_code(report["results"])
    save(directory / "report.json", report)
    print(json.dumps({"report": str(target), "counts": dict(Counter(r["verdict"] for r in report["results"]))}))
    return report["exit_code"]


def main() -> int:
    try:
        return _run()
    except (Exception, KeyboardInterrupt) as exc:
        print(json.dumps({"verdict": "inconclusive", "error": f"{type(exc).__name__}: {exc}"}), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
