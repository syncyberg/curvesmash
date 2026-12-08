"""Run with: python3 -m leaderboard_audit."""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import sys
from pathlib import Path

from . import regression, reporting, source

ROOT = Path(__file__).resolve().parent.parent
BASELINE = ROOT / "leader-v112" / "upstream"
DEFAULT_IMAGE = "catthehacker/ubuntu@sha256:9a257bf2cdeaf1070460687abce446ff2a4263a3112eb0efbe4f7d16ddfb83f5"


def save(path: Path, value: dict):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")
    temporary.replace(path)


def changes(baseline: dict, candidate: dict) -> dict:
    old, new = baseline["files"], candidate["files"]
    return {
        "modified": sorted(name for name in old.keys() & new.keys()
                           if old[name]["sha256"] != new[name]["sha256"]),
        "added": sorted(new.keys() - old.keys()), "removed": sorted(old.keys() - new.keys()),
        "identical": sorted(name for name in old.keys() & new.keys()
                            if old[name]["sha256"] == new[name]["sha256"]),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static-only", action="store_true", help="Do not run candidate code")
    parser.add_argument("--image", default=DEFAULT_IMAGE, help="Existing Docker Python image")
    parser.add_argument("--timeout", type=int, default=180, help="Seconds per isolated audit")
    parser.add_argument("--output", type=Path, default=ROOT / "leaderboard_audit/results")
    parser.add_argument("--report-dir", type=Path, default=ROOT / "leaderboard_audit/results/reports")
    args = parser.parse_args()
    started = dt.datetime.now(dt.timezone.utc)
    directory = args.output.resolve() / started.strftime("%Y%m%dT%H%M%S.%fZ")
    directory.mkdir(parents=True)
    report = {
        "schema_version": 2,
        "started_at": started.isoformat(),
        "verdict": "inconclusive",
        "scope": "BN254 GT-DLP EI initial-degree cutoff regression (L1 exact AST + L2 semantic AST + L3 60-digit Decimal)",
        "baseline_commit": source.BASELINE_COMMIT,
        "limitations": [
            "Model/verifier failure is not an unconditional proof that a real BN254 attack must fail.",
            "Simulator middle-prime (AW/w_mid) checks are static; the full multi-scale filtering ladder is not replayed (cf. PR #5707).",
            "AI-valid official scores are used; human approval is not implied.",
            "Both the EI initial-degree cutoff mechanism (PR #6195) and passive middle-prime weights (PR #5387/#5700) have public precedents; this tool verifies target-version applicability.",
        ],
        "tool_sha256": regression.tool_sha256(),
    }
    try:
        baseline = source.verify_baseline(BASELINE)
        report["baseline_files_verified"] = len(baseline["files"])
        print("Discovering the current AI-valid leaderboard leader...", flush=True)
        leader, discovery = source.discover()
        report["leader"] = leader
        report["leader_observed_at"] = dt.datetime.now(dt.timezone.utc).isoformat()
        save(directory / "leader-before.json", discovery)
        report["submission_url"] = f"{source.API}/submissions/{leader['id']}"
        snapshot = source.download_snapshot(leader, directory / "snapshot")
        report["snapshot"] = snapshot
        report["file_comparison"] = changes(baseline, snapshot)
        print(f"Pinned {snapshot['path']} @ {snapshot['commit']} (score {leader['officialScore']})", flush=True)

        cand_src = regression.inspect_source(directory / "snapshot", BASELINE)
        base_src = regression.inspect_source(BASELINE, BASELINE)
        report["source_comparison"] = cand_src
        report["baseline_source"] = base_src
        relation = cand_src["ei_relation"]
        sem_hits = cand_src["semantic_ei_findings"]
        print(
            f"L1 EI relation: {relation}; L2 semantic guard hits: {len(sem_hits)}; "
            f"parameters: {cand_src['operation']}; TEXC_REL={cand_src['texc_rel_literal']}",
            flush=True,
        )

        if args.static_only:
            if relation in {"known_fixed_ei", "known_fixed_ei_no_cutoff"}:
                report["verdict"] = "known_guard_fix_present"
            elif relation == "same_buggy_ei" or sem_hits:
                report["verdict"] = "same_bug_present_impact_not_tested"
            else:
                report["verdict"] = "implementation_changed_requires_review"
        else:
            report["execution"] = regression.image_identity(args.image)
            image = report["execution"]["id"]
            print("Replaying pinned v112 baseline controls in a network-disabled container...", flush=True)
            controls = regression.replay_pair(BASELINE, image, args.timeout)
            save(directory / "baseline-controls.json", controls)
            report["baseline_control_verdict"] = regression.classify(controls)
            if report["baseline_control_verdict"] != "same_bug_reproduced":
                raise RuntimeError("Baseline control no longer reproduces; do not classify the new leader")

            if relation == "same_buggy_ei":
                print("L1 match: replaying current leader before/after single-condition correction...", flush=True)
                pair = regression.replay_pair(directory / "snapshot", image, args.timeout)
                save(directory / "leader-replay.json", pair)
                report["replay"] = pair
                report["verdict"] = regression.classify(pair)
                l3_orig = regression.cross_check_l3(
                    pair["original"], cand_src["operation"], cand_src["texc_rel_literal"]
                )
                l3_patched = regression.cross_check_l3(
                    pair["patched"], cand_src["operation"], cand_src["texc_rel_literal"]
                )
                report["l3_crosscheck"] = {"original": l3_orig, "patched": l3_patched}
                report["threshold_drift"] = regression.inspect_threshold_drift(
                    base_src["texc_rel_literal"],
                    pair["original"]["ei_call"]["texc_rel"],
                    pair["original"]["la_peel"],
                    pair["patched"]["la_peel"],
                )
                print(
                    f"Original audit: rc={pair['original']['returncode']}, failed={pair['original']['failed_checks']}\n"
                    f"Corrected audit: rc={pair['patched']['returncode']}, failed={pair['patched']['failed_checks']}\n"
                    f"L3 60-digit Decimal check: orig={l3_orig['status']}, patched={l3_patched['status']}",
                    flush=True,
                )
            elif len(sem_hits) == 1:
                print(
                    f"L2 semantic guard match ({sem_hits[0]['file']}:{sem_hits[0]['lineno']}): "
                    "replaying controlled before/after correction...",
                    flush=True,
                )
                pair = regression.replay_semantic_pair(directory / "snapshot", sem_hits[0], image, args.timeout)
                save(directory / "leader-replay.json", pair)
                report["replay"] = pair
                l3_orig = regression.cross_check_l3(
                    pair["original"], cand_src["operation"], cand_src["texc_rel_literal"]
                )
                l3_patched = regression.cross_check_l3(
                    pair["patched"], cand_src["operation"], cand_src["texc_rel_literal"]
                )
                report["l3_crosscheck"] = {"original": l3_orig, "patched": l3_patched}
                verdict = regression.classify(pair)
                if verdict == "inputs_changed_requires_review" and l3_orig.get("status") == "optimistic_discrepancy_fails_reference_gate":
                    verdict = "independent_l3_discrepancy_fails_gate"
                report["verdict"] = verdict
                texc_live = (pair["original"].get("ei_call") or {}).get("texc_rel") or cand_src["texc_rel_literal"]
                report["threshold_drift"] = regression.inspect_threshold_drift(
                    base_src["texc_rel_literal"],
                    texc_live,
                    pair["original"]["la_peel"],
                    pair["patched"]["la_peel"],
                )
            else:
                # L1 fixed or rewritten without a unique L2 patch target: still run unmodified candidate
                # in Docker and execute L3 independent 60-digit zero-truncation Decimal cross-check!
                print("Running unmodified candidate in Docker for live L3 60-digit Decimal cross-check...", flush=True)
                live = regression.run_audit(directory / "snapshot", image, args.timeout, require_trace=False)
                save(directory / "leader-live.json", live)
                l3_live = regression.cross_check_l3(
                    live, cand_src["operation"], cand_src["texc_rel_literal"]
                )
                report["live_audit"] = live
                report["l3_crosscheck"] = {"original": l3_live}
                texc_live = (live.get("ei_call") or {}).get("texc_rel") or cand_src["texc_rel_literal"]
                report["threshold_drift"] = regression.inspect_threshold_drift(
                    base_src["texc_rel_literal"], texc_live, live.get("la_peel")
                )
                if l3_live.get("status") == "optimistic_discrepancy_fails_reference_gate":
                    report["verdict"] = "independent_l3_discrepancy_fails_gate"
                elif relation in {"known_fixed_ei", "known_fixed_ei_no_cutoff"}:
                    if live["returncode"] == 0 and live["all_ok"] and l3_live.get("status") == "matches_zero_truncation_reference":
                        report["verdict"] = "known_guard_fix_present"
                    else:
                        report["verdict"] = "implementation_changed_requires_review"
                else:
                    report["verdict"] = "implementation_changed_requires_review"

        print("Rechecking the leaderboard after the audit...", flush=True)
        latest, after = source.discover()
        save(directory / "leader-after.json", after)
        report["leader_after"] = latest
        report["leader_still_current"] = source.leader_identity(leader) == source.leader_identity(latest)
        if not report["leader_still_current"]:
            report["pinned_submission_verdict"] = report["verdict"]
            report["verdict"] = "leader_changed_during_audit"
    except (Exception, KeyboardInterrupt) as exc:
        report["pinned_submission_verdict"] = report.get("verdict")
        report["verdict"] = "inconclusive"
        report["error"] = f"{type(exc).__name__}: {exc}"

    try:
        source.verify_baseline(BASELINE)
        for name, expected in report.get("snapshot", {}).get("files", {}).items():
            data = (directory / "snapshot" / name).read_bytes()
            if hashlib.sha256(data).hexdigest() != expected["sha256"]:
                raise ValueError(f"Downloaded source changed during the audit: {name}")
        report["source_integrity_after"] = bool(report.get("snapshot"))
    except Exception as exc:
        report["verdict"] = "inconclusive"
        report["source_integrity_after"] = False
        report["error"] = str(exc)

    report["finished_at"] = dt.datetime.now(dt.timezone.utc).isoformat()
    report["evidence_directory"] = str(directory)
    report["markdown_report"] = str(reporting.write_report(report, args.report_dir.resolve()))
    save(directory / "report.json", report)
    save(args.output.resolve() / "latest.json", report)
    print(json.dumps({
        "verdict": report["verdict"],
        "error": report.get("error"),
        "report": report["markdown_report"],
        "evidence": str(directory / "report.json"),
    }, indent=2))
    return regression.verdict_exit_code(report["verdict"])


if __name__ == "__main__":
    sys.exit(main())
