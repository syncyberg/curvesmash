"""Produce portable, reviewable Markdown reports without modifying candidate source files."""

from __future__ import annotations

import datetime as dt
import math
import os
from collections import Counter
from pathlib import Path

DESCRIPTIONS = {
    "same_bug_reproduced": "L1 exact AST match: the same EI guard bug changes the current parameter set from PASS to a peel_ok failure.",
    "same_bug_reproduced_with_other_failures": "L1 exact AST match: the corrected EI gate fails, and additional failed checks need separate review.",
    "semantic_bug_reproduced": "L2 semantic AST match (renamed/refactored file or function): patching the initial-degree guard flips the current parameter set from PASS to a peel_ok failure.",
    "semantic_bug_reproduced_with_other_failures": "L2 semantic AST match: the corrected EI gate fails alongside additional checks that require separate review.",
    "independent_l3_discrepancy_fails_gate": "L3 independent 60-digit zero-truncation check: the candidate reports peel_ok PASS, but the independent reference shows an optimistic discrepancy and fails the non-stalling gate.",
    "bug_present_but_corrected_gate_passes": "The initial-degree cutoff remains in source, but the corrected audit still passes for these parameters (inspect TEXC_REL threshold drift below).",
    "known_guard_fix_present": "The EI guard matches a known fix (C*F<1e2 or zero-cutoff) and matches the independent 60-digit reference. This is not a full security validation of the submission.",
    "same_bug_present_impact_not_tested": "A matching initial-degree guard remains in source; dynamic replay was not run (--static-only).",
    "implementation_changed_requires_review": "The EI implementation changed beyond supported L1/L2 adapters and L3 could not establish a clean match or failure; manual review is required.",
    "original_audit_failed_requires_review": "The unmodified candidate audit failed before patching; failure attribution requires manual review.",
    "inputs_changed_requires_review": "Live EI inputs could not be confirmed identical before and after patching; manual review is required.",
    "inconsistent_gate_requires_review": "The gate outcome changed without a corresponding change in la.peel; manual review is required.",
    "patched_audit_requires_review": "peel_ok still passed after patching, but other audit checks failed; manual review is required.",
    "leader_changed_during_audit": "The leaderboard changed during the check. The pinned result must not be described as the current leader.",
    "inconclusive": "A conclusive assessment was not completed. This is not a clean bill of health.",
}

OBSERVATION_LABELS = {
    "affected_gate_failure": "Corrected peel_ok gate fails",
    "affected_other_checks_failure": "peel_ok passes; downstream audit checks fail",
    "bug_present_gate_passes": "Bug present; corrected audit passes",
    "bug_present_impact_unmeasured": "Bug present; dynamic replay not run",
    "known_fix_present": "Known guard fix present",
    "reviewed_not_applicable": "Reviewed: EI defect not applicable (scope only)",
    "suspicious_guard_requires_review": "L2 guard candidate; manual review required",
    "no_pattern_detected_requires_review": "No EI guard pattern detected; not cleared",
    "original_audit_failed_requires_review": "Original audit failed; attribution unresolved",
    "inconclusive": "Inconclusive",
}


def _finite(value) -> bool:
    return isinstance(value, (int, float)) and not isinstance(value, bool) and math.isfinite(value)


def _fmt_num(value) -> str:
    return f"{value:.5g}" if _finite(value) else "—"


def _yaml_header(timestamp: dt.datetime, keywords: list[str]) -> str:
    kw_lines = "\n".join(f"  - {k}" for k in keywords)
    return "\n".join([
        "---",
        f"generated_utc: {timestamp.strftime('%Y-%m-%dT%H:%M:%SZ')}",
        "keywords:",
        kw_lines,
        "---",
    ])


def write_report(report: dict, directory: Path) -> Path:
    """Write a standalone Markdown report for a single-leader L1/L2/L3 audit."""
    directory.mkdir(parents=True, exist_ok=True)
    started = dt.datetime.fromisoformat(report["started_at"]).astimezone(dt.timezone.utc)
    target = directory / (started.strftime("%Y-%m-%d-leader-audit-%H%M%S-%fZ") + ".md")
    header = _yaml_header(started, ["bn254-gt-dlp", "ei-percolation", "leader-audit"])

    snapshot = report.get("snapshot", {})
    leader = report.get("leader", {})
    comparison = report.get("source_comparison", {})
    baseline = report.get("baseline_source", {})
    verdict = report["verdict"]
    evidence = Path(report["evidence_directory"])

    def link(name: str) -> str:
        return os.path.relpath(evidence / name, directory)

    lines = [
        header, "", "# BN254 GT-DLP Leader EI Guard Audit", "",
        f"**Verdict: `{verdict}`.** {DESCRIPTIONS.get(verdict, 'Manual review is required.')}", "",
        f"- Checked at: `{report['finished_at']}` (UTC).",
        f"- Leader: `{snapshot.get('path', 'not established')}`; official score: `{leader.get('officialScore')}`.",
        f"- Evaluated commit: `{leader.get('evaluatedCommitSha', 'not established')}`.",
        f"- Baseline commit: `{report['baseline_commit']}`.",
        f"- Leader unchanged at final recheck: `{report.get('leader_still_current', 'not established')}`.",
        f"- Baseline and downloaded snapshot hashes unchanged: `{report.get('source_integrity_after', 'not established')}`.",
        "- No baseline or downloaded candidate source is edited. Any experimental correction is applied only to a disposable copy.", "",
    ]
    if report.get("submission_url"):
        lines += [f"[Official submission record]({report['submission_url']}).", ""]
    if report.get("error"):
        lines += [f"Failure to complete: `{report['error']}`.", ""]
    if report.get("pinned_submission_verdict"):
        lines += [f"Pinned-version result before currentness/error boundary: `{report['pinned_submission_verdict']}`.", ""]

    lines += [
        "## Audit Protocol (L1 / L2 / L3)", "",
        "1. Select the lowest official score among AI-valid submissions on `bn254-gt-dlp` and pin its evaluated commit and submission path.",
        "2. Run three-layer EI verification: **L1** exact AST match (`model_bn254_v6.py::EI`), **L2** semantic AST scan across all `*.py` files for `if deg < K: ... exp(-(deg * surv))` (covering renamed variants such as PR #6195), and **L3** independent 60-digit zero-truncation Decimal fixed-point cross-check on live parameters.",
        "3. Reproduce the pinned baseline control in the same network-disabled container, then replay the candidate before and after patching only the identified guard with identical live EI inputs.",
        "4. Audit `TEXC_REL` threshold drift and middle-prime simulator defaults/flags (`AW`, `w_mid`, live default-vs-OP mismatch per PR #5889, hardcoded/lax zero flags per PR #6138/#6270, post-purge caveat per PR #5707).",
        "5. Recheck the leaderboard and source hashes after completion.", "",
        "## Relationship to Baseline (`v112`)", "",
        f"- L1 EI relationship: `{comparison.get('ei_relation', 'not established')}`.",
        f"- L2 semantic initial-degree guard hits across all `*.py`: `{len(comparison.get('semantic_ei_findings', []))}`.", "",
    ]
    for hit in comparison.get("semantic_ei_findings", []):
        lines.append(
            f"  - `{hit['file']}:{hit['lineno']}` (`{hit['function_path']}`): "
            f"`if {hit['guard_expr']}` guards `{hit['exp_call']}` "
            f"(unguarded factor(s): `{', '.join(hit['unguarded_factors'])}`; suggested: `{hit['suggested_guard']}`)"
        )
    if comparison.get("semantic_ei_findings"):
        lines.append("")

    lines += ["| Input | Baseline | Candidate |", "| --- | ---: | ---: |"]
    for key in ("lf", "lg", "exc", "W"):
        lines.append(f"| {key} | {baseline.get('operation', {}).get(key)} | {comparison.get('operation', {}).get(key)} |")
    lines.append(f"| TEXC_REL | {baseline.get('texc_rel_literal')} | {comparison.get('texc_rel_literal')} |")
    diff = report.get("file_comparison", {})
    lines += ["", f"Modified files: {', '.join(diff.get('modified', [])) or 'not established'}.", ""]

    drift = report.get("threshold_drift")
    if drift:
        lines += ["## Threshold & Gate Drift", ""]
        lines.append(
            f"- `TEXC_REL`: Baseline `{drift.get('baseline_texc_rel')}` -> Candidate `{drift.get('candidate_texc_rel')}` "
            f"(changed: `{drift.get('texc_rel_changed')}`, relaxed: `{drift.get('texc_rel_relaxed')}`)."
        )
        if "original_surplus_over_texc_rel" in drift:
            lines.append(f"- Original `surplus_u / TEXC_REL`: `{drift['original_surplus_over_texc_rel']:.3f}x` (stall gate: `<= 10x`).")
        if "patched_surplus_over_texc_rel" in drift:
            lines.append(
                f"- Corrected `surplus_u / TEXC_REL`: `{drift['patched_surplus_over_texc_rel']:.3f}x` "
                f"(below `TEXC_REL`: `{drift.get('patched_below_texc_rel')}`, below `10x TEXC_REL`: `{drift.get('patched_below_10x_texc_rel')}`)."
            )
        lines.append("")

    pair = report.get("replay")
    if pair:
        lines += [
            f"## Controlled Replay (`{pair.get('mode', 'L1_exact_ast')}`)", "",
            f"Patch applied to disposable copy: `{pair.get('patch')}`.", "",
            "| Metric | Original | Corrected Temporary Copy |",
            "| --- | ---: | ---: |",
        ]
        for metric in ("returncode", "all_ok", "failed_checks"):
            lines.append(f"| {metric} | `{pair['original'][metric]}` | `{pair['patched'][metric]}` |")
        for metric in ("h", "exc_crit", "surplus_u", "stalls"):
            lines.append(f"| {metric} | {(pair['original'].get('la_peel') or {}).get(metric)} | {(pair['patched'].get('la_peel') or {}).get(metric)} |")
        ei_call = pair["original"].get("ei_call")
        if ei_call:
            lines += [
                "", f"Actual EI inputs: `{ei_call['args']}`, `{ei_call['kwargs']}`; "
                f"threshold parameter `TEXC_REL={ei_call['texc_rel']}`.", "",
            ]
        else:
            lines.append("")

    l3 = report.get("l3_crosscheck")
    if l3 and l3.get("original") and l3["original"].get("status") != "skipped_missing_inputs":
        orig_l3 = l3["original"]
        ref = orig_l3["reference_60digit"]
        lines += [
            "## Independent L3 60-Digit Decimal Cross-Check (Zero Truncation)", "",
            f"- Original candidate vs. L3 reference: **`{orig_l3['status']}`**",
        ]
        if l3.get("patched") and l3["patched"].get("status") != "skipped_missing_inputs":
            lines.append(
                f"- Patched disposable copy vs. L3 reference: **`{l3['patched']['status']}`** "
                f"(`|diff h| = {l3['patched']['abs_diff_h']:.3e}`, `|diff surplus_u| = {l3['patched']['abs_diff_surplus_u']:.3e}`)"
            )
        omh_ratio = orig_l3.get("one_minus_h_inflation_ratio")
        omh_str = f"`{omh_ratio:.2f}x`" if _finite(omh_ratio) else "—"
        ec_ratio = orig_l3.get("exc_crit_ratio")
        ec_str = f"`{ec_ratio:.2f}x`" if _finite(ec_ratio) else "—"
        lines += [
            "",
            "| Metric | Candidate Original | Independent 60-Digit Decimal (Zero Cutoff) | Ratio / Diff |",
            "| --- | ---: | ---: | ---: |",
            f"| `h` | {orig_l3['reported_peel'].get('h')} | {ref['h']} | `|diff| = {orig_l3['abs_diff_h']:.3e}` |",
            f"| `1 - h` | {1.0 - orig_l3['reported_peel']['h']:.6e} | {ref['one_minus_h']:.6e} | {omh_str} |",
            f"| `exc_crit` | {orig_l3['reported_peel'].get('exc_crit')} | {ref['exc_crit']} | {ec_str} |",
            f"| `surplus_u` | {orig_l3['reported_peel'].get('surplus_u')} | {ref['surplus_u']:.6e} | `{ref['surplus_over_texc_rel']:.3f}x TEXC_REL` |",
            f"| `stalls` | `{orig_l3['reported_peel'].get('stalls')}` | `{ref['stalls']}` | residual `{ref['fixed_point_residual']}` ({ref['iterations']} iters) |",
            "",
        ]

    sim = comparison.get("simulator")
    if sim:
        lines += [
            "## Simulator Middle-Prime & Parameter-Alignment Audit (Static Only)", "",
            f"- Status: `{sim.get('status')}`; files checked: `{', '.join(sim.get('files_checked', [])) or 'none'}`.",
            f"- `AW` constants: `{sim.get('aw_constants', [])}`; `t_dense` defaults: `{sim.get('t_dense_defaults', [])}`; `w_mid` present: `{sim.get('w_mid_present')}`.",
            f"- Live simulator default vs. `OP` mismatch (cf. PR #5889): **`{sim.get('live_param_mismatch')}`**",
        ]
        if sim.get("live_param_diffs"):
            for fn_key, dmap in sim["live_param_diffs"].items():
                lines.append(f"  - `{fn_key}`: `{dmap}`")
        if sim.get("suspicious_zero_flags"):
            lines.append("- Suspicious zero-flag checks (cf. PR #6138/#6270):")
            for zf in sim["suspicious_zero_flags"]:
                lines.append(f"  - {zf}")
        if sim.get("post_purge_caveat_pr5707"):
            lines.append(f"- Caveat: {sim['post_purge_caveat_pr5707']}")
        if sim.get("adjacent_non_ei_notes"):
            lines.append("- Adjacent non-EI notes (kept strictly separate from EI C<100 bug):")
            for note in sim["adjacent_non_ei_notes"]:
                lines.append(f"  - {note}")
        lines.append("")

    lines += [
        "## Scope Boundaries & Evidence", "",
        "This audit establishes target-version model/verifier applicability, not unconditional failure of a full-scale BN254 attack or a novel bug-class discovery (both the EI initial-degree cutoff mechanism and passive middle-prime weights have prior public PR review precedents such as PR #6195 and PR #5387/#5700).", "",
        f"- [Machine-readable report]({link('report.json')})",
        f"- [Source manifest]({link('snapshot-manifest.json')})",
    ]
    for name in ("leader-before.json", "leader-after.json", "baseline-controls.json", "leader-replay.json", "leader-live.json"):
        if (evidence / name).exists():
            lines.append(f"- [{name}]({link(name)})")
    if not (evidence / "snapshot-manifest.json").exists():
        lines = [line for line in lines if not line.startswith("- [Source manifest]")]
    target.write_text("\n".join(lines) + "\n")
    return target


def write_batch_report(report: dict, directory: Path) -> Path:
    """Write a portable Markdown inventory report for a multi-submission batch audit."""
    directory.mkdir(parents=True, exist_ok=True)
    started = dt.datetime.fromisoformat(report["started_at"]).astimezone(dt.timezone.utc)
    target = directory / (started.strftime("%Y-%m-%d-batch-ei-impact-%H%M%S-%fZ") + ".md")
    header = _yaml_header(started, ["bn254-gt-dlp", "ei-percolation", "batch-audit"])

    evidence_dir = Path(report["evidence_directory"])

    def rel(name: str) -> str:
        return os.path.relpath(evidence_dir / name, directory)

    counts = Counter(r["verdict"] for r in report["results"])
    lines = [
        header, "", "# BN254 GT-DLP Batch EI Impact Audit", "",
        f"- Frozen catalog observed at: `{report['catalog_observed_at']}`.",
        f"- Completed: `{len(report['results'])} / {report['selected_count']}` selected submissions.",
        "- Scope: initial-degree `EI` / `DZ` / `_peel_fixed_point` cutoff defect only. A missing pattern, unsupported implementation, failed download, or failed original audit is never classified as unaffected.",
        "- Authority: all primary verdicts use `leaderboard_audit.regression.classify` and the shared L1/L2/L3 exit-code rules.", "",
        "| Primary Verdict | Count |",
        "| --- | ---: |",
    ]
    lines.extend(f"| `{k}` | {v} |" for k, v in sorted(counts.items()))

    if report.get("leader_recheck"):
        lines += ["", f"Leader recheck: **{report['leader_recheck']['status']}**."]
    if report.get("classification_revision"):
        rev = report["classification_revision"]
        lines += ["", f"Classification revision: `{rev['at']}`. {rev['reason']}"]

    lines += [
        "", "## Per-Submission Evidence", "",
        "Survival inflation = original `(1 - h) / corrected (1 - h)`. Gate ratio = `corrected surplus_u / (10 * TEXC_REL)` when `surplus_u` is emitted (`<= 1` triggers stalling). Unretuned claim delta is evaluated at unchanged `(lf, lg, exc)` and is not a repaired attack score.", "",
        "| Submission / Commit | Claimed Bits | Submitter | Primary Verdict | Observation | Survival Inflation | Gate Ratio | Unretuned Claim Delta | Corrected Failed Checks | Evidence |",
        "| --- | ---: | --- | --- | --- | ---: | ---: | ---: | --- | --- |",
    ]
    for result in report["results"]:
        row = result["submission"]
        name = result.get("snapshot", {}).get("path", row["id"]).split("/")[-1]
        metrics = result.get("impact", {})
        failures = ", ".join(metrics.get("corrected_failed_checks", [])) or "—"
        obs = OBSERVATION_LABELS.get(result.get("impact_observation", ""), result.get("impact_observation", "—"))
        lines.append(
            f"| [{name}]({result['submission_url']}) / `{(row.get('evaluatedCommitSha') or '')[:12]}` | "
            f"{row.get('officialScore')} | `{row.get('solverUsername') or '—'}` | `{result['verdict']}` | {obs} | "
            f"{_fmt_num(metrics.get('survival_inflation'))} | "
            f"{_fmt_num(metrics.get('corrected_surplus_over_stall_threshold'))} | "
            f"{_fmt_num(metrics.get('unretuned_ledger_claim_delta'))} | "
            f"{failures.replace('|', '/')} | [JSON]({rel(row['id'] + '.json')}) |"
        )

    lines += [
        "", "## Evidence & Limits", "",
        "- Candidate snapshots are read-only; corrections are applied only to disposable copies inside network-disabled containers.",
        "- Historical precedent: [PR #6195](https://github.com/Layr-Labs/curvesma.sh/pull/6195#issuecomment-7496750500).",
        f"- [Full batch report JSON]({rel('report.json')})", "",
    ]
    target.write_text("\n".join(lines))
    return target
