"""Verify scope, attribution boundaries, and snapshot integrity for batch audits."""

import hashlib
import json
import copy
import ast
import sys
import io
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from . import __main__ as primary
from . import adapters, batch, regression, source
from .test_audit import benchmark, replay


def submission(index, valid=True):
    return {"id": f"00000000-0000-4000-8000-{index:012d}",
            "benchmarkId": source.BENCHMARK, "status": "review" if valid else "rejected",
            "judgment": {"valid": valid}, "officialScore": 80 + index if valid else None,
            "evaluatedCommitSha": f"{index:040x}"}


class BatchTests(unittest.TestCase):
    def test_fetch_failure_cannot_use_the_reproduced_bug_exit_code(self):
        with tempfile.TemporaryDirectory() as temporary, \
             mock.patch.object(sys, "argv", ["audit", "--all-valid", "--output", temporary]), \
             mock.patch.object(batch.source, "read_json", side_effect=TimeoutError("offline")), \
             mock.patch.object(sys, "stderr", io.StringIO()):
            self.assertEqual(batch.main(), 2)

    def test_leader_delegates_to_primary_cli_and_preserves_exit_code(self):
        with mock.patch.object(sys, "argv", ["audit", "--leader", "--static-only", "--timeout", "17"]), \
             mock.patch.object(batch.subprocess, "run", return_value=mock.Mock(returncode=2)) as run, \
             mock.patch.object(batch.source, "read_json") as discover:
            self.assertEqual(batch.main(), 2)
        command = run.call_args.args[0]
        self.assertEqual(command[:2], [sys.executable, str(batch.ROOT / "scripts/check_leader.py")])
        self.assertIn("--static-only", command)
        self.assertEqual(command[command.index("--timeout") + 1], "17")
        discover.assert_not_called()

    def test_leader_rejects_explicit_batch_only_workers_including_default_value(self):
        with mock.patch.object(sys, "argv", ["audit", "--leader", "--workers", "2"]), \
             mock.patch.object(sys, "stderr", io.StringIO()):
            with self.assertRaises(SystemExit) as ctx:
                batch._run()
        self.assertEqual(ctx.exception.code, 2)

    def test_status_codes_share_single_contract_with_primary_cli(self):
        self.assertIs(batch.verdict_exit_code, regression.verdict_exit_code)
        self.assertIs(batch.aggregate_exit_code, regression.aggregate_exit_code)
        self.assertIn("regression.verdict_exit_code", Path(primary.__file__).read_text())
        expected = {
            "same_bug_reproduced": 1,
            "same_bug_reproduced_with_other_failures": 1,
            "semantic_bug_reproduced": 1,
            "independent_l3_discrepancy_fails_gate": 1,
            "known_guard_fix_present": 0,
            "bug_present_but_corrected_gate_passes": 0,
            "patched_audit_requires_review": 2,
            "implementation_changed_requires_review": 2,
            "inconclusive": 2,
            "leader_changed_during_audit": 2,
        }
        for verdict, code in expected.items():
            self.assertEqual(regression.verdict_exit_code(verdict), code)
        self.assertEqual(batch.aggregate_exit_code([{"verdict": "patched_audit_requires_review"}]), 2)
        self.assertEqual(batch.aggregate_exit_code([{"verdict": "inconclusive"},
                                                   {"verdict": "same_bug_reproduced"}]), 1)

    def test_reviewed_adapter_rejects_changed_formula_and_traces_both_runs(self):
        code = """def renamed(h):
    result = 0.0
    survival = 1.0 - h
    for degree, weight in [(100.0, 1.0)]:
        if degree < 100.0:
            result += weight * exp(-degree * survival)
    return result
"""
        spec = {"file": "model_bn254_v6.py", "function": "renamed",
                "ast_sha256": regression.fingerprint(regression.function(code, "renamed")),
                "guard_expr": "degree < 100.0", "suggested_guard": "degree * survival < 100.0"}
        with tempfile.TemporaryDirectory() as temporary:
            package = Path(temporary)
            model = package / spec["file"]
            model.write_text(code)
            (package / "audit_bn_cm.py").write_text("dict(peel_ok=True)")
            with mock.patch.object(adapters, "load_registry", return_value={"entries": [spec]}):
                adapter = adapters.inspect_reviewed(package)
                self.assertIsNotNone(adapter)
                with mock.patch.object(regression, "run_audit", return_value={}) as run:
                    adapters.replay_reviewed(package, adapter, "image", 10)
                self.assertEqual(run.call_count, 2)
                self.assertTrue(all(c.kwargs["require_trace"] for c in run.call_args_list))
                self.assertTrue(all(c.kwargs["trace_func"] == "renamed" for c in run.call_args_list))
                self.assertEqual(model.read_text(), code)
                model.write_text(code.replace("1.0 - h", "1.0 - h * h"))
                self.assertIsNone(adapters.inspect_reviewed(package))

    def test_scope_review_never_transfers_to_another_commit_or_changed_files(self):
        entry = json.loads(Path(batch.__file__).with_name("reviewed_scope.json").read_text())["entries"][0]
        row = {"id": entry["submission_id"], "evaluatedCommitSha": entry["commit"]}
        manifest = {"path": entry["path"], "files": {
            name: {"sha256": digest} for name, digest in entry["files_sha256"].items()}}
        self.assertEqual(batch.reviewed_scope(row, manifest), entry)
        self.assertIsNone(batch.reviewed_scope(dict(row, evaluatedCommitSha="f" * 40), manifest))
        manifest["files"]["experiment.py"]["sha256"] = "f" * 64
        self.assertIsNone(batch.reviewed_scope(row, manifest))

    def test_frozen_scope_includes_all_valid_and_allows_explicit_rejected_cases(self):
        rows = [submission(1), submission(2), submission(3, False)]
        catalog = {"benchmark": benchmark(), "submissions": rows}
        self.assertEqual(len(batch.select_submissions(catalog, [], True)), 2)
        self.assertEqual(batch.select_submissions(catalog, [rows[2]["id"]], False), [rows[2]])
        with self.assertRaises(ValueError):
            batch.select_submissions(catalog, [submission(4)["id"]], False)

    def test_cache_corruption_and_extra_files_cannot_be_reused(self):
        with tempfile.TemporaryDirectory() as temporary:
            package = Path(temporary)
            body = b"print('example')\n"
            (package / "audit.py").write_bytes(body)
            manifest = {"commit": "a" * 40, "files": {"audit.py": {
                "size": len(body), "sha256": hashlib.sha256(body).hexdigest(),
                "git_sha": source.git_blob_sha(body)}}}
            batch.verify_snapshot(package, manifest, "a" * 40)
            (package / "injected.py").write_text("pass")
            with self.assertRaises(ValueError):
                batch.verify_snapshot(package, manifest, "a" * 40)
            (package / "injected.py").unlink()
            (package / "audit.py").write_bytes(body.replace(b"example", b"changed"))
            with self.assertRaises(ValueError):
                batch.verify_snapshot(package, manifest, "a" * 40)

    def test_metrics_use_candidate_threshold_and_keep_score_unknown(self):
        pair = replay()
        pair["original"]["la_peel"] = {"h": .99, "surplus_u": 2e-5, "exc_crit": .02}
        pair["patched"]["la_peel"] = {"h": .999, "surplus_u": 3e-6, "exc_crit": .05}
        pair["patched"]["ei_call"].update(args=[66, 66, .023], texc_rel=1.5e-6)
        metrics = batch.impact_metrics(pair)
        self.assertAlmostEqual(metrics["survival_inflation"], 10)
        self.assertAlmostEqual(metrics["corrected_surplus_over_stall_threshold"], .2)
        self.assertAlmostEqual(metrics["corrected_critical_excess_minus_actual"], .027)
        self.assertIsNone(metrics["repaired_score"])
        # Keyword exc call is also supported
        pair["patched"]["ei_call"].update(args=[], kwargs={"lf": 66, "lg": 66, "exc": .023})
        self.assertAlmostEqual(batch.impact_metrics(pair)["corrected_critical_excess_minus_actual"], .027)

    def test_dynamic_known_fixed_ei_uses_live_audit_and_l3_consistently(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary)
            static = {"ei_relation": "known_fixed_ei", "semantic_ei_findings": [], "operation": {"lf": 63.5, "lg": 63.5, "exc": 0.12}, "texc_rel_literal": 2e-6}
            live = {"returncode": 0, "all_ok": True, "la_peel": {"h": 0.999, "stalls": False}, "ei_call": {"texc_rel": 2e-6}}
            with mock.patch.object(batch, "get_snapshot", return_value=(path, {})), \
                 mock.patch.object(batch, "verify_snapshot"), \
                 mock.patch.object(batch.regression, "inspect_source", return_value=static), \
                 mock.patch.object(batch.regression, "run_audit", return_value=live), \
                 mock.patch.object(batch.regression, "cross_check_l3", return_value={"status": "matches_zero_truncation_reference"}):
                result = batch.audit_one(submission(1), path, path, "image", 10)
            self.assertEqual(result["verdict"], "known_guard_fix_present")
            self.assertEqual(batch.verdict_exit_code(result["verdict"]), 0)

            with mock.patch.object(batch, "get_snapshot", return_value=(path, {})), \
                 mock.patch.object(batch, "verify_snapshot"), \
                 mock.patch.object(batch.regression, "inspect_source", return_value=static), \
                 mock.patch.object(batch.regression, "run_audit", return_value=live), \
                 mock.patch.object(batch.regression, "cross_check_l3", return_value={"status": "optimistic_discrepancy_fails_reference_gate"}):
                bad = batch.audit_one(submission(2), path, path, "image", 10)
            self.assertEqual(bad["verdict"], "independent_l3_discrepancy_fails_gate")
            self.assertEqual(batch.verdict_exit_code(bad["verdict"]), 1)

    def test_absent_pattern_and_semantic_hit_are_not_automatically_cleared_or_executed(self):
        for hits, expected in [([], "no_pattern_detected_requires_review"),
                               ([{"file": "renamed.py"}], "suspicious_guard_requires_review")]:
            with self.subTest(hits=hits), tempfile.TemporaryDirectory() as temporary:
                path = Path(temporary)
                static = {"ei_relation": "ei_changed_requires_review", "semantic_ei_findings": hits}
                with mock.patch.object(batch, "get_snapshot", return_value=(path, {})), \
                     mock.patch.object(batch, "verify_snapshot"), \
                     mock.patch.object(batch.regression, "inspect_source", return_value=static), \
                     mock.patch.object(batch.regression, "replay_pair") as replay_mock:
                    result = batch.audit_one(submission(1), path, path, "image", 10)
                self.assertEqual(result["impact_observation"], expected)
                self.assertEqual(result["verdict"], "implementation_changed_requires_review")
                replay_mock.assert_not_called()

    def test_download_failure_is_explicitly_inconclusive(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary)
            with mock.patch.object(batch, "get_snapshot", side_effect=TimeoutError("offline")):
                result = batch.audit_one(submission(1), path, path, None, 10)
            self.assertEqual(result["classification"], "inconclusive")
            self.assertIn("offline", result["error"])

    def test_live_replay_separates_gate_failure_pass_and_changed_inputs(self):
        failing = replay()
        passing = copy.deepcopy(failing)
        passing["patched"].update(returncode=0, all_ok=True, failed_checks=[],
                                  checks={"peel_ok": True})
        changed = copy.deepcopy(failing)
        changed["patched"]["ei_call"]["args"][2] = .5
        other = copy.deepcopy(failing)
        other["patched"].update(checks={"peel_ok": True, "claim_ok": False},
                               failed_checks=["claim_ok"])
        other_changed = copy.deepcopy(other)
        other_changed["patched"]["ei_call"]["args"][2] = .5
        for pair, expected in [(failing, "affected_gate_failure"),
                               (passing, "bug_present_gate_passes"),
                               (other, "affected_other_checks_failure"),
                               (other_changed, "inconclusive"),
                               (changed, "inconclusive")]:
            with self.subTest(expected=expected), tempfile.TemporaryDirectory() as temporary:
                path = Path(temporary)
                static = {"ei_relation": "same_buggy_ei", "semantic_ei_findings": []}
                with mock.patch.object(batch, "get_snapshot", return_value=(path, {})), \
                     mock.patch.object(batch, "verify_snapshot"), \
                     mock.patch.object(batch.regression, "inspect_source", return_value=static), \
                     mock.patch.object(batch.regression, "replay_pair", return_value=pair):
                    result = batch.audit_one(submission(1), path, path, "image", 10)
                self.assertEqual(result["impact_observation"], expected)
                self.assertEqual(result["classification"], regression.classify(pair))
                self.assertEqual(result["verdict"], regression.classify(pair))


if __name__ == "__main__":
    unittest.main()
