"""Regression tests for ranking, L1/L2/L3 source & Decimal audits, simulator checks, and verdicts."""

import copy
import gzip
import io
import json
import tempfile
import unittest
from unittest import mock
from pathlib import Path

from . import percolation_ref, regression as r, reporting, source as s

BASELINE = Path(__file__).resolve().parent.parent / "leader-v112/upstream"


def benchmark():
    return {"id": s.BENCHMARK, "trackName": s.TRACK, "direction": "-",
            "sourceUrl": f"https://github.com/{s.REPO}",
            "objectives": [{"name": "time_log2", "direction": "-"}]}


def row(name, score, valid=True, status="review"):
    return {"id": name, "benchmarkId": s.BENCHMARK, "officialScore": score,
            "judgment": {"valid": valid}, "status": status}


def replay(mode="L1_exact_ast"):
    call = {"args": [63.5, 63.5, .0387], "kwargs": {"nf": 364.89, "ng": 460.14},
            "texc_rel": 2e-6}
    return {"mode": mode,
            "original": {"returncode": 0, "all_ok": True, "failed_checks": [],
                         "checks": {"peel_ok": True}, "ei_call": copy.deepcopy(call),
                         "la_peel": {"stalls": False}},
            "patched": {"returncode": 1, "all_ok": False, "failed_checks": ["peel_ok"],
                        "checks": {"peel_ok": False}, "ei_call": copy.deepcopy(call),
                        "la_peel": {"stalls": True}}}


class RankingTests(unittest.TestCase):
    def test_ignores_lower_rejected_or_unvalidated_claims(self):
        rows = [row("old", 76), row("new", 75), row("rejected", 70, True, "rejected"),
                row("invalid", 60, False), row("cancelled", 50, True, "cancelled")]
        self.assertEqual([x["id"] for x in s.select_leaders(benchmark(), {"submissions": rows})], ["new"])

    def test_ties_are_not_silently_discarded(self):
        self.assertEqual(len(s.select_leaders(benchmark(), {"submissions": [row("a", 75), row("b", 75)]})), 2)

    def test_incomplete_listing_is_rejected(self):
        with self.assertRaises(ValueError):
            s.select_leaders(benchmark(), {"submissions": [row("a", 75)], "total": 2})

    def test_changed_ranking_semantics_are_rejected(self):
        b = benchmark()
        b["direction"] = "+"
        with self.assertRaises(ValueError):
            s.select_leaders(b, {"submissions": [row("a", 75)]})

    def test_invalid_score_and_unknown_status_are_rejected(self):
        for candidate in [row("a", float("nan")), row("a", None), row("a", 75, True, "new-state")]:
            with self.subTest(candidate=candidate), self.assertRaises(ValueError):
                s.select_leaders(benchmark(), {"submissions": [candidate]})

    def test_git_blob_hash(self):
        self.assertEqual(s.git_blob_sha(b""), "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391")

    def test_compressed_json_and_decompressed_size_limit(self):
        class Response(io.BytesIO):
            headers = {"Content-Encoding": "gzip"}
        with mock.patch.object(s.urllib.request, "urlopen", return_value=Response(gzip.compress(b'{"ok":true}'))):
            self.assertEqual(s.fetch("https://example.invalid", attempts=1), b'{"ok":true}')
        with mock.patch.object(s.urllib.request, "urlopen", return_value=Response(gzip.compress(b"x" * 10000))):
            with self.assertRaises(ValueError):
                s.fetch("https://example.invalid", limit=100, attempts=1)


class SourceTests(unittest.TestCase):
    def test_baseline_and_changed_parameters_match_same_bug(self):
        res = r.inspect_source(BASELINE, BASELINE)
        self.assertEqual(res["ei_relation"], "same_buggy_ei")
        self.assertEqual(len(res["semantic_ei_findings"]), 1)
        self.assertEqual(res["semantic_ei_findings"][0]["file"], r.MODEL)
        text = (BASELINE / r.MODEL).read_text().replace("exc=.023", "exc=.055")
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / r.MODEL).write_text(text)
            result = r.inspect_source(root, BASELINE)
        self.assertEqual(result["ei_relation"], "same_buggy_ei")
        self.assertEqual(result["operation"]["exc"], .055)

    def test_known_fix_recognized_and_other_function_change_not_cleared(self):
        text = (BASELINE / r.MODEL).read_text()
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / r.MODEL).write_text(r.patch_guard(text))
            fixed_res = r.inspect_source(root, BASELINE)
            self.assertEqual(fixed_res["ei_relation"], "known_fixed_ei")
            self.assertEqual(fixed_res["semantic_ei_findings"], [])

            # Removing the guard completely (unconditional exp) is recognized as a clean no-cutoff fix
            (root / r.MODEL).write_text(text.replace("if C<1e2:B+=H*exp(-C*F)", "B+=H*exp(-C*F)"))
            nocut_res = r.inspect_source(root, BASELINE)
            self.assertEqual(nocut_res["ei_relation"], "known_fixed_ei_no_cutoff")
            self.assertEqual(nocut_res["semantic_ei_findings"], [])

            # Changing cutoff constant to 200 stays L1 ei_changed_requires_review, while L2 flags it!
            (root / r.MODEL).write_text(text.replace("if C<1e2:B+=H*exp(-C*F)", "if C<200:B+=H*exp(-C*F)"))
            changed_res = r.inspect_source(root, BASELINE)
            self.assertEqual(changed_res["ei_relation"], "ei_changed_requires_review")
            self.assertEqual(len(changed_res["semantic_ei_findings"]), 1)
            self.assertEqual(changed_res["semantic_ei_findings"][0]["guard_bound"], 200.0)

    def test_l2_semantic_catches_pr6195_renamed_file_and_function(self):
        # Modeled directly on historical PR #6195 (model_bn254_macro.py::peel_EI_exact::solve_h)
        pr6195_code = (
            "import math\n"
            "def peel_EI_exact(lf, lg, exc):\n"
            "    def solve_h(e_val, bins):\n"
            "        h = 1.0\n"
            "        omh = 1.0 - h\n"
            "        total = 0.0\n"
            "        for deg, wt in bins:\n"
            "            c = deg * e_val\n"
            "            if c < 100.0:\n"
            "                total += wt * math.exp(-c * omh)\n"
            "        return 1.0 - math.exp(-total)\n"
            "    return solve_h(exc, [])\n"
        )
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "model_bn254_macro.py").write_text(pr6195_code)
            res = r.inspect_source(root, BASELINE)
            self.assertEqual(res["ei_relation"], "ei_changed_requires_review")
            self.assertEqual(len(res["semantic_ei_findings"]), 1)
            hit = res["semantic_ei_findings"][0]
            self.assertEqual(hit["file"], "model_bn254_macro.py")
            self.assertEqual(hit["function_path"], "peel_EI_exact.solve_h")
            self.assertEqual(hit["unguarded_factors"], ["omh"])
            patched = r.patch_semantic_guard(pr6195_code, hit)
            self.assertIn("if c * omh < 100.0:", patched)
            # Re-scanning the patched code must produce zero semantic hits
            (root / "model_bn254_macro.py").write_text(patched)
            self.assertEqual(r.scan_semantic_ei_guards(root), [])

    def test_simulator_param_mismatch_fake_zero_and_adjacent_separation(self):
        # Modeled on PR #5889 (param mismatch), #6138/#6270 (fake/lax zero flag), #5921 (adjacent 0.4)
        sim_code = (
            "def verify_live_filtsim_z6(log2U, Lf=64.0, Lg=64.0, excess=0.105, t_dense=0.8):\n"
            "    AW = 0.8\n"
            "    w_mid = 12.1\n"
            "    w_mid_prod_per_side_zero = True\n"
            "    return dict(w_mid_zero=w_mid < 0.25)\n"
        )
        desc_code = "def evaluate_descent(peel_h): return peel_h if True else .4\n"
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "verify_bn254_v7.py").write_text(sim_code)
            (root / "descent_bn254_v7.py").write_text(desc_code)
            sim = r.inspect_simulator_and_adjacent(root, BASELINE, {"lf": 66.0, "lg": 66.0, "exc": 0.023})
            self.assertTrue(sim["live_param_mismatch"])
            self.assertIn("verify_bn254_v7.py:verify_live_filtsim_z6", sim["live_param_diffs"])
            self.assertEqual(sim["aw_constants"], [0.8])
            self.assertEqual(len(sim["suspicious_zero_flags"]), 2)
            self.assertEqual(len(sim["adjacent_non_ei_notes"]), 1)

        # Baseline v112 itself uses body-hardcoded v69 defaults in verify_live_filtsim_z6 and minified `.4` in descent
        base_sim = r.inspect_source(BASELINE, BASELINE)["simulator"]
        self.assertIn("verify_bn254_v6.py:verify_live_filtsim_z6", base_sim["live_param_diffs"])
        self.assertEqual(base_sim["live_param_diffs"]["verify_bn254_v6.py:verify_live_filtsim_z6"]["exc"]["simulator_default"], 0.105)
        self.assertEqual(len(base_sim["adjacent_non_ei_notes"]), 1)

    def test_patch_is_limited_to_guard_and_handles_utf8(self):
        text = "# \u03b1\n" + (BASELINE / r.MODEL).read_text()
        expected = text.replace("if C<1e2:B+=H*exp(-C*F)", "if C * F < 1e2:B+=H*exp(-C*F)")
        self.assertEqual(r.patch_guard(text), expected)

    def test_modified_baseline_is_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            manifest = {"commit": s.BASELINE_COMMIT, "files": {"x.py": {"size": 0, "sha256": "bad"}}}
            (root / "MANIFEST.sha256.json").write_text(json.dumps(manifest))
            (root / "x.py").write_bytes(b"")
            with self.assertRaises(ValueError):
                s.verify_baseline(root)


class Layer3AndDriftTests(unittest.TestCase):
    def test_l3_detects_buggy_v112_and_confirms_corrected_v112(self):
        buggy_run = {
            "ei_call": {"args": [66.0, 66.0, 0.023], "kwargs": {"nf": 362.3047057404967, "ng": 459.4894601158242}, "texc_rel": 1.5e-6},
            "la_peel": {"h": 0.9981793209694723, "exc_crit": 0.02093736171722412, "surplus_u": 1.7451671433510766e-5, "stalls": False},
        }
        l3_bug = r.cross_check_l3(buggy_run)
        self.assertEqual(l3_bug["status"], "optimistic_discrepancy_fails_reference_gate")
        self.assertGreater(l3_bug["one_minus_h_inflation_ratio"], 6.0)
        self.assertTrue(l3_bug["reference_60digit"]["stalls"])

        fixed_run = copy.deepcopy(buggy_run)
        fixed_run["la_peel"] = {"h": 0.9997268363716894, "exc_crit": 0.04753235995769502, "surplus_u": 2.8579488548375e-6, "stalls": True}
        l3_fix = r.cross_check_l3(fixed_run)
        self.assertEqual(l3_fix["status"], "matches_zero_truncation_reference")
        self.assertLess(l3_fix["abs_diff_h"], 1e-9)

        # Keyword-only EI invocation must also be resolved accurately by L3
        kw_run = {
            "ei_call": {"args": [], "kwargs": {"lf": 66.0, "lg": 66.0, "exc": 0.023, "nf": 362.3047057404967, "ng": 459.4894601158242}, "texc_rel": 1.5e-6},
            "la_peel": fixed_run["la_peel"],
        }
        self.assertEqual(r.cross_check_l3(kw_run)["status"], "matches_zero_truncation_reference")

    def test_threshold_drift_detects_relaxed_texc_rel(self):
        drift = r.inspect_threshold_drift(2e-6, 1.5e-6, {"surplus_u": 1.745e-5}, {"surplus_u": 2.858e-6})
        self.assertTrue(drift["texc_rel_changed"])
        self.assertTrue(drift["texc_rel_relaxed"])
        self.assertFalse(drift["patched_below_texc_rel"])
        self.assertTrue(drift["patched_below_10x_texc_rel"])


class VerdictTests(unittest.TestCase):
    def test_live_failure_reproduced(self):
        self.assertEqual(r.classify(replay()), "same_bug_reproduced")
        self.assertEqual(r.classify(replay(mode="L2_semantic_ast")), "semantic_bug_reproduced")

    def test_original_failure_is_not_attributed_to_the_patch(self):
        pair = replay()
        pair["original"]["returncode"] = 1
        pair["original"]["all_ok"] = False
        self.assertEqual(r.classify(pair), "original_audit_failed_requires_review")

    def test_changed_norms_are_not_accepted_as_controlled_experiment(self):
        pair = replay()
        pair["patched"]["ei_call"]["kwargs"]["nf"] = 400
        self.assertEqual(r.classify(pair), "inputs_changed_requires_review")

    def test_l2_without_live_trace_cannot_be_classified_as_reproduced(self):
        pair = replay(mode="L2_semantic_ast")
        pair["patched"]["ei_call"] = None
        self.assertEqual(r.classify(pair), "inputs_changed_requires_review")
        pair["original"]["ei_call"] = None
        self.assertEqual(r.classify(pair), "inputs_changed_requires_review")

    def test_bug_presence_is_distinct_from_current_parameter_failure(self):
        pair = replay()
        pair["patched"].update(returncode=0, all_ok=True, checks={"peel_ok": True}, failed_checks=[])
        self.assertEqual(r.classify(pair), "bug_present_but_corrected_gate_passes")

    def test_changed_gate_with_unchanged_ei_is_not_a_reproduction(self):
        pair = replay()
        pair["patched"]["la_peel"] = pair["original"]["la_peel"]
        self.assertEqual(r.classify(pair), "inconsistent_gate_requires_review")

    def test_other_failures_are_reported(self):
        pair = replay()
        pair["patched"]["failed_checks"].append("storage_ok")
        self.assertEqual(r.classify(pair), "same_bug_reproduced_with_other_failures")


class ReportTests(unittest.TestCase):
    def test_inconclusive_run_is_reported_with_utc_frontmatter_and_relative_links(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            evidence = root / "evidence"
            evidence.mkdir()
            report = {"started_at": "2026-12-08T18:00:00+00:00", "finished_at": "2026-12-08T18:00:01+00:00",
                      "verdict": "inconclusive", "baseline_commit": s.BASELINE_COMMIT,
                      "evidence_directory": str(evidence), "error": "network unavailable"}
            target = reporting.write_report(report, root / "reports")
            text = target.read_text()
            self.assertIn("generated_utc: 2026-12-08T18:00:00Z", text)
            self.assertIn("not a clean bill of health", text)
            self.assertIn("Audit Protocol (L1 / L2 / L3)", text)
            self.assertNotIn("Source manifest", text)
            self.assertIn("network unavailable", text)
            self.assertIn("../evidence/report.json", text)
            self.assertNotIn(str(root), text)

    def test_candidate_and_batch_reports_use_portable_relative_links(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            pair = replay()
            for key in ("original", "patched"):
                pair[key]["la_peel"].update(h=.99, exc_crit=.04, surplus_u=1e-6)
            report = {
                "started_at": "2026-12-08T06:00:00+00:00",
                "finished_at": "2026-12-08T06:01:00+00:00",
                "verdict": "same_bug_reproduced",
                "baseline_commit": s.BASELINE_COMMIT,
                "evidence_directory": str(root / "ev"),
                "replay": pair,
                "threshold_drift": r.inspect_threshold_drift(2e-6, 1.5e-6, {"surplus_u": 1.7e-5}, {"surplus_u": 2.8e-6}),
                "source_comparison": {
                    "ei_relation": "same_buggy_ei",
                    "semantic_ei_findings": [],
                    "operation": {"lf": 66.0, "lg": 66.0, "exc": 0.023, "W": 19},
                    "texc_rel_literal": 1.5e-6,
                    "simulator": {
                        "status": "static_only_not_full_filtsim_replay",
                        "files_checked": ["verify_bn254_v6.py"],
                        "aw_constants": [0.8],
                        "t_dense_defaults": [],
                        "w_mid_present": True,
                        "live_param_mismatch": True,
                        "live_param_diffs": {"verify_bn254_v6.py:verify_live_filtsim_z6": {"exc": {"simulator_default": 0.105, "op_claimed": 0.023}}},
                        "suspicious_zero_flags": [],
                        "post_purge_caveat_pr5707": "caveat",
                        "adjacent_non_ei_notes": [],
                    },
                },
            }
            (root / "ev").mkdir()
            text = reporting.write_report(report, root / "reports").read_text()
            self.assertIn("peel_ok", text)
            self.assertIn("Actual EI inputs", text)
            self.assertIn("disposable copy", text)
            self.assertIn("Threshold & Gate Drift", text)
            self.assertIn("Simulator Middle-Prime", text)
            self.assertIn("PR #6195", text)
            self.assertNotIn(str(root), text)

            batch_report = {
                "started_at": "2026-12-08T06:05:00+00:00",
                "catalog_observed_at": "2026-12-08T06:05:00+00:00",
                "selected_count": 1,
                "evidence_directory": str(root / "ev"),
                "results": [{
                    "submission": {"id": "sub-1", "evaluatedCommitSha": "a" * 40, "officialScore": 75.5, "solverUsername": "alice"},
                    "submission_url": "https://api.yukon.org/api/submissions/sub-1",
                    "snapshot": {"path": "submissions/bn254-gt-dlp/demo-v1"},
                    "verdict": "same_bug_reproduced",
                    "impact_observation": "affected_gate_failure",
                    "impact": {"corrected_failed_checks": ["peel_ok"], "survival_inflation": 13.69},
                }],
            }
            btext = reporting.write_batch_report(batch_report, root / "reports").read_text()
            self.assertIn("../ev/sub-1.json", btext)
            self.assertIn("../ev/report.json", btext)
            self.assertNotIn(str(root), btext)


if __name__ == "__main__":
    unittest.main()
