#!/usr/bin/env python3
"""Deterministic pure-stdlib verification script for all quantitative tables in the paper.

Verifies from first principles (60-digit Decimal + exact repo datasets):
  1. Factorized decomposition of Stage-3 EI/EK changes across v85/v86, v109, and v112
     (initial-degree cutoff C < 100 vs. lower bound 20b vs. midpoint quadrature vs.
      the used_cols skip in Sullivan's legacy repro helper).
  2. Bin-by-bin quadrature dominance (a_right < a_mid and b_right > b_mid) across all
     2,060 bins of v85/v86 (670), v109 (670), and v112 (720).
  3. 60-digit Decimal verification of the 101-point v112 Dickman kappa_rho grid tables
     (kfLoTab_v112, kgLoTab_v112) and O = log2_U_z6(66, 66) used in H3Lean.V112AuditAndBridges.
  4. Stage-3->4 reconciliation of our EI-only v112 repair D1 against Sullivan's hardcoded
     h = 0.4 critique (793.9x survival inflation, 9.21x 2-core coverage gap), plus the
     v115 supercritical AW = 0.8 (52.8-bit) check.
  5. Exact CurveSmash-to-complete-scalar-Ir unit bridge (+log2(20,000 / 0.39) = +15.646166 b)
     and 172-submission leaderboard census verification from data/ai-validated-leaderboard-audit.json.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from decimal import Decimal, localcontext
from pathlib import Path
from typing import Any, Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT))
from leaderboard_audit import percolation_ref as pr  # noqa: E402

LN2 = math.log(2.0)
BRIDGE_BITS = math.log2(20000.0 / 0.39)


def _kap_f64(u: float, t: float) -> float:
    with localcontext() as ctx:
        ctx.prec = 60
        du = Decimal(str(u))
        dt = Decimal(str(t))
        denom = pr.dickman_rho_decimal(du)
        if denom <= 0:
            return 0.0
        return float(pr.dickman_rho_decimal(du - dt) / denom)


def _build_kap_table(u_dec: Decimal, fb_dec: Decimal, low_bits: float, midpoint: bool) -> List[Tuple[float, float, float]]:
    """Build (e_eval, kap, e_lo) tuples in 60-digit Decimal."""
    steps = int(round((float(fb_dec) - low_bits) * 10.0))
    out: List[Tuple[float, float, float]] = []
    with localcontext() as ctx:
        ctx.prec = 60
        denom = pr.dickman_rho_decimal(u_dec)
        d_low = Decimal(str(low_bits))
        step = Decimal("0.1")
        half = Decimal("0.05")
        for s in range(steps):
            e_lo = d_low + step * Decimal(s)
            e_eval = (e_lo + half) if midpoint else (e_lo + step)
            kap = float(pr.dickman_rho_decimal(u_dec - e_eval / fb_dec) / denom)
            out.append((float(e_eval), kap, float(e_lo)))
    return out


def solve_ei_variant(
    lf: float,
    lg: float,
    exc: float,
    nf: float,
    ng: float,
    texc_rel: float,
    low_bits: float = 30.0,
    bug_g: bool = False,
    bug_k: bool = False,
    midpoint: bool = False,
) -> Dict[str, Any]:
    """Solve EI/EK fixed point under specified cutoff, lower bound, and quadrature rule."""
    with localcontext() as ctx:
        ctx.prec = 60
        log2_u = float(pr.log2_u_z6_decimal(Decimal(str(lf)), Decimal(str(lg))))
    bin_fac = (2.0 ** 0.05 - 2.0 ** (-0.05)) / LN2
    bins: List[Tuple[float, float]] = []
    for norm_bits, fb_bits in ((nf, lf), (ng, lg)):
        u_dec = Decimal(str(norm_bits)) / Decimal(str(fb_bits))
        fb_dec = Decimal(str(fb_bits))
        for e_eval, kap, e_lo in _build_kap_table(u_dec, fb_dec, low_bits, midpoint):
            e_hi = e_lo + 0.1
            c_bin = (2.0 ** (log2_u - e_eval)) * 6.0 * kap
            w_bin = (kap * bin_fac / e_eval) if midpoint else (kap * math.log(e_hi / e_lo))
            bins.append((c_bin, w_bin))

    def solve_h(ev: float) -> float:
        h = 1.0
        for _ in range(500):
            f = 1.0 - h
            b_acc = 0.0
            for c_bin, w_bin in bins:
                c0 = c_bin * ev
                if bug_g and c0 >= 100.0:
                    continue
                cf = c0 * f
                if cf < 700.0:
                    b_acc += w_bin * math.exp(-cf)
            hn = 1.0 - math.exp(-b_acc)
            if abs(hn - h) < 1e-13:
                return hn
            h = hn
        return h

    def surp(ev: float) -> Tuple[float, float]:
        hv = solve_h(ev)
        g = ev * (1.0 - hv)
        cols = 0.0
        for c_bin, w_bin in bins:
            if bug_k and (c_bin * ev) >= 100.0:
                continue
            lam = c_bin * g
            cols += (w_bin / c_bin) * (1.0 - (1.0 + lam) * math.exp(-lam) if lam < 700.0 else 1.0)
        return hv, g - cols

    hv, sp = surp(exc)
    lo, hi = 0.005, 1.0
    for _ in range(34):
        mid = 0.5 * (lo + hi)
        if surp(mid)[1] <= 10.0 * texc_rel:
            lo = mid
        else:
            hi = mid
    return {
        "log2_U": log2_u,
        "h": hv,
        "one_minus_h": 1.0 - hv,
        "surplus_u": sp,
        "exc_crit": hi,
        "stalls": sp <= 10.0 * texc_rel,
    }


def check_binwise_quadrature_dominance() -> Dict[str, Dict[str, Any]]:
    """Verify a_right < a_mid and b_right > b_mid across every bin of v85/v86, v109, v112."""
    bin_fac = (2.0 ** 0.05 - 2.0 ** (-0.05)) / LN2
    cases = {
        "v85_v86": (63.5, 63.5, 365.05, 460.18),
        "v109": (63.5, 63.5, 364.89, 460.14),
        "v112": (66.0, 66.0, 362.3047, 459.4895),
    }
    out: Dict[str, Dict[str, Any]] = {}
    for name, (lf, lg, nf, ng) in cases.items():
        with localcontext() as ctx:
            ctx.prec = 60
            o_val = float(pr.log2_u_z6_decimal(Decimal(str(lf)), Decimal(str(lg))))
        viol_a = 0
        viol_b = 0
        total = 0
        max_a_ratio = 0.0
        min_b_ratio = 1e9
        for norm_b, fb_b in ((nf, lf), (ng, lg)):
            u_dec = Decimal(str(norm_b)) / Decimal(str(fb_b))
            fb_dec = Decimal(str(fb_b))
            r_tab = _build_kap_table(u_dec, fb_dec, 30.0, midpoint=False)
            m_tab = _build_kap_table(u_dec, fb_dec, 30.0, midpoint=True)
            for (e_hi, k_hi, e_lo), (e_mid, k_mid, _) in zip(r_tab, m_tab):
                a_r = (2.0 ** (o_val - e_hi)) * 6.0 * k_hi
                a_m = (2.0 ** (o_val - e_mid)) * 6.0 * k_mid
                b_r = k_hi * math.log(e_hi / e_lo)
                b_m = k_mid * bin_fac / e_mid
                total += 1
                if not (a_r < a_m):
                    viol_a += 1
                if not (b_r > b_m):
                    viol_b += 1
                max_a_ratio = max(max_a_ratio, a_r / a_m)
                min_b_ratio = min(min_b_ratio, b_r / b_m)
        out[name] = {
            "total_bins": total,
            "viol_a_right_lt_mid": viol_a,
            "viol_b_right_gt_mid": viol_b,
            "max_a_ratio": round(max_a_ratio, 6),
            "min_b_ratio": round(min_b_ratio, 6),
        }
    return out


def verify_v112_lean_grid() -> Dict[str, Any]:
    """Verify the 101-point v112 Dickman kappa_rho grid & O(66,66) used in Lean 4."""
    with localcontext() as ctx:
        ctx.prec = 60
        lf = Decimal("66.0")
        lg = Decimal("66.0")
        nf = Decimal("362.3047")
        ng = Decimal("459.4895")
        o_dec = pr.log2_u_z6_decimal(lf, lg)
        uf = nf / lf
        ug = ng / lg
        rho_uf = pr.dickman_rho_decimal(uf)
        rho_ug = pr.dickman_rho_decimal(ug)
        kf_tab = [
            int(pr.dickman_rho_decimal(uf - (Decimal("46.0") + Decimal("0.2") * k) / lf) / rho_uf * 1000)
            for k in range(101)
        ]
        kg_tab = [
            int(pr.dickman_rho_decimal(ug - (Decimal("46.0") + Decimal("0.2") * k) / lg) / rho_ug * 1000)
            for k in range(101)
        ]
        # Verify grid brackets for all 100 two-bin bands k = 0..99 (S = 160+2k, 161+2k)
        ok_grid = True
        for k in range(100):
            f_lo = Decimal("30.1") + Decimal("0.1") * Decimal(160 + 2 * k)
            f_hi = Decimal("30.1") + Decimal("0.1") * Decimal(161 + 2 * k)
            kf_lo_v = pr.dickman_rho_decimal(uf - f_lo / lf) / rho_uf
            kf_hi_v = pr.dickman_rho_decimal(uf - f_hi / lf) / rho_uf
            kg_lo_v = pr.dickman_rho_decimal(ug - f_lo / lg) / rho_ug
            kg_hi_v = pr.dickman_rho_decimal(ug - f_hi / lg) / rho_ug
            if not (Decimal(kf_tab[k]) / 1000 <= kf_lo_v and kf_hi_v <= Decimal(kf_tab[k + 1] + 1) / 1000):
                ok_grid = False
            if not (Decimal(kg_tab[k]) / 1000 <= kg_lo_v and kg_hi_v <= Decimal(kg_tab[k + 1] + 1) / 1000):
                ok_grid = False
        o_in_bracket = (Decimal("58.9319") <= o_dec <= Decimal("58.9320"))
    return {
        "O_66_66_str": str(o_dec)[:24],
        "O_in_58p9319_58p9320": o_in_bracket,
        "grid_points": len(kf_tab),
        "all_100_bands_bracketed": ok_grid,
    }


def check_d1_vs_0p4_and_v115_aw() -> Dict[str, Any]:
    """Compute Stage-3->4 survival gap on our EI-only v112 repair D1, and AW=0.8 check on Sullivan v115."""
    v112_json = json.loads((REPO_ROOT / "leader-v112" / "results" / "v112_repro_and_fix.json").read_text())
    d1 = [r for r in v112_json["recalculated_regimes"] if r["id"] == "D1"][0]
    lf, lg, exc = float(d1["lf"]), float(d1["lg"]), float(d1["exc"])
    nf, ng = float(d1["nf_rel"]), float(d1["ng_rel"])
    surv_d1 = float(d1["one_minus_h"])
    with localcontext() as ctx:
        ctx.prec = 60
        log2_u_d1 = float(pr.log2_u_z6_decimal(Decimal(str(lf)), Decimal(str(lg))))
        log2_u_544 = float(pr.log2_u_z6_decimal(Decimal("54.4"), Decimal("54.4")))
    log2_r_d1 = log2_u_d1 + math.log2(exc)
    log2_core_r_d1 = log2_r_d1 + math.log2(surv_d1)
    d1_profile = []
    for e_bit in (48.0, 50.0, 52.0, 53.0, 54.0, 54.3):
        mf = 6.0 * (2.0 ** (log2_r_d1 - e_bit)) * _kap_f64(nf / lf, e_bit / lf)
        mg = 6.0 * (2.0 ** (log2_r_d1 - e_bit)) * _kap_f64(ng / lg, e_bit / lg)
        lam_f = mf * surv_d1
        lam_g = mg * surv_d1
        d1_profile.append({
            "E": e_bit,
            "M_f": round(mf, 2),
            "lam_f_true": round(lam_f, 4),
            "G_true_f": round(math.exp(-lam_f), 4),
            "G_legacy_0p4_f": float(f"{math.exp(-0.6 * mf):.3e}"),
            "lam_g_true": round(lam_g, 4),
            "G_true_g": round(math.exp(-lam_g), 4),
        })

    # Sullivan v115 supercritical check at AW = 0.8 (E = 0.8 * 66 = 52.8b):
    # v115_pi ADAPTIVE.md: lf=lg=66, exc=0.215, peel_h=0.991496, log2_rels=56.716648, nf=381.91, ng=464.44
    surv_115 = 1.0 - 0.991496
    e_aw = 52.8
    mf_115 = 6.0 * (2.0 ** (56.716648 - e_aw)) * _kap_f64(381.91 / 66.0, e_aw / 66.0)
    mg_115 = 6.0 * (2.0 ** (56.716648 - e_aw)) * _kap_f64(464.44 / 66.0, e_aw / 66.0)
    return {
        "d1": {
            "lf": lf,
            "lg": lg,
            "exc": exc,
            "nf_rel": nf,
            "ng_rel": ng,
            "one_minus_h": surv_d1,
            "log2_U": round(log2_u_d1, 6),
            "log2_R": round(log2_r_d1, 6),
            "log2_core_R": round(log2_core_r_d1, 6),
            "log2_U_54p4": round(log2_u_544, 6),
            "survival_inflation_vs_0p4_x": round(0.60 / surv_d1, 2),
            "two_core_coverage_gap_x": round(2.0 ** (log2_u_544 - log2_core_r_d1), 2),
            "below_54p4_profile": d1_profile,
        },
        "sullivan_v115_aw_0p8_check": {
            "E_bits": e_aw,
            "lam_f": round(mf_115 * surv_115, 3),
            "exp_neg_lam_f": float(f"{math.exp(-mf_115 * surv_115):.4e}"),
            "lam_g": round(mg_115 * surv_115, 3),
            "exp_neg_lam_g": float(f"{math.exp(-mg_115 * surv_115):.4e}"),
        },
    }


def check_leaderboard_census() -> Dict[str, Any]:
    """Verify exact 172-submission census counts from data/ai-validated-leaderboard-audit.json."""
    audit = json.loads((REPO_ROOT / "data" / "ai-validated-leaderboard-audit.json").read_text())
    entries = audit.get("entries", [])
    total = len(entries)
    buggy = [e for e in entries if e.get("has_ei_cutoff_bug")]
    peel_fail = [e for e in buggy if str(e.get("category", "")).startswith("yes_peel_ok_fails")]
    ledger_fail = [e for e in buggy if e.get("category") == "yes_downstream_fails"]
    all_pass = [e for e in buggy if e.get("category") == "yes_gate_passes_zero_delta"]
    pre_ei = [e for e in entries if e.get("category") == "no_pre_ei_stnfs"]
    rho = [e for e in entries if e.get("category") == "no_rho_or_non_ei"]
    by_author: Dict[str, int] = {}
    for e in buggy:
        a = e.get("submitter", "unknown")
        by_author[a] = by_author.get(a, 0) + 1
    return {
        "total_entries": total,
        "buggy_count": len(buggy),
        "peel_ok_fails_count": len(peel_fail),
        "ledger_fails_count": len(ledger_fail),
        "all_pass_count": len(all_pass),
        "pre_ei_stnfs_count": len(pre_ei),
        "rho_count": len(rho),
        "buggy_by_author": by_author,
    }


def run_all() -> Dict[str, Any]:
    # 1. Factorized decomposition on v85/v86, v109, v112
    decomp: Dict[str, Dict[str, Any]] = {}
    for label, lf, lg, exc, nf, ng, texc in (
        ("v85_v86", 63.5, 63.5, 0.0394, 365.05, 460.18, 2.0e-6),
        ("v109", 63.5, 63.5, 0.0387, 364.89, 460.14, 2.0e-6),
        ("v112", 66.0, 66.0, 0.0230, 362.3047, 459.4895, 1.5e-6),
    ):
        r_bug = solve_ei_variant(lf, lg, exc, nf, ng, texc, low_bits=30.0, bug_g=True, bug_k=False, midpoint=False)
        r_fix = solve_ei_variant(lf, lg, exc, nf, ng, texc, low_bits=30.0, bug_g=False, bug_k=False, midpoint=False)
        r_low20 = solve_ei_variant(lf, lg, exc, nf, ng, texc, low_bits=20.0, bug_g=False, bug_k=False, midpoint=False)
        r_mid30 = solve_ei_variant(lf, lg, exc, nf, ng, texc, low_bits=30.0, bug_g=False, bug_k=False, midpoint=True)
        r_mid20 = solve_ei_variant(lf, lg, exc, nf, ng, texc, low_bits=20.0, bug_g=False, bug_k=False, midpoint=True)
        entry: Dict[str, Any] = {
            "buggy_upstream": r_bug,
            "our_ei_fix_only": r_fix,
            "ei_fix_plus_low20": r_low20,
            "ei_fix_plus_midpoint30": r_mid30,
            "sullivan_full_midpoint20": r_mid20,
            "cutoff_collapse_ratio": round(r_bug["one_minus_h"] / r_fix["one_minus_h"], 3),
            "midpoint_relaxation_pct": round(100.0 * (r_mid20["one_minus_h"] / r_fix["one_minus_h"] - 1.0), 2),
        }
        if label == "v85_v86":
            entry["sullivan_legacy_repro_helper"] = solve_ei_variant(
                lf, lg, exc, nf, ng, 3.0e-5, low_bits=20.0, bug_g=True, bug_k=True, midpoint=False
            )
        decomp[label] = entry

    quad = check_binwise_quadrature_dominance()
    v112_grid = verify_v112_lean_grid()
    d1_rec = check_d1_vs_0p4_and_v115_aw()
    census = check_leaderboard_census()

    # Exact unit-bridge integer power check (15.646 < log2(20000/0.39) < 15.647)
    bridge_ok = (2 ** 15646) * (39 ** 1000) < (2000000 ** 1000) < (2 ** 15647) * (39 ** 1000)

    checks = {
        "v85_cutoff_causes_gt_13x_drop": decomp["v85_v86"]["cutoff_collapse_ratio"] > 13.0,
        "v112_cutoff_causes_gt_6p5x_drop": decomp["v112"]["cutoff_collapse_ratio"] > 6.5,
        "midpoint_relaxes_survival_upward_on_all_three": all(
            decomp[k]["midpoint_relaxation_pct"] > 5.0 for k in ("v85_v86", "v109", "v112")
        ),
        "zero_binwise_quadrature_violations_2060_bins": all(
            v["viol_a_right_lt_mid"] == 0 and v["viol_b_right_gt_mid"] == 0 for v in quad.values()
        ),
        "v112_lean_101pt_grid_verified": v112_grid["O_in_58p9319_58p9320"] and v112_grid["all_100_bands_bracketed"],
        "d1_vs_0p4_inflation_gt_790x": d1_rec["d1"]["survival_inflation_vs_0p4_x"] > 790.0,
        "unit_bridge_1e3_bit_cert": bridge_ok,
        "census_172_entries_50_buggy": (
            census["total_entries"] == 172
            and census["buggy_count"] == 50
            and census["peel_ok_fails_count"] == 18
            and census["ledger_fails_count"] == 24
            and census["all_pass_count"] == 8
            and census["pre_ei_stnfs_count"] == 96
            and census["rho_count"] == 26
        ),
    }
    return {
        "all_ok": all(checks.values()),
        "checks": checks,
        "bridge_bits": round(BRIDGE_BITS, 9),
        "factorized_decomposition": decomp,
        "binwise_quadrature_dominance": quad,
        "v112_lean_grid": v112_grid,
        "stage34_reconciliation": d1_rec,
        "leaderboard_census": census,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify all quantitative tables in the paper.")
    parser.add_argument("--json", action="store_true", help="Emit JSON output")
    args = parser.parse_args()
    res = run_all()
    if args.json:
        print(json.dumps(res, indent=2))
    else:
        print("=== Paper Quantitative Verification ===")
        for label, d in res["factorized_decomposition"].items():
            print(f"\n[{label}] cutoff collapse={d['cutoff_collapse_ratio']}x, midpoint shift={d['midpoint_relaxation_pct']:+.2f}%")
            for k in ("buggy_upstream", "our_ei_fix_only", "ei_fix_plus_low20", "sullivan_full_midpoint20"):
                r = d[k]
                print(f"  {k:26s}: h={r['h']:.6f}, 1-h={r['one_minus_h']:.4e}, surp={r['surplus_u']:.4e}, exc_crit={r['exc_crit']:.6f}, stalls={r['stalls']}")
            if "sullivan_legacy_repro_helper" in d:
                r = d["sullivan_legacy_repro_helper"]
                print(f"  {'sullivan_legacy_helper':26s}: h={r['h']:.6f}, 1-h={r['one_minus_h']:.4e}, surp={r['surplus_u']:.4e}, exc_crit={r['exc_crit']:.6f}, stalls={r['stalls']}")
        print("\n[Binwise Quadrature Dominance]", json.dumps(res["binwise_quadrature_dominance"]))
        print("[v112 Lean Grid]", json.dumps(res["v112_lean_grid"]))
        print("[D1 vs 0.4]", json.dumps({k: v for k, v in res["stage34_reconciliation"]["d1"].items() if k != "below_54p4_profile"}))
        print("[D1 Profile]", json.dumps(res["stage34_reconciliation"]["d1"]["below_54p4_profile"]))
        print("[v115 AW=0.8]", json.dumps(res["stage34_reconciliation"]["sullivan_v115_aw_0p8_check"]))
        print("[Census]", json.dumps(res["leaderboard_census"]))
        print("\n[Checks] all_ok =", res["all_ok"])
        for k, v in res["checks"].items():
            print(f"  [{'PASS' if v else 'FAIL'}] {k}")
    return 0 if res["all_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
