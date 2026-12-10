#!/usr/bin/env python3
"""
Reproducible forensic audit of the percolation & filtering-simulator bugs in
soispoke's BN254 GT-DLP submission `bn254-c6-v109-gt`
(Layr-Labs/curvesma.sh commit 32bc328cc3dd6cc13366037229b85f2b99f06346, PR #6232,
Yukon AI validity: valid, claimed score: 75.564899379).

Runs against the commit-pinned, SHA-256-verified upstream snapshot in ./upstream/
(fetched automatically from Layr-Labs/curvesma.sh @ 32bc328cc3 if absent).
"""

import bisect
import concurrent.futures
from decimal import Decimal, localcontext
import hashlib
import json
import math
import os
import pathlib
import random
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent
UPSTREAM = ROOT / "upstream"
RESULTS_DIR = ROOT / "results"
RESULTS_DIR.mkdir(parents=True, exist_ok=True)


def verify_manifest() -> dict:
    manifest = json.loads((UPSTREAM / "MANIFEST.sha256.json").read_text())
    missing = [name for name in manifest["files"] if not (UPSTREAM / name).exists()]
    if missing:
        fetcher = ROOT.parent / "scripts" / "fetch_v109_upstream.py"
        subprocess.run([sys.executable, str(fetcher)], check=True)
    verified = 0
    for name, info in manifest["files"].items():
        p = UPSTREAM / name
        assert p.exists(), f"Missing upstream file: {name}"
        data = p.read_bytes()
        assert len(data) == info["size"], f"Size mismatch for {name}"
        sha = hashlib.sha256(data).hexdigest()
        assert sha == info["sha256"], f"SHA-256 mismatch for {name}"
        if "git_sha" in info:
            gsha = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            assert gsha == info["git_sha"], f"Git blob SHA-1 mismatch for {name}"
        verified += 1
    return {"commit": manifest["commit"], "path": manifest["path"], "files_verified": verified}


def run_audit(pkg_dir: pathlib.Path) -> tuple[int, float, dict]:
    t0 = time.time()
    proc = subprocess.run(
        [sys.executable, "audit_bn_cm.py"],
        cwd=str(pkg_dir),
        capture_output=True,
        text=True,
    )
    elapsed = time.time() - t0
    if not proc.stdout.strip():
        raise RuntimeError(f"audit_bn_cm.py produced no stdout (rc={proc.returncode}): {proc.stderr}")
    return proc.returncode, round(elapsed, 3), json.loads(proc.stdout)


def extract_code_excerpts() -> dict:
    mlines = (UPSTREAM / "model_bn254_v6.py").read_text().splitlines()
    vlines = (UPSTREAM / "verify_bn254_v6.py").read_text().splitlines()
    alines = (UPSTREAM / "audit_bn_cm.py").read_text().splitlines()
    dlines = (UPSTREAM / "descent_bn254_v6.py").read_text().splitlines()

    def snip(lines, start_1, end_1):
        return [{"line": i, "code": lines[i - 1]} for i in range(start_1, end_1 + 1)]

    # Locate peel_ok in audit_bn_cm.py
    peel_ok_line = next(i for i, l in enumerate(alines, 1) if "peel_ok=" in l)
    peel_ok_idx = alines[peel_ok_line - 1].index("peel_ok=")
    peel_ok_excerpt = alines[peel_ok_line - 1][max(0, peel_ok_idx - 20) : peel_ok_idx + 120]

    # Locate peel_h in descent_bn254_v6.py
    desc_peel_line = next(i for i, l in enumerate(dlines, 1) if "peel_h if D>=544" in l)

    return {
        "model_OP_line_226": {"line": 226, "code": mlines[225]},
        "model_EI_lines_956_983": snip(mlines, 956, 983),
        "model_bug_line_966": {"line": 966, "code": mlines[965]},
        "model_correct_guard_line_976": {"line": 976, "code": mlines[975]},
        "model_la_peel_chain_lines_1082_1088": snip(mlines, 1082, 1088),
        "model_peel_h_call_line_1085": {"line": 1085, "code": mlines[1084]},
        "verify_d_lines_434_441": snip(vlines, 434, 441),
        "verify_filtsim_v69_hardcode_line_443": {"line": 443, "code": vlines[442]},
        "verify_filtsim_AW_lines_454_467": snip(vlines, 454, 467),
        "audit_peel_ok": {"line": peel_ok_line, "excerpt": peel_ok_excerpt},
        "descent_peel_h": {"line": desc_peel_line, "code": dlines[desc_peel_line - 1]},
    }


def bin_by_bin_ei_audit(lf: float, lg: float, exc: float, nf: float, ng: float) -> dict:
    sys.path.insert(0, str(UPSTREAM))
    import model_bn254_v6 as M

    O = M.log2_U_z6(lf, lg)
    bins = []
    for side, P, B in (("f", nf, lf), ("g", ng, lg)):
        Q = P / B
        R = int(round((B - 30.0) * 10))
        for S in range(R):
            I = 30.0 + S * 0.1
            F_hi = I + 0.1
            J = M.kappa_rho(Q, F_hi / B)
            a_i = (2.0 ** (O - F_hi)) * 6.0 * J
            b_i = J * math.log(F_hi / I)
            bins.append(
                {
                    "side": side,
                    "S": S,
                    "lo_bits": round(I, 1),
                    "hi_bits": round(F_hi, 1),
                    "kappa_rho": J,
                    "a_i": a_i,
                    "b_i": b_i,
                    "C_init": a_i * exc,
                    "dropped_by_v109_bug": (a_i * exc) >= 100.0,
                }
            )

    def solve_ei(buggy: bool):
        def T(e_val: float) -> float:
            h = 1.0
            for _ in range(200):
                F_surv = 1.0 - h
                B_sum = 0.0
                for b in bins:
                    C = b["a_i"] * e_val
                    cond = (C < 1e2) if buggy else (C * F_surv < 1e2)
                    if cond:
                        B_sum += b["b_i"] * math.exp(-C * F_surv)
                h_new = 1.0 - math.exp(-B_sum)
                if abs(h_new - h) < 1e-12:
                    return h_new
                h = h_new
            return h

        def K(e_val: float):
            h = T(e_val)
            g_surv = e_val * (1.0 - h)
            cols = 0.0
            for b in bins:
                arg = b["a_i"] * g_surv
                cols += (b["b_i"] / b["a_i"]) * (1.0 - (1.0 + arg) * math.exp(-arg) if arg < 1e2 else 1.0)
            return h, g_surv, cols, g_surv - cols

        h, g_surv, cols, surp = K(exc)
        lo, hi = 0.01, 1.0
        for _ in range(44):
            mid = 0.5 * (lo + hi)
            if K(mid)[3] <= 10.0 * M.TEXC_REL:
                lo = mid
            else:
                hi = mid
        return {
            "h": h,
            "one_minus_h": 1.0 - h,
            "g_surv_rows_per_U": g_surv,
            "surv_cols_per_U": cols,
            "surplus_u": surp,
            "exc_crit": hi,
            "stalls": surp <= 10.0 * M.TEXC_REL,
            "peel_ok": (surp > 10.0 * M.TEXC_REL) and (hi < exc),
        }

    buggy = solve_ei(buggy=True)
    fixed = solve_ei(buggy=False)

    dropped_f = [b for b in bins if b["side"] == "f" and b["dropped_by_v109_bug"]]
    dropped_g = [b for b in bins if b["side"] == "g" and b["dropped_by_v109_bug"]]
    kept = [b for b in bins if not b["dropped_by_v109_bug"]]

    # Representative omitted bins in the critical [42, 51]-bit peeling cascade
    F_true = fixed["one_minus_h"]
    omitted_samples = []
    for target_hi in [42.0, 44.0, 46.0, 48.0, 50.0, 51.0]:
        for side in ("f", "g"):
            b = next(x for x in bins if x["side"] == side and abs(x["hi_bits"] - target_hi) < 1e-6)
            cf = b["C_init"] * F_true
            omitted_samples.append(
                {
                    "side": side,
                    "bits": f"[{b['lo_bits']:.1f}, {b['hi_bits']:.1f}]",
                    "C_init": round(b["C_init"], 2),
                    "C_times_F_true": round(cf, 4),
                    "exp_minus_CF": round(math.exp(-cf), 6),
                    "b_i": round(b["b_i"], 6),
                    "dropped_B_contrib": round(b["b_i"] * math.exp(-cf), 6),
                    "dropped_by_bug": b["dropped_by_v109_bug"],
                }
            )

    # Total B contribution at h_true coming strictly from the 424 dropped bins vs 246 kept bins
    B_from_kept = sum(b["b_i"] * math.exp(-b["C_init"] * F_true) for b in kept)
    B_from_dropped = sum(
        b["b_i"] * math.exp(-b["C_init"] * F_true)
        for b in bins
        if b["dropped_by_v109_bug"] and b["C_init"] * F_true < 100.0
    )

    # Independent 60-digit Decimal fixed-point cross-check with ZERO exponential cutoff
    # (converts the upstream float64 bin coefficients exactly into Decimal).
    with localcontext() as ctx:
        ctx.prec = 60
        dec_exc = Decimal(exc)
        dec_bins = [(Decimal(b["a_i"]), Decimal(b["b_i"])) for b in bins]
        one = Decimal(1)
        h_dec = one
        residual = one
        iters = 0
        for it in range(1, 500):
            f_dec = one - h_dec
            b_sum = Decimal(0)
            for a_d, b_d in dec_bins:
                b_sum += b_d * (-(a_d * dec_exc * f_dec)).exp()
            h_next = one - (-b_sum).exp()
            residual = abs(h_next - h_dec)
            h_dec = h_next
            iters = it
            if residual < Decimal("1e-45"):
                break
        f_dec = one - h_dec
        g_dec = dec_exc * f_dec
        cols_dec = Decimal(0)
        for a_d, b_d in dec_bins:
            arg = a_d * g_dec
            cols_dec += (b_d / a_d) * (one - (one + arg) * (-arg).exp())
        surp_dec = g_dec - cols_dec
        decimal_crosscheck = {
            "precision_digits": 60,
            "truncation_used": False,
            "iterations": iters,
            "fixed_point_residual": f"{residual:.3e}",
            "h": str(h_dec),
            "one_minus_h": f"{f_dec:.15e}",
            "surplus_u": f"{surp_dec:.15e}",
            "stall_threshold": f"{Decimal('2e-5'):.6e}",
            "stalls": bool(surp_dec <= Decimal("2e-5")),
            "below_texc_rel": bool(surp_dec < Decimal("2e-6")),
            "abs_diff_h_vs_float64": abs(float(h_dec) - fixed["h"]),
            "abs_diff_surplus_vs_float64": abs(float(surp_dec) - fixed["surplus_u"]),
        }

    # Numerical compatibility check of v109's norms against the 41-point Dickman grid
    # (kfLoTab, kgLoTab) used as explicit hypotheses in H3Lean/PercolationAudit.lean.
    kf_lo_tab = [
        7152, 7310, 7472, 7637, 7806, 7979, 8155, 8335, 8519, 8707,
        8898, 9094, 9294, 9498, 9707, 9920, 10137, 10359, 10586, 10817,
        11054, 11295, 11542, 11793, 12050, 12313, 12581, 12854, 13133, 13419,
        13710, 14007, 14310, 14620, 14936, 15259, 15588, 15924, 16268, 16618, 16976,
    ]
    kg_lo_tab = [
        8900, 9122, 9349, 9582, 9820, 10064, 10314, 10570, 10833, 11102,
        11377, 11659, 11948, 12244, 12547, 12857, 13175, 13500, 13834, 14175,
        14525, 14883, 15250, 15626, 16010, 16404, 16808, 17221, 17644, 18077,
        18521, 18975, 19441, 19917, 20405, 20904, 21416, 21939, 22475, 23024, 23586,
    ]
    kf_vals = [b["kappa_rho"] for b in bins if b["side"] == "f"]
    kg_vals = [b["kappa_rho"] for b in bins if b["side"] == "g"]
    lean_grid_check = {
        "O_in_bracket": (56.4889 <= O <= 56.4890),
        "all_160_grid_bounds_hold": all(
            (kf_lo_tab[k] / 1000.0 <= kf_vals[135 + 5 * k])
            and (kf_vals[139 + 5 * k] <= (kf_lo_tab[k + 1] + 1) / 1000.0)
            and (kg_lo_tab[k] / 1000.0 <= kg_vals[135 + 5 * k])
            and (kg_vals[139 + 5 * k] <= (kg_lo_tab[k + 1] + 1) / 1000.0)
            for k in range(40)
        ),
        "min_margin_kf_lo": min(kf_vals[135 + 5 * k] - kf_lo_tab[k] / 1000.0 for k in range(40)),
        "min_margin_kf_hi": min((kf_lo_tab[k + 1] + 1) / 1000.0 - kf_vals[139 + 5 * k] for k in range(40)),
        "min_margin_kg_lo": min(kg_vals[135 + 5 * k] - kg_lo_tab[k] / 1000.0 for k in range(40)),
        "min_margin_kg_hi": min((kg_lo_tab[k + 1] + 1) / 1000.0 - kg_vals[139 + 5 * k] for k in range(40)),
        "kf_monotone_and_ge1": all(kf_vals[i] >= 1.0 for i in range(335))
        and all(kf_vals[i] <= kf_vals[i + 1] for i in range(334)),
        "kg_monotone_and_ge1": all(kg_vals[i] >= 1.0 for i in range(335))
        and all(kg_vals[i] <= kg_vals[i + 1] for i in range(334)),
    }

    return {
        "params": {"lf": lf, "lg": lg, "exc": exc, "nf": nf, "ng": ng, "log2_U": O, "TEXC_REL": M.TEXC_REL},
        "total_bins": len(bins),
        "dropped_bins_total": len(dropped_f) + len(dropped_g),
        "dropped_bins_f": len(dropped_f),
        "dropped_bins_g": len(dropped_g),
        "dropped_f_hi_max_bits": max(b["hi_bits"] for b in dropped_f),
        "dropped_g_hi_max_bits": max(b["hi_bits"] for b in dropped_g),
        "kept_bins_total": len(kept),
        "sum_b_all": sum(b["b_i"] for b in bins),
        "sum_b_kept_buggy": sum(b["b_i"] for b in kept),
        "B_at_h_true_from_kept": B_from_kept,
        "B_at_h_true_from_dropped": B_from_dropped,
        "buggy_EI": buggy,
        "corrected_EI": fixed,
        "decimal_60digit_zero_truncation_crosscheck": decimal_crosscheck,
        "lean_v109_grid_compatibility_check": lean_grid_check,
        "one_minus_h_inflation_ratio": buggy["one_minus_h"] / fixed["one_minus_h"],
        "surplus_u_inflation_ratio": buggy["surplus_u"] / fixed["surplus_u"],
        "exc_crit_ratio": fixed["exc_crit"] / buggy["exc_crit"],
        "omitted_band_samples": omitted_samples,
    }


def filtsim_aw_audit(
    lf: float,
    lg: float,
    nf: float,
    ng: float,
    exc: float,
    log2U: int = 20,
    seeds: tuple[int, ...] = (201, 202, 203, 204, 205),
) -> dict:
    """
    Density-evolution sensitivity audit on the length-q large-prime column probability
    slice A7[:q] generated by the sampling distribution of verify_bn254_v6.py:454-467
    (evaluated at v109 parameters across AW in {0.80, 0.75, 0.70, 0.65, 0.60} and
    multiple RNG seeds).

    Scope note: This isolates the large-prime column slice A7[:q] and runs 2-core
    density evolution; it does NOT include the explicit small-prime columns range(q, AJ)
    and does NOT execute the full stochastic peeling+merge loop of verify_live_filtsim_z6.
    """
    sys.path.insert(0, str(UPSTREAM))
    import model_bn254_v6 as M

    ln2 = math.log(2.0)
    u, v, Cf, Cg, Bd = lf, lg, nf, ng, exc
    B4, B5 = Cf / u, Cg / v
    Bh = (2.0**u) / (u * ln2)
    Ck = (2.0**v) / (v * ln2)
    Bi = Bh + Ck
    Cl = Bh / Bi
    q = 1 << log2U
    Bj = int(round(q * Cl))
    Cm = q - Bj
    n_rows = int(round(Bd * q))
    Bl = Bd * Bi / n_rows

    per_aw_summary = []
    seed0_rows = []
    for AW in [0.80, 0.75, 0.70, 0.65, 0.60]:
        lsmall = min(AW * min(u, v), max(8.0, math.log2(n_rows / 25.0) + math.log2(3.0)))
        Ap = 400
        AX = [AW + (1.0 - AW) * (a + 0.5) / Ap for a in range(Ap)]
        AK, AL = [], []
        B8 = B9 = 0.0
        for b in AX:
            B8 += (2.0 ** (u * (b - 1.0))) / b
            B9 += (2.0 ** (v * (b - 1.0))) / b
            AK.append(B8)
            AL.append(B9)
        AK = [a / B8 for a in AK]
        AL = [a / B9 for a in AL]
        Co = [M.kappa_rho(B4, a) for a in AX]
        Cp = [M.kappa_rho(B5, a) for a in AX]
        Bk = (1.0 - AW) / Ap
        As = Ap - 1

        # Static w_mid omitted from peeling in verify_bn254_v6.py:462-467
        w_mid = 0.0
        for BA, At in ((B4, u), (B5, v)):
            Bo = lsmall / At
            Bp = (AW - Bo) / 200.0
            if Bp > 0:
                for Q_idx in range(200):
                    b = Bo + Bp * (Q_idx + 0.5)
                    w_mid += M.kappa_rho(BA, b) * Bp / b

        seed_results = []
        for seed in seeds:
            rng = random.Random(seed)
            A7 = [0.0] * q
            r = 0
            for _ in range(Bj):
                a0 = rng.random()
                n = min(As, bisect.bisect_left(AK, a0))
                b = AX[n] + (rng.random() - 0.5) * Bk
                o = Bl * Co[n] / (2.0 ** (u * b))
                A7[r] = 1.0 if o > 1.0 else o
                r += 1
            for _ in range(Cm):
                a0 = rng.random()
                n = min(As, bisect.bisect_left(AL, a0))
                b = AX[n] + (rng.random() - 0.5) * Bk
                o = Bl * Cp[n] / (2.0 ** (v * b))
                A7[r] = 1.0 if o > 1.0 else o
                r += 1

            # 2-core density evolution on the large-prime column slice A7[:q]
            h = 1.0
            for _ in range(200):
                F_surv = 1.0 - h
                B_val = sum(p * math.exp(-n_rows * p * F_surv) for p in A7)
                h_new = 1.0 - math.exp(-B_val)
                if abs(h_new - h) < 1e-12:
                    h = h_new
                    break
                h = h_new

            g_surv = exc * (1.0 - h)
            surv_cols_u = sum(
                1.0 - (1.0 + n_rows * p * (1.0 - h)) * math.exp(-n_rows * p * (1.0 - h))
                for p in A7
            ) / q
            seed_results.append(
                {
                    "seed": seed,
                    "sum_A7_large": round(sum(A7), 4),
                    "cols_C_ge_100": sum(1 for p in A7 if n_rows * p >= 100.0),
                    "h_DE_on_A7_large": h,
                    "one_minus_h": 1.0 - h,
                    "E_surv_rows_at_2p20": n_rows * (1.0 - h),
                    "surplus_u_DE": g_surv - surv_cols_u,
                }
            )

        omh_vals = [x["one_minus_h"] for x in seed_results]
        surp_vals = [x["surplus_u_DE"] for x in seed_results]
        erow_vals = [x["E_surv_rows_at_2p20"] for x in seed_results]
        s0 = seed_results[0]
        seed0_rows.append(
            {
                "log2U": log2U,
                "seed": s0["seed"],
                "AW": AW,
                "cutoff_bits": round(AW * u, 2),
                "lsmall_bits": round(lsmall, 2),
                "w_mid_frozen": round(w_mid, 4),
                "cols_C_ge_100": s0["cols_C_ge_100"],
                "h_DE_on_A7_large": s0["h_DE_on_A7_large"],
                "one_minus_h": s0["one_minus_h"],
                "E_surv_rows_at_2p20": s0["E_surv_rows_at_2p20"],
                "surplus_u_DE": s0["surplus_u_DE"],
            }
        )
        per_aw_summary.append(
            {
                "AW": AW,
                "cutoff_bits": round(AW * u, 2),
                "lsmall_bits": round(lsmall, 2),
                "w_mid_frozen": round(w_mid, 4),
                "n_seeds": len(seeds),
                "one_minus_h_mean": sum(omh_vals) / len(omh_vals),
                "one_minus_h_min": min(omh_vals),
                "one_minus_h_max": max(omh_vals),
                "E_surv_rows_mean": sum(erow_vals) / len(erow_vals),
                "surplus_u_DE_mean": sum(surp_vals) / len(surp_vals),
                "surplus_u_DE_min": min(surp_vals),
                "surplus_u_DE_max": max(surp_vals),
            }
        )
    return {
        "scope": "density_evolution_on_large_prime_slice_A7_only_excluding_small_primes_and_stochastic_peeling_merge",
        "log2U": log2U,
        "seeds": list(seeds),
        "seed_201_detail": seed0_rows,
        "multi_seed_summary": per_aw_summary,
    }


def _run_one_stochastic_filtsim(task: tuple[str, float, int, int, float]) -> dict:
    pkg_str, aw, log2U, seed, exc = task
    env = os.environ.copy()
    env["SIM_AW"] = f"{aw:.2f}"
    code = (
        "import json, verify_bn254_v6 as V; "
        f"r = V.verify_live_filtsim_z6({log2U}, seed={seed}, exc_override={exc}); "
        "print(json.dumps({k: r[k] for k in ('ok', 'w_mid', 'lsmall', 'surplus', 'texc', 'ncols', 's0', 'N_sw', 'merges')}))"
    )
    proc = subprocess.run([sys.executable, "-c", code], cwd=pkg_str, env=env, capture_output=True, text=True, check=True)
    data = json.loads(proc.stdout.strip())
    data["AW"] = aw
    data["seed"] = seed
    return data


def full_stochastic_filtsim_aw_audit(
    nf: float,
    ng: float,
    exc: float = 0.0387,
    log2U: int = 22,
    seeds: tuple[int, ...] = (945, 946, 947, 948, 949, 950),
    aws: tuple[float, ...] = (0.80, 0.75, 0.70, 0.65, 0.60),
) -> dict:
    """
    Corroborate Bug #2 in the FULL stochastic peel+merge simulator `verify_live_filtsim_z6`
    patched in a disposable temp copy to v109 parameters (lf=lg=63.5, nf, ng, exc=0.0387)
    at log2U=22 across 6 seeds (945..950) and AW in {0.80, 0.75, 0.70, 0.65, 0.60}.

    Scope note: Finite-scale sensitivity probe (2^22); corroborates Bug #2 in the second
    engine without claiming an unconditional full-scale proof or claiming that lowering AW
    alone fixes all simulator assumptions.
    """
    tmp = pathlib.Path(tempfile.mkdtemp(prefix="v109_bug2_stoch_"))
    try:
        pkg = tmp / "pkg"
        shutil.copytree(UPSTREAM, pkg)
        vp = pkg / "verify_bn254_v6.py"
        src = vp.read_text()
        t1 = "u,v,Cf,Cg,Bd=64.,64.,373.92,462.41,.105 if BY is S else BY"
        r1 = f"u,v,Cf,Cg,Bd=63.5,63.5,{nf:.4f},{ng:.4f},.105 if BY is S else BY"
        t2 = "AW=.8;B6="
        r2 = "AW=float(__import__('os').environ.get('SIM_AW','0.8'));B6="
        assert src.count(t1) == 1, "Expected unique v69 default line in verify_bn254_v6.py"
        assert src.count(t2) == 1, "Expected unique AW=.8 line in verify_bn254_v6.py"
        vp.write_text(src.replace(t1, r1, 1).replace(t2, r2, 1))

        tasks = [(str(pkg), aw, log2U, seed, exc) for aw in aws for seed in seeds]
        workers = min(6, os.cpu_count() or 4)
        with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as pool:
            raw = list(pool.map(_run_one_stochastic_filtsim, tasks))
    finally:
        shutil.rmtree(tmp)

    summary = []
    for aw in aws:
        grp = [x for x in raw if x["AW"] == aw]
        ok_cnt = sum(1 for x in grp if x["ok"])
        summary.append(
            {
                "AW": aw,
                "frozen_band_top_bits": round(aw * 63.5, 2),
                "lsmall_bits": grp[0]["lsmall"],
                "w_mid": grp[0]["w_mid"],
                "texc": grp[0]["texc"],
                "n_seeds": len(grp),
                "ok_count": ok_cnt,
                "ok_fraction": round(ok_cnt / len(grp), 4),
                "surplus_mean": round(sum(x["surplus"] for x in grp) / len(grp), 4),
                "surplus_by_seed": {str(x["seed"]): x["surplus"] for x in grp},
                "ok_by_seed": {str(x["seed"]): x["ok"] for x in grp},
                "s0_mean": round(sum(x["s0"] for x in grp) / len(grp), 2),
                "ncols_mean": round(sum(x["ncols"] for x in grp) / len(grp), 2),
            }
        )
    return {
        "scope": "full_stochastic_peel_and_merge_verify_live_filtsim_z6_patched_to_v109_params_finite_scale_sensitivity_probe",
        "log2U": log2U,
        "exc": exc,
        "nf": round(nf, 4),
        "ng": round(ng, 4),
        "seeds": list(seeds),
        "summary_by_AW": summary,
    }


def main():
    print("=" * 78)
    print("FORENSIC BUG REPRODUCTION: soispoke bn254-c6-v109-gt (commit 32bc328cc3)")
    print("=" * 78)

    # 1. Verify SHA-256 manifest
    manifest_info = verify_manifest()
    print(f"[1/6] Upstream SHA-256 manifest verified: {manifest_info['files_verified']} files @ {manifest_info['commit']}")

    # 2. Run unmodified official audit_bn_cm.py
    rc_base, t_base, out_base = run_audit(UPSTREAM)
    print(
        f"[2/6] Unmodified v109 audit_bn_cm.py: rc={rc_base}, elapsed={t_base}s, "
        f"all_ok={out_base['all_ok']} ({sum(out_base['checks'].values())}/{len(out_base['checks'])} checks), "
        f"peel_ok={out_base['checks']['peel_ok']}, claim={out_base['ledger']['claim']} <= {out_base['ledger']['claim_decl']}"
    )
    print(f"      Reported la.peel = {out_base['la']['peel']}")

    # 3. Apply ONLY the 2-character bug fix (if C<1e2: -> if C*F<1e2:) and re-run official audit_bn_cm.py
    tmp = pathlib.Path(tempfile.mkdtemp(prefix="v109_bug1_repro_"))
    try:
        pkg = tmp / "pkg"
        shutil.copytree(UPSTREAM, pkg)
        mp = pkg / "model_bn254_v6.py"
        src = mp.read_text()
        target = "if C<1e2:B+=H*exp(-C*F)"
        replacement = "if C*F<1e2:B+=H*exp(-C*F)"
        assert src.count(target) == 1, "Expected unique bug occurrence in model_bn254_v6.py"
        mp.write_text(src.replace(target, replacement, 1))
        rc_fix1, t_fix1, out_fix1 = run_audit(pkg)
    finally:
        shutil.rmtree(tmp)

    failed_fix1 = [k for k, v in out_fix1["checks"].items() if not v]
    print(
        f"[3/6] 1-line fix (C<1e2 -> C*F<1e2) on official audit_bn_cm.py: rc={rc_fix1}, elapsed={t_fix1}s, "
        f"all_ok={out_fix1['all_ok']}, failed_checks={failed_fix1}"
    )
    print(f"      Corrected la.peel = {out_fix1['la']['peel']}")

    # 4. Bin-by-bin EI audit on all 670 bins
    nf = out_base["geometry"]["nf_rel"]
    ng = out_base["geometry"]["ng_rel"]
    ei_audit = bin_by_bin_ei_audit(63.5, 63.5, 0.0387, nf, ng)
    print(
        f"[4/6] 670-bin EI dissection: {ei_audit['dropped_bins_total']}/670 bins dropped "
        f"({ei_audit['dropped_bins_f']} on f <= {ei_audit['dropped_f_hi_max_bits']}b, "
        f"{ei_audit['dropped_bins_g']} on g <= {ei_audit['dropped_g_hi_max_bits']}b)"
    )
    print(
        f"      1-h* collapses {ei_audit['one_minus_h_inflation_ratio']:.2f}x "
        f"({ei_audit['buggy_EI']['one_minus_h']:.3e} -> {ei_audit['corrected_EI']['one_minus_h']:.3e}); "
        f"surplus_u collapses {ei_audit['surplus_u_inflation_ratio']:.2f}x "
        f"({ei_audit['buggy_EI']['surplus_u']:.3e} -> {ei_audit['corrected_EI']['surplus_u']:.3e}); "
        f"exc_crit jumps {ei_audit['exc_crit_ratio']:.2f}x "
        f"({ei_audit['buggy_EI']['exc_crit']:.6f} -> {ei_audit['corrected_EI']['exc_crit']:.6f})"
    )

    dc = ei_audit["decimal_60digit_zero_truncation_crosscheck"]
    lgc = ei_audit["lean_v109_grid_compatibility_check"]
    print(
        f"      60-digit Decimal zero-truncation check ({dc['iterations']} iters, res={dc['fixed_point_residual']}): "
        f"1-h*={dc['one_minus_h']}, surplus_u={dc['surplus_u']}, stalls={dc['stalls']}"
    )
    print(
        f"      Lean 41-point Dickman grid check for v109 norms: all_160_ok={lgc['all_160_grid_bounds_hold']}, "
        f"O_ok={lgc['O_in_bracket']}"
    )

    # 5. Bug #2a: density-evolution sensitivity on large-prime column slice A7[:q] (5 seeds)
    aw_audit = filtsim_aw_audit(63.5, 63.5, nf, ng, 0.0387, log2U=20, seeds=(201, 202, 203, 204, 205))
    print("[5/6] Large-prime A7[:q] density-evolution sensitivity across AW (log2U=20, exc=0.0387, 5 seeds 201..205):")
    for row in aw_audit["multi_seed_summary"]:
        print(
            f"      AW={row['AW']:.2f} ({row['cutoff_bits']:5.2f}b) w_mid={row['w_mid_frozen']:6.4f} | "
            f"1-h mean={row['one_minus_h_mean']:.3e} [{row['one_minus_h_min']:.3e}, {row['one_minus_h_max']:.3e}] | "
            f"E[surv_rows]={row['E_surv_rows_mean']:5.1f} surp_u={row['surplus_u_DE_mean']:.3e}"
        )

    # 6. Bug #2b: FULL stochastic peel+merge verify_live_filtsim_z6 at v109 params (log2U=22, 6 seeds 945..950)
    stoch_audit = full_stochastic_filtsim_aw_audit(nf, ng, exc=0.0387, log2U=22, seeds=(945, 946, 947, 948, 949, 950))
    print("[6/6] FULL stochastic peel+merge verify_live_filtsim_z6 at v109 params (log2U=22, exc=0.0387, 6 seeds 945..950):")
    for row in stoch_audit["summary_by_AW"]:
        print(
            f"      AW={row['AW']:.2f} ({row['frozen_band_top_bits']:5.2f}b) w_mid={row['w_mid']:6.4f} | "
            f"surplus_mean={row['surplus_mean']:5.2f} ok_fraction={row['ok_fraction']:.2f} ({row['ok_count']}/{row['n_seeds']}) "
            f"s0_mean={row['s0_mean']:5.2f}"
        )

    report = {
        "upstream": manifest_info,
        "code_excerpts": extract_code_excerpts(),
        "baseline_unmodified_audit": {
            "returncode": rc_base,
            "elapsed_s": t_base,
            "all_ok": out_base["all_ok"],
            "total_checks": len(out_base["checks"]),
            "failed_checks": [k for k, v in out_base["checks"].items() if not v],
            "claim": out_base["ledger"]["claim"],
            "claim_decl": out_base["ledger"]["claim_decl"],
            "exp_run": out_base["ledger"]["exp_run"],
            "la_peel": out_base["la"]["peel"],
            "geometry_summary": {
                k: out_base["geometry"][k]
                for k in ("log2_U", "log2_V", "nf_rel", "ng_rel", "Ra", "Rb_GA", "ram_log2")
            },
        },
        "one_line_fix_audit": {
            "patch": "model_bn254_v6.py:966  if C<1e2:B+=H*exp(-C*F)  -->  if C*F<1e2:B+=H*exp(-C*F)",
            "returncode": rc_fix1,
            "elapsed_s": t_fix1,
            "all_ok": out_fix1["all_ok"],
            "total_checks": len(out_fix1["checks"]),
            "failed_checks": failed_fix1,
            "la_peel": out_fix1["la"]["peel"],
        },
        "ei_670bin_audit": ei_audit,
        "filtsim_aw_large_prime_de_sensitivity": aw_audit,
        "filtsim_full_stochastic_aw_audit": stoch_audit,
    }
    out_path = RESULTS_DIR / "repro_output.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n")
    print(f"\nSaved full JSON evidence to: {out_path}")


if __name__ == "__main__":
    main()
