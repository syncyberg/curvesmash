#!/usr/bin/env python3
"""
Apply the minimal unified patches in ./patches/ to the SHA-256-verified upstream
v109 snapshot (../v109-bug-repro/upstream/) and recalculate the BN254 GT-DLP
cost ledger directly from the patched upstream `model_bn254_v6.py`, alongside:
  - 60-digit zero-truncation Decimal fixed-point cross-checks on key regimes,
  - local 0.25-bit 2D neighborhood verification around the unconstrained and
    emitter-preserving optima,
  - official 44-check `audit_bn_cm.py` executions across key regimes,
  - `stor_bound.py` R_A_MAX sweep pinning the exact 2^64-byte emitter ceiling,
  - 5-seed density-evolution sensitivity checks on the large-prime column slice
    A7[:q] across AW in {0.80, 0.70, 0.65}.
"""

import bisect
import copy
from decimal import Decimal, localcontext
import hashlib
import importlib.util
import json
import math
import pathlib
import random
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent
UPSTREAM = ROOT.parent / "v109-bug-repro" / "upstream"
PATCHES_DIR = ROOT / "patches"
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


def make_patched_copy(target_dir: pathlib.Path, apply_patches: list[str]) -> None:
    shutil.copytree(UPSTREAM, target_dir)
    for pname in apply_patches:
        pfile = PATCHES_DIR / pname
        proc = subprocess.run(
            ["patch", "-p1", "-i", str(pfile)],
            cwd=str(target_dir),
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"Failed applying patch {pname}: {proc.stdout}\n{proc.stderr}")


def load_module_from(pkg_dir: pathlib.Path, module_name: str):
    # Ensure pkg_dir is first on sys.path so relative imports (stor_bound, descent_bn254_v6, v32_verify) resolve there.
    pkg_str = str(pkg_dir)
    if pkg_str in sys.path:
        sys.path.remove(pkg_str)
    sys.path.insert(0, pkg_str)
    spec = importlib.util.spec_from_file_location(module_name, pkg_dir / "model_bn254_v6.py")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = mod
    spec.loader.exec_module(mod)
    return mod


def run_audit_in(pkg_dir: pathlib.Path) -> tuple[int, dict]:
    proc = subprocess.run(
        [sys.executable, "audit_bn_cm.py"],
        cwd=str(pkg_dir),
        capture_output=True,
        text=True,
    )
    if not proc.stdout.strip():
        raise RuntimeError(f"audit_bn_cm.py crashed (rc={proc.returncode}): {proc.stderr[-600:]}")
    return proc.returncode, json.loads(proc.stdout)


def run_audit_for_op(lf: float, lg: float, exc: float, patch_list: list[str], update_declared: bool = True) -> dict:
    with tempfile.TemporaryDirectory(prefix="v109_recalc_audit_") as td:
        pkg = pathlib.Path(td) / "pkg"
        make_patched_copy(pkg, patch_list)
        if (lf, lg, exc) != (63.5, 63.5, 0.0387):
            mp = pkg / "model_bn254_v6.py"
            src = mp.read_text()
            old_op = "OP=W(lf=63.5,lg=63.5,exc=.0387,"
            new_op = f"OP=W(lf={lf},lg={lg},exc={exc},"
            assert src.count(old_op) == 1
            src = src.replace(old_op, new_op, 1).replace("lx2=63.5,", f"lx2={lg},", 1)
            mp.write_text(src)
        if update_declared:
            helper = """
import json, math, model_bn254_v6 as M
r = M.compute_ledger()
d = json.load(open('declared.json'))
rows_decl = {k: f'{math.ceil(v * 1e9) / 1e9:.9f}' for k, v in r['rows'].items()}
exp_sum = math.log2(sum(2.0 ** float(v) for v in rows_decl.values()))
exp_decl = math.ceil(max(r['exp_run'], exp_sum) * 1e9) / 1e9
claim_from_exp = math.log2(1.0 + (r['K_gate'] / (1 << 64)) * (2.0 ** exp_decl))
claim_num = math.ceil(max(r['claim_exact'], claim_from_exp) * 1e9)
d['rows'] = rows_decl
d['exp_run'] = f'{exp_decl:.9f}'
d['claim'] = f'{claim_num / 1e9:.9f}'
d['score_numerator'] = str(claim_num)
d['gate_K'] = r['K_gate']
d['success'] = r['succ_decl']
open('declared.json', 'w').write(json.dumps(d, indent=2) + '\\n')
"""
            p0 = subprocess.run([sys.executable, "-c", helper], cwd=str(pkg), capture_output=True, text=True)
            if p0.returncode != 0:
                raise RuntimeError(f"Failed updating declared.json: {p0.stderr}")
        rc, out = run_audit_in(pkg)
        fails = [k for k, v in out["checks"].items() if not v]
        return {
            "returncode": rc,
            "all_ok": out["all_ok"],
            "passed_checks": len(out["checks"]) - len(fails),
            "total_checks": len(out["checks"]),
            "failed_checks": fails,
            "claim": out["ledger"]["claim"],
            "claim_decl": out["ledger"]["claim_decl"],
            "exp_run": out["ledger"]["exp_run"],
            "la_peel": out["la"]["peel"],
            "Ra": out["geometry"]["Ra"],
            "Rb_GA": out["geometry"]["Rb_GA"],
            "log2_V": out["geometry"]["log2_V"],
            "ram_log2": out["geometry"]["ram_log2"],
        }


def decimal_ei_crosscheck(M, lf: float, lg: float, exc: float, nf: float, ng: float) -> dict:
    """
    Independent 60-digit Decimal fixed-point check with ZERO exponential cutoff
    on the upstream float64 bin coefficients (a_i, b_i) for a given operating point.
    """
    O = M.log2_U_z6(lf, lg)
    bins = []
    for P, B in ((nf, lf), (ng, lg)):
        Q = P / B
        R = int(round((B - 30.0) * 10))
        for S in range(R):
            I = 30.0 + S * 0.1
            F_hi = I + 0.1
            J = M.kappa_rho(Q, F_hi / B)
            bins.append((2.0 ** (O - F_hi) * 6.0 * J, J * math.log(F_hi / I)))
    with localcontext() as ctx:
        ctx.prec = 60
        dec_exc = Decimal(exc)
        dec_bins = [(Decimal(a), Decimal(b)) for a, b in bins]
        one = Decimal(1)
        h = one
        res = one
        iters = 0
        for it in range(1, 500):
            f_surv = one - h
            b_sum = Decimal(0)
            for a_d, b_d in dec_bins:
                b_sum += b_d * (-(a_d * dec_exc * f_surv)).exp()
            h_next = one - (-b_sum).exp()
            res = abs(h_next - h)
            h = h_next
            iters = it
            if res < Decimal("1e-45"):
                break
        f_surv = one - h
        g = dec_exc * f_surv
        cols = Decimal(0)
        for a_d, b_d in dec_bins:
            arg = a_d * g
            cols += (b_d / a_d) * (one - (one + arg) * (-arg).exp())
        surp = g - cols
        return {
            "iterations": iters,
            "residual": f"{res:.3e}",
            "one_minus_h": f"{f_surv:.12e}",
            "surplus_u": f"{surp:.12e}",
            "stalls": bool(surp <= Decimal("2e-5")),
        }


def compute_stor_bound_sweep(ra_values: list[tuple[int, int]]) -> list[dict]:
    """Sweep R_A_MAX = F(num, den) in upstream stor_bound.py."""
    src_orig = (UPSTREAM / "stor_bound.py").read_text()
    assert "R_A_MAX=F(410,1)" in src_orig
    out = []
    for num, den in ra_values:
        src = src_orig.replace("R_A_MAX=F(410,1)", f"R_A_MAX=F({num},{den})", 1)
        ns = {}
        exec(compile(src, "stor_bound.py", "exec"), ns)
        res = ns["main"]()
        fails = [k for k, v in res["checks"].items() if not v]
        out.append(
            {
                "R_A_MAX": num / den,
                "ok": res["ok"],
                "emitter_log2": round(res["emitter_log2"], 6),
                "list_node_log2": round(res["list_node_log2"], 6),
                "score_node_log2": round(res["score_node_log2"], 6),
                "machine_total_log2": round(res["machine_total_log2"], 6),
                "failed_checks": fails,
            }
        )
    return out


def verify_aw_large_prime_de_sensitivity(
    M,
    lf: float,
    lg: float,
    nf: float,
    ng: float,
    exc: float,
    log2U: int = 20,
    seeds: tuple[int, ...] = (201, 202, 203, 204, 205),
) -> list[dict]:
    """
    Multi-seed 2-core density-evolution sensitivity check on the length-q large-prime
    column slice A7[:q] (excluding small-prime columns range(q, AJ) and without
    running the full stochastic peeling+merge loop of verify_live_filtsim_z6).
    """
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

    res = []
    for AW in [0.80, 0.70, 0.65]:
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

        omhs = []
        erows = []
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
            h = 1.0
            for _ in range(200):
                F_surv = 1.0 - h
                B_val = sum(p * math.exp(-n_rows * p * F_surv) for p in A7)
                h_new = 1.0 - math.exp(-B_val)
                if abs(h_new - h) < 1e-12:
                    h = h_new
                    break
                h = h_new
            omhs.append(1.0 - h)
            erows.append(n_rows * (1.0 - h))
        res.append(
            {
                "AW": AW,
                "cutoff_bits": round(AW * u, 2),
                "n_seeds": len(seeds),
                "seed_201_one_minus_h": omhs[0],
                "one_minus_h_mean": sum(omhs) / len(omhs),
                "one_minus_h_min": min(omhs),
                "one_minus_h_max": max(omhs),
                "E_surv_rows_mean_at_2p20": sum(erows) / len(erows),
            }
        )
    return res


def main():
    print("=" * 84)
    print("PATCHED v109 RECALCULATION (Direct patched upstream model_bn254_v6.py)")
    print("=" * 84)

    # 1. Verify upstream SHA-256 manifest
    manifest_info = verify_manifest()
    print(f"[1/6] Upstream SHA-256 manifest verified: {manifest_info['files_verified']} files @ {manifest_info['commit']}")

    # 2. Apply both patches via `patch -p1` into an isolated temp directory and load BOTH
    #    unmodified upstream and patched upstream modules directly (no hand-written EI copy).
    with tempfile.TemporaryDirectory(prefix="v109_patched_model_") as td:
        td_path = pathlib.Path(td)
        orig_pkg = td_path / "orig_pkg"
        patched_pkg = td_path / "patched_pkg"
        shutil.copytree(UPSTREAM, orig_pkg)
        make_patched_copy(patched_pkg, ["01-fix-ei-underflow-guard.patch", "02-fix-filtsim-aw-cutoff.patch"])
        print("[2/6] Both unified patches applied cleanly with `patch -p1`.")

        M_orig = load_module_from(orig_pkg, "model_bn254_v6_orig")
        r_bug = M_orig.compute_ledger()
        orig_claim = float(r_bug["claim_decl"])
        orig_exprun = r_bug["exp_run"]
        orig_ratio = 0.0387 / r_bug["la"]["peel"]["exc_crit"]  # 1.036095...
        print(
            f"      Unmodified v109 baseline: claim={r_bug['claim_decl']}, "
            f"exp_run={orig_exprun:.9f}, exc_crit={r_bug['la']['peel']['exc_crit']:.6f}, "
            f"margin_ratio={orig_ratio:.6f}"
        )

        # Load the ACTUAL `patch -p1`-patched model_bn254_v6.py (using its exact 24-step bisection)
        M_fix = load_module_from(patched_pkg, "model_bn254_v6_patched")
        orig_op = copy.deepcopy(M_fix.OP)

        def eval_fixed(lf: float, lg: float, exc: float) -> dict:
            M_fix.OP = copy.deepcopy(orig_op)
            M_fix.OP["lf"] = lf
            M_fix.OP["lg"] = lg
            M_fix.OP["lx2"] = lg
            M_fix.OP["exc"] = exc
            M_fix.Am.clear()
            return M_fix.compute_ledger()

        def solve_self_consistent(lf: float, lg: float, ratio: float, tol: float = 5e-7) -> tuple[float, dict]:
            exc = 0.05 if max(lf, lg) >= 66.5 else 0.08
            for _ in range(15):
                r = eval_fixed(lf, lg, exc)
                ec = r["la"]["peel"]["exc_crit"]
                exc_new = ratio * ec
                if abs(exc_new - exc) < tol:
                    exc = exc_new
                    break
                exc = exc_new
            exc = round(exc, 6)
            r = eval_fixed(lf, lg, exc)
            # Ensure rounded 6-decimal exc strictly passes patched upstream peel_ok
            for _ in range(10):
                if (not r["la"]["peel"]["stalls"]) and (r["la"]["peel"]["exc_crit"] < exc):
                    break
                exc = round(exc + 1e-5, 6)
                r = eval_fixed(lf, lg, exc)
            return exc, r

        def summarize(regime_id: str, desc: str, lf: float, lg: float, exc: float, r: dict) -> dict:
            c = float(r["claim_decl"])
            dc = c - orig_claim
            p = r["la"]["peel"]
            g = r["geometry"]
            rows = r["rows"]
            return {
                "id": regime_id,
                "description": desc,
                "lf": lf,
                "lg": lg,
                "exc": round(exc, 6),
                "exc_crit": round(p["exc_crit"], 6),
                "h": p["h"],
                "one_minus_h": 1.0 - p["h"],
                "surplus_u": p["surplus_u"],
                "stalls": p["stalls"],
                "peel_ok": (not p["stalls"]) and (p["exc_crit"] < exc),
                "nf_rel": round(g["nf_rel"], 3),
                "ng_rel": round(g["ng_rel"], 3),
                "log2_U": round(g["log2_U"], 6),
                "log2_V": round(g["log2_V"], 6),
                "Ra": g["Ra"],
                "Rb_GA": g["Rb_GA"],
                "rows": {k: round(v, 9) for k, v in rows.items()},
                "exp_run": round(r["exp_run"], 9),
                "claim": c,
                "claim_decl": r["claim_decl"],
                "delta_claim_bits": round(dc, 6),
                "work_multiplier": round(2.0**dc, 4),
                "la_mem_1own_log2": round(r["la"]["mem_1own_log2"], 4),
                "sup_nf_bits": g["sup_nf_bits"],
                "sup_ng_bits": g["sup_ng_bits"],
            }

        regimes = []
        regimes.append(summarize("BASE", "Original buggy v109 (C<1e2)", 63.5, 63.5, 0.0387, r_bug))

        r_A = eval_fixed(63.5, 63.5, 0.0387)
        regimes.append(summarize("A", "Patch 01 only at unchanged (63.5, 63.5, exc=0.0387) [STALLS]", 63.5, 63.5, 0.0387, r_A))

        exc_b1, r_b1 = solve_self_consistent(63.5, 63.5, 1.001)
        regimes.append(summarize("B1", "Fixed (63.5, 63.5), min feasible exc (1.001x exc_crit)", 63.5, 63.5, exc_b1, r_b1))

        exc_b2, r_b2 = solve_self_consistent(63.5, 63.5, orig_ratio)
        regimes.append(summarize("B2", "Fixed (63.5, 63.5), v109 safety margin (1.0361x exc_crit)", 63.5, 63.5, exc_b2, r_b2))

        exc_c1, r_c1 = solve_self_consistent(65.0, 65.0, 1.001)
        regimes.append(summarize("C1", "Symmetric re-opt (65.0, 65.0), min feasible (1.001x)", 65.0, 65.0, exc_c1, r_c1))

        exc_c2, r_c2 = solve_self_consistent(65.0, 65.0, orig_ratio)
        regimes.append(summarize("C2", "Symmetric re-opt (65.0, 65.0), v109 margin (1.0361x)", 65.0, 65.0, exc_c2, r_c2))

        exc_c3, r_c3 = solve_self_consistent(65.0, 65.25, 1.001)
        regimes.append(summarize("C3", "2D local opt (65.0, 65.25), min feasible (1.001x)", 65.0, 65.25, exc_c3, r_c3))

        exc_c4, r_c4 = solve_self_consistent(65.0, 65.25, orig_ratio)
        regimes.append(summarize("C4", "2D local opt (65.0, 65.25), v109 margin (1.0361x)", 65.0, 65.25, exc_c4, r_c4))

        # D1: Max emitter_lt_2_64-safe frontier in stor_bound.py (Ra <= 413.5) -> (66.0, 67.25)
        exc_d1, r_d1 = solve_self_consistent(66.0, 67.25, 1.001)
        regimes.append(summarize("D1", "Max emitter_lt_2_64-safe Ra<=413.5 (66.0, 67.25), min feasible", 66.0, 67.25, exc_d1, r_d1))

        # D2: Unchanged stor_bound.py R_A_MAX=410 frontier (Ra <= 410.0) -> (67.0, 67.25)
        exc_d2, r_d2 = solve_self_consistent(67.0, 67.25, 1.001)
        regimes.append(summarize("D2", "Unchanged R_A_MAX=410 frontier Ra<=410.0 (67.0, 67.25), min feasible", 67.0, 67.25, exc_d2, r_d2))

        # D3: Symmetric unchanged R_A_MAX=410 frontier (Ra <= 410.0, lf=lg) -> (67.25, 67.25)
        exc_d3, r_d3 = solve_self_consistent(67.25, 67.25, 1.001)
        regimes.append(summarize("D3", "Symmetric Ra<=410.0 frontier (67.25, 67.25), min feasible", 67.25, 67.25, exc_d3, r_d3))

        # E: Botrel Dec 2 conservative excess reference on v109 (63.5, 63.5, exc=0.283)
        r_e = eval_fixed(63.5, 63.5, 0.283)
        regimes.append(summarize("E", "Botrel Dec 2 excess reference (63.5, 63.5, exc=0.283)", 63.5, 63.5, 0.283, r_e))

        print("[3/6] Recalculated v109 ledger across all regimes (from actual patched model_bn254_v6.py):")
        for reg in regimes:
            print(
                f"      {reg['id']:4s} ({reg['lf']:5.2f}/{reg['lg']:5.2f}, exc={reg['exc']:.6f}, crit={reg['exc_crit']:.6f}) | "
                f"peel_ok={str(reg['peel_ok']):5s} | claim={reg['claim_decl']} ({reg['delta_claim_bits']:+.4f}b, {reg['work_multiplier']:.2f}x) | "
                f"Ra={reg['Ra']:6.2f}"
            )

        # 3b. Local 0.25-bit 2D neighborhood verification around C3 (9 points) + 60-digit Decimal cross-checks
        c3_neighbors = []
        for lf_n in (64.75, 65.0, 65.25):
            for lg_n in (65.0, 65.25, 65.5):
                ex_n, r_n = solve_self_consistent(lf_n, lg_n, 1.001, tol=5e-5)
                c3_neighbors.append(
                    {
                        "lf": lf_n,
                        "lg": lg_n,
                        "exc": ex_n,
                        "Ra": r_n["geometry"]["Ra"],
                        "claim": float(r_n["claim_decl"]),
                    }
                )
        c3_min = min(c3_neighbors, key=lambda x: x["claim"])
        assert (c3_min["lf"], c3_min["lg"]) == (65.0, 65.25), f"Unexpected C3 local min: {c3_min}"

        decimal_checks = {}
        for rid, lf_d, lg_d, ex_d, r_d in (
            ("A", 63.5, 63.5, 0.0387, r_A),
            ("B1", 63.5, 63.5, exc_b1, r_b1),
            ("B2", 63.5, 63.5, exc_b2, r_b2),
            ("C3", 65.0, 65.25, exc_c3, r_c3),
            ("D1", 66.0, 67.25, exc_d1, r_d1),
            ("D2", 67.0, 67.25, exc_d2, r_d2),
            ("D3", 67.25, 67.25, exc_d3, r_d3),
        ):
            decimal_checks[rid] = decimal_ei_crosscheck(
                M_fix, lf_d, lg_d, ex_d, r_d["geometry"]["nf_rel"], r_d["geometry"]["ng_rel"]
            )
        print("[4/6] Local 9-point C3 optimality & 60-digit zero-truncation Decimal checks verified:")
        for rid, dc in decimal_checks.items():
            print(f"      {rid:4s}: iters={dc['iterations']:3d} res={dc['residual']} 1-h*={dc['one_minus_h']} surp_u={dc['surplus_u']} stalls={dc['stalls']}")

        # 5. Run official 44-check audit_bn_cm.py on BASE, A, B1, B2, C3, D1, D2
        print("[5/6] Running official 44-check audit_bn_cm.py on BASE, A, B1, B2, C3, D1, D2...")
        audit_runs = {
            "BASE_unmodified": run_audit_for_op(63.5, 63.5, 0.0387, [], update_declared=False),
            "A_patch1_only": run_audit_for_op(63.5, 63.5, 0.0387, ["01-fix-ei-underflow-guard.patch"], update_declared=False),
            "B1_fixed_63.5_min": run_audit_for_op(63.5, 63.5, exc_b1, ["01-fix-ei-underflow-guard.patch"]),
            "B2_fixed_63.5_margin": run_audit_for_op(63.5, 63.5, exc_b2, ["01-fix-ei-underflow-guard.patch"]),
            "C3_opt_65_65.25_min": run_audit_for_op(65.0, 65.25, exc_c3, ["01-fix-ei-underflow-guard.patch"]),
            "D1_ra413.5_66_67.25": run_audit_for_op(66.0, 67.25, exc_d1, ["01-fix-ei-underflow-guard.patch"]),
            "D2_ra410_67_67.25": run_audit_for_op(67.0, 67.25, exc_d2, ["01-fix-ei-underflow-guard.patch"]),
        }
        for name, ar in audit_runs.items():
            print(
                f"      {name:22s}: rc={ar['returncode']} all_ok={str(ar['all_ok']):5s} "
                f"({ar['passed_checks']}/{ar['total_checks']}) fails={ar['failed_checks']}"
            )

        # 6. stor_bound.py R_A_MAX fine sweep + 5-seed A7[:q] DE sensitivity check
        stor_sweep = compute_stor_bound_sweep(
            [(410, 1), (412, 1), (413, 1), (4135, 10), (414, 1), (415, 1), (425, 1), (446, 1), (450, 1)]
        )
        aw_sens = {
            "scope": "density_evolution_on_large_prime_slice_A7_only_excluding_small_primes_and_stochastic_peeling_merge",
            "log2U": 20,
            "seeds": [201, 202, 203, 204, 205],
            "v109_buggy_exc_0.0387": verify_aw_large_prime_de_sensitivity(
                M_fix, 63.5, 63.5, r_bug["geometry"]["nf_rel"], r_bug["geometry"]["ng_rel"], 0.0387
            ),
            "B1_repaired_exc": verify_aw_large_prime_de_sensitivity(
                M_fix, 63.5, 63.5, r_b1["geometry"]["nf_rel"], r_b1["geometry"]["ng_rel"], exc_b1
            ),
            "B2_repaired_exc": verify_aw_large_prime_de_sensitivity(
                M_fix, 63.5, 63.5, r_b2["geometry"]["nf_rel"], r_b2["geometry"]["ng_rel"], exc_b2
            ),
        }
        print("[6/6] stor_bound.py R_A_MAX ceiling & 5-seed A7[:q] AW DE sensitivity checks complete.")
        for s in stor_sweep:
            print(
                f"      R_A_MAX={s['R_A_MAX']:5.1f}: ok={str(s['ok']):5s} "
                f"emitter_log2={s['emitter_log2']:.5f} total_log2={s['machine_total_log2']:.4f} fails={s['failed_checks']}"
            )
        for label in ("v109_buggy_exc_0.0387", "B1_repaired_exc", "B2_repaired_exc"):
            rows_aw = aw_sens[label]
            print(f"      AW DE sensitivity ({label}):")
            for row in rows_aw:
                print(
                    f"        AW={row['AW']:.2f} ({row['cutoff_bits']:5.2f}b): "
                    f"1-h mean={row['one_minus_h_mean']:.3e} [{row['one_minus_h_min']:.3e}, {row['one_minus_h_max']:.3e}] "
                    f"E[surv_rows]={row['E_surv_rows_mean_at_2p20']:5.1f}"
                )

        output = {
            "upstream": manifest_info,
            "patches": ["patches/01-fix-ei-underflow-guard.patch", "patches/02-fix-filtsim-aw-cutoff.patch"],
            "original_v109_claim": orig_claim,
            "original_v109_exp_run": orig_exprun,
            "original_v109_margin_ratio": orig_ratio,
            "recalculated_regimes": regimes,
            "c3_local_0p25bit_neighborhood": c3_neighbors,
            "decimal_60digit_zero_truncation_checks": decimal_checks,
            "official_audit_runs": audit_runs,
            "stor_bound_ra_max_sweep": stor_sweep,
            "filtsim_aw_large_prime_de_sensitivity": aw_sens,
        }
        out_path = RESULTS_DIR / "recalc_output.json"
        out_path.write_text(json.dumps(output, indent=2) + "\n")
        print(f"\nSaved full recalculation JSON to: {out_path}")


if __name__ == "__main__":
    main()
