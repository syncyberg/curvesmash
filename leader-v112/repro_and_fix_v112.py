#!/usr/bin/env python3
"""Forensic reproduction and bug-fixed recalculation for the current #1 BN254 GT-DLP leader:
`bn254-c6-v112-gt` (Layr-Labs/curvesma.sh @ d5bbe7407bd5d6c971e41e6c8e230fb1af3224f4,
soispoke, claimed score 75.461288948, lf=lg=66.0, exc=0.023, TEXC_REL=1.5e-6).

Executes 6 verifiable steps using stdlib Python 3 only:
  1. Cryptographic verification (size + SHA-256 + Git blob SHA-1) of all 30 pinned upstream
     files (auto-fetching via ../scripts/fetch_upstream.py if absent).
  2. Official audit_bn_cm.py on unmodified v112 (PASS: rc=0, 25/25) vs. 1-line patch
     `01-fix-ei-underflow-guard.patch` (FAIL: rc=1, 24/25, failed_checks=['peel_ok']).
  3. 720-bin EI dissection & 60-digit zero-truncation Decimal fixed-point cross-check.
  4. Full stochastic peel+merge verify_live_filtsim_z6 AW sweep at v112 params
     (log2U=22, exc=0.023, 6 seeds 945..950, AW in {0.80, 0.75, 0.70, 0.65, 0.60}).
  5. Direct patched-model recalculation across regimes (BASE, A, B1/B2 fixed 66/66,
     D1/D2 emitter-preserving 66.25/66.25 Ra<=410, plus 9-point 0.25-bit local optimality
     check, 60-digit Decimal checks, and official audit_bn_cm.py runs).
  6. stor_bound.py R_A_MAX sweep pinning v112's exact 2^64-byte single-emitter RAM ceiling.

Pass `--materialize-fixed [DIR]` to build a standalone patched v112 directory via `patch -p1`.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import copy
from decimal import Decimal, localcontext
import hashlib
import importlib.util
import json
import math
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent
REPO_ROOT = ROOT.parent
UPSTREAM = ROOT / "upstream"
PATCHES_DIR = ROOT / "patches"
RESULTS_DIR = ROOT / "results"
RESULTS_DIR.mkdir(parents=True, exist_ok=True)


def verify_manifest() -> dict:
    manifest = json.loads((UPSTREAM / "MANIFEST.sha256.json").read_text())
    missing = [name for name in manifest["files"] if not (UPSTREAM / name).exists()]
    if missing:
        subprocess.run([sys.executable, str(REPO_ROOT / "scripts" / "fetch_upstream.py")], check=True)
    for name, info in manifest["files"].items():
        data = (UPSTREAM / name).read_bytes()
        assert len(data) == info["size"], f"Size mismatch: {name}"
        assert hashlib.sha256(data).hexdigest() == info["sha256"], f"SHA-256 mismatch: {name}"
        if "git_sha" in info:
            gsha = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            assert gsha == info["git_sha"], f"Git blob SHA-1 mismatch: {name}"
    return {"repo": manifest.get("repo", "Layr-Labs/curvesma.sh"), "commit": manifest["commit"],
            "path": manifest["path"], "files_verified": len(manifest["files"])}


def make_patched_copy(target: pathlib.Path, patch_names: list[str]) -> None:
    if target.exists():
        shutil.rmtree(target)
    shutil.copytree(UPSTREAM, target, ignore=shutil.ignore_patterns("MANIFEST.sha256.json", "__pycache__"))
    for pname in patch_names:
        proc = subprocess.run(
            ["patch", "-p1", "-i", str(PATCHES_DIR / pname)],
            cwd=str(target), capture_output=True, text=True,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"patch -p1 failed for {pname}: {proc.stdout}\n{proc.stderr}")


def run_audit(pkg_dir: pathlib.Path) -> tuple[int, float, dict]:
    t0 = time.time()
    proc = subprocess.run([sys.executable, "audit_bn_cm.py"], cwd=str(pkg_dir), capture_output=True, text=True)
    elapsed = round(time.time() - t0, 3)
    if not proc.stdout.strip():
        raise RuntimeError(f"audit_bn_cm.py produced no stdout (rc={proc.returncode}): {proc.stderr[-800:]}")
    return proc.returncode, elapsed, json.loads(proc.stdout)


def load_model(pkg_dir: pathlib.Path, mod_name: str):
    p = str(pkg_dir)
    if p in sys.path:
        sys.path.remove(p)
    sys.path.insert(0, p)
    spec = importlib.util.spec_from_file_location(mod_name, pkg_dir / "model_bn254_v6.py")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


def decimal_ei_crosscheck(M, lf: float, lg: float, exc: float, nf: float, ng: float, texc_rel: float) -> dict:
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
        d_exc = Decimal(exc)
        d_bins = [(Decimal(a), Decimal(b)) for a, b in bins]
        one = Decimal(1)
        h, res, iters = one, one, 0
        for it in range(1, 500):
            f_surv = one - h
            b_sum = Decimal(0)
            for a_d, b_d in d_bins:
                b_sum += b_d * (-(a_d * d_exc * f_surv)).exp()
            h_next = one - (-b_sum).exp()
            res = abs(h_next - h)
            h, iters = h_next, it
            if res < Decimal("1e-45"):
                break
        f_surv = one - h
        g = d_exc * f_surv
        cols = Decimal(0)
        for a_d, b_d in d_bins:
            arg = a_d * g
            cols += (b_d / a_d) * (one - (one + arg) * (-arg).exp())
        surp = g - cols
        gate = Decimal(10) * Decimal(str(texc_rel))
        return {
            "total_bins": len(bins),
            "iterations": iters,
            "residual": f"{res:.3e}",
            "h": str(h),
            "one_minus_h": f"{f_surv:.12e}",
            "surplus_u": f"{surp:.12e}",
            "stall_gate": f"{gate:.6e}",
            "stalls": bool(surp <= gate),
        }


def dissect_bins(M, lf: float, lg: float, exc: float, nf: float, ng: float) -> dict:
    O = M.log2_U_z6(lf, lg)
    dropped_f = dropped_g = 0
    kept_sum_b = all_sum_b = 0.0
    max_drop_f = max_drop_g = 0.0
    for side, P, B in (("f", nf, lf), ("g", ng, lg)):
        Q = P / B
        R = int(round((B - 30.0) * 10))
        for S in range(R):
            I = 30.0 + S * 0.1
            F_hi = I + 0.1
            J = M.kappa_rho(Q, F_hi / B)
            a_i = 2.0 ** (O - F_hi) * 6.0 * J
            b_i = J * math.log(F_hi / I)
            all_sum_b += b_i
            if a_i * exc >= 100.0:
                if side == "f":
                    dropped_f += 1
                    max_drop_f = max(max_drop_f, round(F_hi, 1))
                else:
                    dropped_g += 1
                    max_drop_g = max(max_drop_g, round(F_hi, 1))
            else:
                kept_sum_b += b_i
    total_bins = int(round((lf - 30.0) * 10)) + int(round((lg - 30.0) * 10))
    return {
        "total_bins": total_bins,
        "dropped_total": dropped_f + dropped_g,
        "dropped_f": dropped_f,
        "dropped_g": dropped_g,
        "dropped_f_max_bits": max_drop_f,
        "dropped_g_max_bits": max_drop_g,
        "sum_b_all": round(all_sum_b, 6),
        "sum_b_kept": round(kept_sum_b, 6),
    }


def _run_one_stoch(task: tuple[str, float, int, int, float]) -> dict:
    pkg_str, aw, log2U, seed, exc = task
    env = os.environ.copy()
    env["SIM_AW"] = f"{aw:.2f}"
    code = (
        "import json, verify_bn254_v6 as V; "
        f"r = V.verify_live_filtsim_z6({log2U}, seed={seed}, exc_override={exc}); "
        "print(json.dumps({k: r[k] for k in ('ok', 'w_mid', 'lsmall', 'surplus', 'texc', 'ncols', 's0', 'N_sw', 'merges')}))"
    )
    proc = subprocess.run([sys.executable, "-c", code], cwd=pkg_str, env=env, capture_output=True, text=True, check=True)
    out = json.loads(proc.stdout.strip())
    out["AW"] = aw
    out["seed"] = seed
    return out


def full_stochastic_aw_sweep(
    lf: float, lg: float, nf: float, ng: float, exc: float,
    log2U: int = 22, seeds: tuple[int, ...] = (945, 946, 947, 948, 949, 950),
    aws: tuple[float, ...] = (0.80, 0.75, 0.70, 0.65, 0.60),
) -> dict:
    with tempfile.TemporaryDirectory(prefix="v112_stoch_aw_") as td:
        pkg = pathlib.Path(td) / "pkg"
        make_patched_copy(pkg, [])
        vp = pkg / "verify_bn254_v6.py"
        src = vp.read_text()
        t1 = "u,v,Cf,Cg,Bd=64.,64.,373.92,462.41,.105 if BY is S else BY"
        r1 = f"u,v,Cf,Cg,Bd={lf},{lg},{nf:.4f},{ng:.4f},.105 if BY is S else BY"
        t2 = "AW=.8;B6="
        r2 = "AW=float(__import__('os').environ.get('SIM_AW','0.8'));B6="
        assert src.count(t1) == 1 and src.count(t2) == 1
        vp.write_text(src.replace(t1, r1, 1).replace(t2, r2, 1))
        tasks = [(str(pkg), aw, log2U, seed, exc) for aw in aws for seed in seeds]
        workers = min(6, os.cpu_count() or 4)
        with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as pool:
            raw = list(pool.map(_run_one_stoch, tasks))

    summary = []
    for aw in aws:
        grp = [x for x in raw if x["AW"] == aw]
        ok_cnt = sum(1 for x in grp if x["ok"])
        summary.append({
            "AW": aw,
            "frozen_band_top_bits": round(aw * lf, 2),
            "lsmall_bits": grp[0]["lsmall"],
            "w_mid": grp[0]["w_mid"],
            "texc": grp[0]["texc"],
            "n_seeds": len(grp),
            "ok_count": ok_cnt,
            "ok_fraction": round(ok_cnt / len(grp), 4),
            "surplus_mean": round(sum(x["surplus"] for x in grp) / len(grp), 4),
            "surplus_by_seed": {str(x["seed"]): x["surplus"] for x in grp},
            "s0_mean": round(sum(x["s0"] for x in grp) / len(grp), 2),
            "ncols_mean": round(sum(x["ncols"] for x in grp) / len(grp), 2),
        })
    return {"log2U": log2U, "exc": exc, "lf": lf, "lg": lg, "nf": round(nf, 4), "ng": round(ng, 4),
            "seeds": list(seeds), "summary_by_AW": summary}


def stor_bound_sweep(ra_vals: list[tuple[int, int]]) -> list[dict]:
    src0 = (UPSTREAM / "stor_bound.py").read_text()
    assert "R_A_MAX=F(410,1)" in src0
    out = []
    for num, den in ra_vals:
        ns = {}
        exec(compile(src0.replace("R_A_MAX=F(410,1)", f"R_A_MAX=F({num},{den})", 1), "stor_bound.py", "exec"), ns)
        r = ns["main"]()
        out.append({
            "R_A_MAX": num / den,
            "ok": r["ok"],
            "emitter_log2": round(r["emitter_log2"], 6),
            "machine_total_log2": round(r["machine_total_log2"], 4),
            "failed_checks": [k for k, v in r["checks"].items() if not v],
        })
    return out


def run_audit_for_op(lf: float, lg: float, exc: float, patch_names: list[str], update_declared: bool) -> dict:
    with tempfile.TemporaryDirectory(prefix="v112_audit_") as td:
        pkg = pathlib.Path(td) / "pkg"
        make_patched_copy(pkg, patch_names)
        if (lf, lg, exc) != (66.0, 66.0, 0.023) and "02-fix-v112-repaired-66.25.patch" not in patch_names:
            mp = pkg / "model_bn254_v6.py"
            src = mp.read_text()
            old_op = "OP=W(lf=66.,lg=66.,exc=.023,"
            assert src.count(old_op) == 1
            src = src.replace(old_op, f"OP=W(lf={lf},lg={lg},exc={exc},", 1).replace("lx2=66.,", f"lx2={lg},", 1)
            mp.write_text(src)
        if update_declared and "02-fix-v112-repaired-66.25.patch" not in patch_names:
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
            subprocess.run([sys.executable, "-c", helper], cwd=str(pkg), check=True)
        rc, elapsed, out = run_audit(pkg)
        fails = [k for k, v in out["checks"].items() if not v]
        return {
            "returncode": rc,
            "elapsed_s": elapsed,
            "all_ok": out["all_ok"],
            "passed_checks": len(out["checks"]) - len(fails),
            "total_checks": len(out["checks"]),
            "failed_checks": fails,
            "claim": out["ledger"]["claim"],
            "claim_decl": out["ledger"]["claim_decl"],
            "la_peel": out["la"]["peel"],
            "Ra": out["geometry"]["Ra"],
            "Rb_GA": out["geometry"]["Rb_GA"],
            "log2_V": out["geometry"]["log2_V"],
        }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--materialize-fixed", nargs="?", const=str(ROOT / "fixed"), default=None,
        help="Write a complete patched v112 submission copy (using 02-fix-v112-repaired-66.25.patch) to DIR.",
    )
    args = parser.parse_args()

    print("=" * 80)
    print("FORENSIC REPRO & BUG-FIXED VERSION: Current #1 Leader bn254-c6-v112-gt")
    print("=" * 80)

    man = verify_manifest()
    print(f"[1/6] Verified {man['files_verified']} pinned upstream files @ {man['commit'][:12]}")

    if args.materialize_fixed:
        dest = pathlib.Path(args.materialize_fixed).resolve()
        make_patched_copy(dest, ["02-fix-v112-repaired-66.25.patch"])
        print(f"      Materialized bug-fixed v112 (66.25/66.25, exc=0.047633) -> {dest}")

    aud_base = run_audit_for_op(66.0, 66.0, 0.023, [], update_declared=False)
    aud_a = run_audit_for_op(66.0, 66.0, 0.023, ["01-fix-ei-underflow-guard.patch"], update_declared=False)
    print(f"[2/6] Official audit_bn_cm.py:")
    print(f"      Unmodified v112 : rc={aud_base['returncode']} ({aud_base['passed_checks']}/{aud_base['total_checks']}) peel={aud_base['la_peel']}")
    print(f"      1-line C*F<1e2  : rc={aud_a['returncode']} ({aud_a['passed_checks']}/{aud_a['total_checks']}) fails={aud_a['failed_checks']} peel={aud_a['la_peel']}")

    with tempfile.TemporaryDirectory(prefix="v112_models_") as td:
        orig_pkg = pathlib.Path(td) / "orig"
        fix_pkg = pathlib.Path(td) / "fix"
        make_patched_copy(orig_pkg, [])
        make_patched_copy(fix_pkg, ["01-fix-ei-underflow-guard.patch"])
        M_orig = load_model(orig_pkg, "v112_model_orig")
        M_fix = load_model(fix_pkg, "v112_model_fix")

        r_bug = M_orig.compute_ledger()
        orig_claim = float(r_bug["claim_decl"])
        nf0, ng0 = r_bug["geometry"]["nf_rel"], r_bug["geometry"]["ng_rel"]
        texc_rel = float(M_orig.TEXC_REL)
        orig_ratio = 0.023 / r_bug["la"]["peel"]["exc_crit"]

        bins_info = dissect_bins(M_orig, 66.0, 66.0, 0.023, nf0, ng0)
        dec_a = decimal_ei_crosscheck(M_fix, 66.0, 66.0, 0.023, nf0, ng0, texc_rel)
        print(f"[3/6] 720-bin dissection: {bins_info['dropped_total']}/{bins_info['total_bins']} bins dropped "
              f"(f<={bins_info['dropped_f_max_bits']}b: {bins_info['dropped_f']}, g<={bins_info['dropped_g_max_bits']}b: {bins_info['dropped_g']})")
        print(f"      60-digit Decimal (zero cutoff): 1-h*={dec_a['one_minus_h']} surp_u={dec_a['surplus_u']} stalls={dec_a['stalls']} (res={dec_a['residual']})")

        stoch = full_stochastic_aw_sweep(66.0, 66.0, nf0, ng0, 0.023, log2U=22)
        print("[4/6] Full stochastic verify_live_filtsim_z6 AW sweep at v112 params (log2U=22, exc=0.023, 6 seeds):")
        for row in stoch["summary_by_AW"]:
            print(f"      AW={row['AW']:.2f} ({row['frozen_band_top_bits']:5.2f}b) w_mid={row['w_mid']:6.4f} | "
                  f"surplus_mean={row['surplus_mean']:5.2f} ok={row['ok_count']}/{row['n_seeds']} ({row['ok_fraction']:.2f}) s0_mean={row['s0_mean']:5.2f}")

        op0 = copy.deepcopy(M_fix.OP)

        def eval_fixed(lf: float, lg: float, exc: float) -> dict:
            M_fix.OP = copy.deepcopy(op0)
            M_fix.OP["lf"], M_fix.OP["lg"], M_fix.OP["lx2"], M_fix.OP["exc"] = lf, lg, lg, exc
            M_fix.Am.clear()
            return M_fix.compute_ledger()

        def solve_sc(lf: float, lg: float, ratio: float) -> tuple[float, dict]:
            exc = 0.05
            for _ in range(16):
                r = eval_fixed(lf, lg, exc)
                en = ratio * r["la"]["peel"]["exc_crit"]
                if abs(en - exc) < 5e-7:
                    exc = en
                    break
                exc = en
            exc = round(exc, 6)
            r = eval_fixed(lf, lg, exc)
            for _ in range(15):
                p = r["la"]["peel"]
                if (not p["stalls"]) and (p["exc_crit"] < exc):
                    break
                exc = round(exc + 1e-5, 6)
                r = eval_fixed(lf, lg, exc)
            return exc, r

        def summarize(rid: str, desc: str, lf: float, lg: float, exc: float, r: dict) -> dict:
            c = float(r["claim_decl"])
            dc = c - orig_claim
            p = r["la"]["peel"]
            g = r["geometry"]
            return {
                "id": rid, "description": desc, "lf": lf, "lg": lg,
                "exc": round(exc, 6), "exc_crit": round(p["exc_crit"], 6),
                "h": p["h"], "one_minus_h": 1.0 - p["h"], "surplus_u": p["surplus_u"],
                "stalls": p["stalls"], "peel_ok": (not p["stalls"]) and (p["exc_crit"] < exc),
                "nf_rel": round(g["nf_rel"], 3), "ng_rel": round(g["ng_rel"], 3),
                "log2_V": round(g["log2_V"], 4), "Ra": g["Ra"], "Rb_GA": g["Rb_GA"],
                "exp_run": round(r["exp_run"], 9), "claim": c, "claim_decl": r["claim_decl"],
                "delta_bits": round(dc, 6), "work_multiplier": round(2.0 ** dc, 4),
            }

        r_a = eval_fixed(66.0, 66.0, 0.023)
        ex_b1, r_b1 = solve_sc(66.0, 66.0, 1.001)
        ex_b2, r_b2 = solve_sc(66.0, 66.0, orig_ratio)
        ex_d1, r_d1 = solve_sc(66.25, 66.25, 1.001)
        ex_d2, r_d2 = solve_sc(66.25, 66.25, orig_ratio)
        ex_d3, r_d3 = solve_sc(66.50, 66.50, 1.001)

        regimes = [
            summarize("BASE", "Unmodified buggy v112 (C<1e2)", 66.0, 66.0, 0.023, r_bug),
            summarize("A", "Patch 01 only at unchanged (66.0, 66.0, exc=0.023) [STALLS]", 66.0, 66.0, 0.023, r_a),
            summarize("B1", "Fixed (66.0, 66.0), min feasible (1.001x exc_crit)", 66.0, 66.0, ex_b1, r_b1),
            summarize("B2", "Fixed (66.0, 66.0), v112 safety margin (1.0985x exc_crit)", 66.0, 66.0, ex_b2, r_b2),
            summarize("D1", "Optimal Ra<=410 symmetric (66.25, 66.25), min feasible (1.001x)", 66.25, 66.25, ex_d1, r_d1),
            summarize("D2", "Symmetric (66.25, 66.25), v112 safety margin (1.0985x)", 66.25, 66.25, ex_d2, r_d2),
            summarize("D3", "Symmetric (66.50, 66.50), min feasible (1.001x)", 66.50, 66.50, ex_d3, r_d3),
        ]

        # 9-point 0.25-bit local optimality neighborhood around D1 (66.25, 66.25)
        neighbors = []
        for lf_n in (66.0, 66.25, 66.5):
            for lg_n in (66.0, 66.25, 66.5):
                en, rn = solve_sc(lf_n, lg_n, 1.001)
                neighbors.append({"lf": lf_n, "lg": lg_n, "exc": en, "Ra": rn["geometry"]["Ra"], "claim": float(rn["claim_decl"])})

        dec_checks = {
            "A": dec_a,
            "B1": decimal_ei_crosscheck(M_fix, 66.0, 66.0, ex_b1, r_b1["geometry"]["nf_rel"], r_b1["geometry"]["ng_rel"], texc_rel),
            "D1": decimal_ei_crosscheck(M_fix, 66.25, 66.25, ex_d1, r_d1["geometry"]["nf_rel"], r_d1["geometry"]["ng_rel"], texc_rel),
        }

        print("[5/6] Recalculated v112 regimes (directly from patch -p1 patched model_bn254_v6.py):")
        for rg in regimes:
            print(f"      {rg['id']:4s} ({rg['lf']:5.2f},{rg['lg']:5.2f}) exc={rg['exc']:.6f} crit={rg['exc_crit']:.6f} | "
                  f"peel_ok={str(rg['peel_ok']):5s} | claim={rg['claim_decl']} ({rg['delta_bits']:+.4f}b, {rg['work_multiplier']:.2f}x) | Ra={rg['Ra']:6.2f}")

    aud_b1 = run_audit_for_op(66.0, 66.0, ex_b1, ["01-fix-ei-underflow-guard.patch"], update_declared=True)
    aud_d1 = run_audit_for_op(66.25, 66.25, ex_d1, ["02-fix-v112-repaired-66.25.patch"], update_declared=False)
    stor = stor_bound_sweep([(410, 1), (411, 1), (4112, 10), (4115, 10), (412, 1), (4125, 10), (415, 1)])
    print("[6/6] Official audit on repaired regimes & stor_bound.py R_A_MAX ceiling:")
    print(f"      Audit B1 (66.00/66.00) : rc={aud_b1['returncode']} ({aud_b1['passed_checks']}/{aud_b1['total_checks']}) fails={aud_b1['failed_checks']}")
    print(f"      Audit D1 (66.25/66.25) : rc={aud_d1['returncode']} ({aud_d1['passed_checks']}/{aud_d1['total_checks']}) fails={aud_d1['failed_checks']}")
    for s in stor:
        print(f"      stor_bound R_A_MAX={s['R_A_MAX']:5.1f}: ok={str(s['ok']):5s} emitter_log2={s['emitter_log2']:.5f} fails={s['failed_checks']}")

    output = {
        "upstream": man,
        "texc_rel": texc_rel,
        "original_margin_ratio": round(orig_ratio, 6),
        "ei_720bin_dissection": bins_info,
        "official_audits": {"BASE": aud_base, "A_1line_fix": aud_a, "B1_fixed_66": aud_b1, "D1_patch02_66.25": aud_d1},
        "recalculated_regimes": regimes,
        "d1_local_0p25bit_neighborhood": neighbors,
        "decimal_60digit_zero_truncation_checks": dec_checks,
        "filtsim_full_stochastic_aw_audit": stoch,
        "stor_bound_ra_max_sweep": stor,
    }
    out_path = RESULTS_DIR / "v112_repro_and_fix.json"
    out_path.write_text(json.dumps(output, indent=2) + "\n")
    print(f"\nSaved full machine-readable evidence -> {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
