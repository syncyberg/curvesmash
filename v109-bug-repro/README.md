# `v109-bug-repro`: Forensic Reproduction of Percolation & Simulator Bugs in `bn254-c6-v109-gt`

This directory provides a **commit-pinned, SHA-256- and Git-blob-verified reproduction** of a concrete percolation bug (and an associated filtering-simulator cutoff blind spot) in `soispoke`'s Yukon-validated BN254 $\mathbb{G}_T$-DLP submission (no third-party files are vendored in Git; [`../scripts/fetch_v109_upstream.py`](../scripts/fetch_v109_upstream.py) materializes the exact 32 files from `Layr-Labs/curvesma.sh` @ `32bc328cc3` against [`upstream/MANIFEST.sha256.json`](upstream/MANIFEST.sha256.json)):

- **Target submission:** `soispoke` `bn254-c6-v109-gt`
- **Repository & pinned commit:** `Layr-Labs/curvesma.sh` @ `32bc328cc3dd6cc13366037229b85f2b99f06346` (PR #6232, `2026-12-08T00:29:26Z`)
- **Yukon automated review status:** `AI validity: valid`, claimed score **`75.564899379`** (`exp_run = 76.923350464`, `lf = lg = 63.5`, `exc = 0.0387`)

**Headline conclusion (with scope boundary):** In commit `32bc328cc3dd6cc13366037229b85f2b99f06346`, `model_bn254_v6.py:966` (`EI`) applies its underflow cutoff to the initial degree `C` rather than the surviving degree `C * F`. Fixing only that 2-character condition causes the submission's own official verifier `audit_bn_cm.py` to flip from `44/44` PASS (`rc = 0`) to `43/44` FAIL (`rc = 1`, failed check: `peel_ok`). Tracing the verifier call chain (`audit_bn_cm.py:519` → `model_bn254_v6.py:1083–1088` → `EI`) proves that `peel_ok` is **100% analytic** (driven solely by Bug #1, failing on both `stalls = True` and `exc_crit > exc`); the stochastic simulator `verify_live_filtsim_z6` never feeds `peel_ok` and hardcodes legacy `v69` parameters (`verify_bn254_v6.py:443`). Bug #2 (the `AW = 0.8` mid-band freeze) is strictly explanatory — showing why the corroborating finite-scale simulator story also looked clean — and is now corroborated in **both** the large-prime DE slice (`log2U = 20`) and the full stochastic peel+merge simulator at `v109` parameters (`log2U = 22`, 6 seeds). Consequently, `v109`'s current verification chain cannot support its `75.564899379` claim and must be re-established. This establishes target-version applicability (both underlying mechanisms have prior public PR review precedents such as PR #6195 and PR #5387/#5700); it is **not** a claim of discovering a novel vulnerability class or an unconditional proof that every full-scale BN254 attack on genuine relations must fail.

## One-Command Reproduction

```bash
python3 ../scripts/fetch_v109_upstream.py   # once after cloning (auto-invoked if missing)
python3 repro_v109_bugs.py
```

Running `repro_v109_bugs.py` (~110 seconds, standard Python 3 only, zero external packages) executes six verifiable checks against the unmodified 32-file snapshot in [`upstream/`](upstream/):

1. **SHA-256 verification** of all 32 files in [`upstream/`](upstream/) against [`upstream/MANIFEST.sha256.json`](upstream/MANIFEST.sha256.json) (independently verified 32/32 byte-for-byte against GitHub commit `32bc328cc3dd6cc13366037229b85f2b99f06346`).
2. **Baseline execution** of unmodified `upstream/audit_bn_cm.py` (`rc = 0`, `44/44` checks pass, `peel_ok = True`, `claim = 75.564899377 <= 75.564899379`).
3. **Single-line bug fix test** (`model_bn254_v6.py:966`: `if C<1e2:B+=H*exp(-C*F)` → `if C*F<1e2:B+=H*exp(-C*F)`) in an isolated temp copy, running the **official `audit_bn_cm.py`**:
   - **Result:** `audit_bn_cm.py` **FAILS** (`rc = 1`, `all_ok = False`, `failed_checks = ['peel_ok']`).
   - `exc_crit` jumps **2.68×** (`0.037352 → 0.100112 > exc = 0.0387`).
   - `1 - h*` drops **13.69×** (`1.510e-3 → 1.103e-4`; strictly positive, not empty).
   - `surplus_u` drops **11.74×** (`2.125e-5 → 1.811e-6 < TEXC_REL = 2.0e-6 < 10 * TEXC_REL = 2.0e-5`, triggering `stalls = True`).
4. **670-bin dissection, 60-digit `Decimal` zero-truncation check, & Lean grid check:**
   - Shows line 966 drops **424 / 670** prime bins (`210` on $f \le 51.0\text{ b}$, `214` on $g \le 51.4\text{ b}$), deleting $\Delta B = 2.519$.
   - Confirms the corrected fixed point in **60-digit `Decimal` with zero exponential cutoff** (`187` iterations, residual `6.37e-46`, `1 - h* = 1.10274e-4`, `surplus_u = 1.81080e-6`, `stalls = True`).
   - Numerically verifies that `v109`'s norms `(364.8944, 460.1398)` satisfy all 160 `kfLoTab`/`kgLoTab` Dickman grid bounds used as explicit hypotheses by the Lean theorem.
5. **Large-prime `A7[:q]` density-evolution sensitivity across `AW`** (`verify_bn254_v6.py:454-467`, `log2U = 20`, 5 seeds `201..205`):
   - Isolating the large-prime column slice `A7[:q]` (excluding small-prime columns `range(q, AJ)` and without running the full stochastic peeling+merge loop), sweeping `AW` from `0.80` (`50.80` bits) down to `0.65` (`41.27` bits) reduces 5-seed mean `1 - h*` by **7.52×** (`1.519e-3 → 2.019e-4`; `13.82×` on `seed = 201`) and mean `surplus_u` by **13.3×** (`5.484e-5 → 4.113e-6`).
6. **Full stochastic peel+merge corroboration (`verify_live_filtsim_z6`, `log2U = 22`, 6 seeds `945..950`):**
   - Patching an isolated temp copy of `verify_bn254_v6.py` lines `443` (legacy `v69` → `v109` params) and `454` (making `AW` sweepable) and running the full stochastic peel+merge simulator at `exc = 0.0387` (`texc = 8`):
     - `AW = 0.80` (`50.80` b, shipped): `s0_mean = 26.17`, `surplus_mean = 8.00`, `ok = 6/6 (1.00)`.
     - `AW = 0.75` (`47.62` b): `s0_mean = 0.00`, `surplus_mean = 0.00` (`[-2, +2]`), `ok = 5/6 (0.83)`.
     - `AW = 0.70 / 0.65 / 0.60` (`44.45 / 41.27 / 38.10` b): complete collapse to `s0 = 0, ncols = 0, surplus = 0, ok = 0/6 (0.00)` on every seed.

## Files in This Directory

| Path | Description |
| --- | --- |
| [`BUG_REPORT.md`](BUG_REPORT.md) | Full line-by-line forensic bug report, structural `peel_ok` call-chain proof, evidence boundaries, 670-bin table, 60-digit `Decimal` check, Lean theorem vs. hypothesis separation, `AW` DE + full stochastic peel+merge corroboration, and downstream coupling (`descent_bn254_v6.py`, `stor_bound.py`). |
| [`repro_v109_bugs.py`](repro_v109_bugs.py) | Standalone zero-dependency Python reproduction harness. |
| [`results/repro_output.json`](results/repro_output.json) | Machine-readable output captured directly from `repro_v109_bugs.py`. |
| [`upstream/MANIFEST.sha256.json`](upstream/MANIFEST.sha256.json) | Cryptographic manifest pinning `Layr-Labs/curvesma.sh` @ `32bc328cc3dd6cc13366037229b85f2b99f06346` (byte size, SHA-256, and Git blob SHA-1 for all 32 upstream files; materialized on demand by [`../scripts/fetch_v109_upstream.py`](../scripts/fetch_v109_upstream.py) and gitignored). |

## Companion Directories

- **Conditional formal Lean 4 support** for the truncation bias (`truncation_bias_theorem`) and the exact 670-bin `v109` (`exc = 387 / 10000`) stalling & divergence bounds (`bn254_v109_exact_670bin_EI_audit`, `bn254_exact_670bin_EI_audit_band`): [`../H3Lean/PercolationAudit.lean`](../H3Lean/PercolationAudit.lean).
- **Patches & model-internal ledger recalculations** for `v109`: [`../v109-fixed-recalc/`](../v109-fixed-recalc/).
