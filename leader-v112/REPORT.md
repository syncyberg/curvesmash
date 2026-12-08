# Forensic Reproduction & Bug-Fixed Version: `bn254-c6-v112-gt` (Current #1 Leader)

- **Target submission:** `soispoke` / `bn254-c6-v112-gt` (`bn254-gt-dlp`, PR #6259)
- **Pinned commit:** `Layr-Labs/curvesma.sh` @ `d5bbe7407bd5d6c971e41e6c8e230fb1af3224f4` (`2026-12-08T04:16:08Z`)
- **Claimed score:** `75.461288948` (`lf = lg = 66.0`, `exc = 0.023`, `TEXC_REL = 1.5e-6`, `W = 19`)
- **Upstream manifest (no vendored code):** [`upstream/MANIFEST.sha256.json`](upstream/MANIFEST.sha256.json) (30 files, byte size + SHA-256 + Git blob SHA-1)
- **Repro & builder script:** [`repro_and_fix_v112.py`](repro_and_fix_v112.py) → [`results/v112_repro_and_fix.json`](results/v112_repro_and_fix.json)

---

## 1. Exact Bug Location & Dispositive `peel_ok` Call Chain

In `model_bn254_v6.py:796-823` (`EI`), line **806** guards `exp(-C * F)` against **initial** prime degree `C = G * e_val` rather than **surviving** 2-core degree `C * F` (`F = 1 - h`), contradicting line **816** ten lines below (`B = I * e_val * (1 - h) = C * F < 1e2`):

```python
# model_bn254_v6.py:805-806 (inside G(h), where F = 1 - h)
C = G * e_val
if C < 1e2: B += H * exp(-C * F)       # BUG: drops 456 / 720 bins (f <= 52.6b, g <= 53.0b)

# model_bn254_v6.py:816 (10 lines below, inside K(e_val), where G = e_val * (1 - h))
B = I * G
H += J / I * (1 - (1 + B) * exp(-B) if B < 1e2 else 1)  # CORRECT: surviving degree C * F < 100
```

Official verifier call chain:
- `model_bn254_v6.py:923-928`: `Am[By] = EI(R, f, BF, nf=BN, ng=BO); ... la = W(..., peel=Bu)`
- `audit_bn_cm.py:482`: `peel_ok = (not A['la']['peel']['stalls']) and (A['la']['peel']['exc_crit'] < M.OP['exc'])`

`peel_ok` is **100% driven by `EI`**. Applying **only** the 2-character fix [`patches/01-fix-ei-underflow-guard.patch`](patches/01-fix-ei-underflow-guard.patch) (`C < 1e2` → `C * F < 1e2`) flips official `audit_bn_cm.py` from **PASS (`25/25`, `rc = 0`)** to **FAIL (`24/25`, `rc = 1`, `failed_checks = ['peel_ok']`)**, failing **both independent conjuncts**:

| Metric | Unmodified `v112` (`C < 1e2`) | 1-Line Fix (`C * F < 1e2`) | 60-Digit `Decimal` (Zero Cutoff) |
| --- | ---: | ---: | ---: |
| `audit_bn_cm.py` exit code | `0` (`25/25` PASS) | **`1` (`24/25`, `peel_ok` FAIL)** | — |
| `h*` | `0.99817932` | **`0.99972684`** | `0.99972684` (res `9.05e-46`) |
| `1 - h*` | `1.8207e-3` | **`2.7316e-4`** (`6.66×` drop) | `2.7316e-4` |
| `surplus_u` (`gate = 1.5e-5`) | `1.7452e-5` | **`2.8579e-6`** (`6.11×` drop) | `2.8579e-6` |
| `exc_crit` (`exc = 0.023`) | `0.020937` (`< exc`) | **`0.047532`** (`> exc`, `2.27×` jump) | — |
| `stalls` (`surplus_u <= 1.5e-5`) | `False` | **`True`** | **`True`** |

---

## 2. Bug-Fixed `v112` Regimes & Materializable Fixed Version

Because raising `exc` enlarges the sieve volume `log2_V` and average norms `(nf, ng)`, `exc_crit` shifts upward self-consistently (`0.04753 → 0.05229` at `66.0/66.0`). Directly evaluating the `patch -p1`-patched `model_bn254_v6.py` yields:

| Regime | $(l_f, l_g)$ | `exc` | `exc_crit` | `peel_ok` | Recalculated `claim` | $\Delta$ Bits | Work $\times$ | `Ra` (`<= 411.2` cap) | `audit_bn_cm.py` |
| --- | :---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: | --- |
| **BASE** (buggy `v112`) | `66.00/66.00` | `0.023000` | `0.020937`* | `True`* | `75.461288948` | `+0.0000` | `1.00×` | `372.59` (OK) | `25/25` PASS |
| **A** (Patch 01 only) | `66.00/66.00` | `0.023000` | `0.047532` | **`False`** | *invalid* | — | — | `372.59` | `24/25` (`peel_ok`) |
| **B1** (fixed `66`, `1.001×`) | `66.00/66.00` | `0.052342` | `0.052290` | `True` | **`76.777835315`** | **`+1.3165`** | **`2.49×`** | `412.36` (**exceeds `2^64` B cap**) | `24/25` (`manifest_subbounds_ok`) |
| **B2** (fixed `66`, `1.0985×`) | `66.00/66.00` | `0.058148` | `0.052933` | `True` | **`76.970383593`** | **`+1.5091`** | **`2.85×`** | `417.75` (**exceeds `2^64` B cap**) | `24/25` (`manifest_subbounds_ok`) |
| **D1** (**Patch 02**, `0.25`-b opt) | **`66.25/66.25`** | **`0.047633`** | `0.047585` | **`True`** | **`76.703865258`** | **`+1.2426`** | **`2.37×`** | **`408.85` (OK `<= 410`)** | `24/25` (`manifest_subbounds_ok`†) |
| **D2** (`66.25`, `1.0985×`) | `66.25/66.25` | `0.052907` | `0.048162` | `True` | **`76.890695265`** | **`+1.4294`** | **`2.69×`** | `414.18` (exceeds `2^64` B cap) | — |
| **D3** (`66.50`, `1.001×`) | `66.50/66.50` | `0.046335` | `0.046289` | `True` | `76.752304092` | `+1.2910` | `2.45×` | `408.81` (OK `<= 410`) | — |

- **Exact single-emitter $2^{64}$-byte RAM ceiling (`stor_bound.py`):** `R_A_MAX = 411.2` gives `emitter_log2 = 63.99989` (OK); `R_A_MAX = 411.5` gives `64.00408` (**FAIL `emitter_lt_2_64`**).
- **Why `D1` (`patches/02-fix-v112-repaired-66.25.patch`) is the cleanest model-internal fixed version:** `(66.25, 66.25)` strictly beats all 8 neighboring `0.25`-bit grid points (including fixed `66.0/66.0` by `0.074` bits), restores `peel_ok = True` (verified in 60-digit zero-truncation `Decimal`), and keeps `Ra = 408.85 <= 410.0` (preserving `stor_bound.py`'s `emitter_lt_2_64` cap).
- *†Scope boundary on `manifest_subbounds_ok` in `D1`:* `D1` passes `24/25` checks (`peel_ok`, `ram_ok`, `rows_ok`, `exp_run_ok`, `claim_ok`, etc.) and fails only `manifest_subbounds_ok`'s hardcoded volume boxes (`log2_V <= 87.659047`, `Rb_GA <= 497.56`) that were pre-fitted to the buggy `exc = 0.023` operating point. Producing a newly certifiable submission would also require re-verifying finite-scale filtering caps at the repaired operating point.

### Materialize the Bug-Fixed `v112` Directory Locally
```bash
python3 leader-v112/repro_and_fix_v112.py --materialize-fixed leader-v112/fixed
```
This applies [`patches/02-fix-v112-repaired-66.25.patch`](patches/02-fix-v112-repaired-66.25.patch) via `patch -p1` onto a verified copy of `bn254-c6-v112-gt` (fixing `model_bn254_v6.py` and updating `declared.json` to `76.703865258`).

---

## 3. Explanatory Simulator Corroboration (`verify_live_filtsim_z6`, `log2U = 22`)

`verify_live_filtsim_z6` does **not** feed `peel_ok` and hardcodes legacy `v69` defaults (`Lf = Lg = 64.0, exc = 0.105`) plus `AW = 0.8` (`verify_bn254_v6.py:443, 454`). Patching a disposable copy to `v112` parameters (`66.0, 66.0, 362.3047, 459.4895`, `exc = 0.023`, `texc = 6`) across 6 seeds (`945..950`) at `log2U = 22` shows the same mid-band blind spot in the full stochastic peel+merge engine:

| `AW` | Frozen Band Top | Static `w_mid` | Post-Peel `s0` (mean) | Final `surplus` (mean, `texc = 6`) | `ok` Fraction |
| ---: | ---: | ---: | ---: | ---: | ---: |
| **`0.80` (shipped)** | `52.80 b` | `11.5234` | **`33.17`** | **`6.00`** | **`1.00` (`6/6`)** |
| `0.75` | `49.50 b` | `10.2316` | `-0.33` | `-0.33` | `0.83` (`5/6`) |
| **`0.70 / 0.65 / 0.60`** | `46.20 / 42.90 / 39.60 b` | `9.04 / 7.93 / 6.89` | **`0.00`** | **`0.00`** | **`0.00` (`0/6`)** |

*(Explanatory finite-scale sensitivity probe only; discarding it leaves the dispositive `peel_ok` failure in §1 100% intact. Patch [`patches/03-fix-filtsim-aw-cutoff.patch`](patches/03-fix-filtsim-aw-cutoff.patch) lowers `t_dense` / `AW` to `0.65`.)*
