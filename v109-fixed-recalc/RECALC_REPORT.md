# Recalculation Report: Fixing `bn254-c6-v109-gt` and Recomputing Its Model-Internal BN254 Ledger

## 1. Scope & Epistemic Boundaries

This report documents the minimal patches applied to `soispoke`'s pinned `bn254-c6-v109-gt` submission (`Layr-Labs/curvesma.sh` @ `32bc328cc3dd6cc13366037229b85f2b99f06346`, PR #6232, claimed score `75.564899379`) and recomputes the cost ledger directly from the **`patch -p1`-patched upstream `model_bn254_v6.py`**, alongside official 44-check `audit_bn_cm.py` executions, 60-digit zero-truncation `Decimal` fixed-point checks, `stor_bound.py` `R_A_MAX` sweeps, and 5-seed density-evolution sensitivity checks on the large-prime column slice `A7[:q]`.

**Important scope caveats (read before citing any score):**
1. **Model-internal recalculations only:** Every score below is evaluated *inside `v109`'s unchanged `model_bn254_v6.py` cost model* (keeping `v109`'s unchanged linear-algebra caps `NC27 = 5e-7`, `NU_SW_CAP = NU_L_CAP = 3.5e-6`, precomputed `63.50/0.0387` `filtsim_raw` keys at line 1074, and Stage-4 descent model). These numbers quantify the **model-internal cost impact** of repairing Bug #1; they are **not** unconditional lower bounds over all possible redesigned BN254 STNFS attack architectures.
2. **Not a turnkey valid submission:** As §4 documents, every repaired regime still fails one or more secondary verifier checks in `audit_bn_cm.py` (either `manifest_subbounds_ok` / `emitter_lt_2_64` due to `Ra > 413.5`, or `63.5`-hardcoded kernel/table/RAM checks when `(lf, lg)` moves off `63.5`). Producing a new passing submission requires re-certifying those tables and/or redesigning the emitter and re-running the full stochastic filtering ladder.

All figures below are generated verbatim by [`recalc_v109_fixed.py`](recalc_v109_fixed.py) → [`results/recalc_output.json`](results/recalc_output.json) (all 32 upstream files SHA-256 verified before patching).

---

## 2. Exact Patches Applied

### Patch 01: Fix `EI` Underflow Guard ([`patches/01-fix-ei-underflow-guard.patch`](patches/01-fix-ei-underflow-guard.patch))
```diff
--- a/model_bn254_v6.py
+++ b/model_bn254_v6.py
@@ -963,7 +963,7 @@
 			B=D;F=A-h
 			for(G,H)in E:
 				C=G*e_val
-				if C<1e2:B+=H*exp(-C*F)
+				if C*F<1e2:B+=H*exp(-C*F)
 			return A-exp(-B)
```
Aligns line 966 (`G(h)`) with line 976 (`K(e_val)`), guarding `exp(-C*F)` against floating-point underflow (`C*F < 100`) instead of omitting all 424 prime bins with initial degree $C \ge 100$.

### Patch 02: Lower `t_dense` / `AW` Cutoff in Simulator ([`patches/02-fix-filtsim-aw-cutoff.patch`](patches/02-fix-filtsim-aw-cutoff.patch))
Lowers `t_dense` and `AW` in `verify_bn254_v6.py:434,454` from `0.8` (`50.80` bits at `lf = 63.5`) to `0.65` (`41.27` bits) so the `[41.3, 50.8]`-bit band is included in the large-prime column sampling interval instead of being frozen into `w_mid`.

*(Scope note on Patch 02: Patch 02 changes only the `t_dense` / `AW` cutoff. It does **not** overwrite `verify_live_filtsim_z6`'s legacy `v69` defaults `Lf = Lg = 64.0, Nf = 373.92, Ng = 462.41, excess = 0.105` at line 443, and does **not** regenerate the 50-run stochastic `filtsim_raw` table or re-calibrate `NC27 / NU_SW_CAP / NU_L_CAP`.)*

---

## 3. The Self-Consistent `exc_crit` Feedback Loop

Repairing `v109` on its fixed `(63.5, 63.5)` factor base exhibits a substantial second-order feedback loop:

1. **At `v109`'s original norms (`nf = 364.89, ng = 460.14`, `log2_V = 88.292`):** Patch 01 raises `exc_crit` from `0.037352` to **`0.100112`**.
2. **Norm growth from higher excess:** Collecting `~3×` more smooth relations enlarges the sieve volume `log2_V` from `88.292` to **`90.678`**, raising average relation norms to **`nf = 374.4, ng = 462.5`**.
3. **Second-order shift in `exc_crit`:** Larger norms increase Dickman's $\kappa_\rho$ across the middle-prime band, pushing `exc_crit` further up from `0.100112` to **`0.114569`**.

Thus even `exc = 0.110` still fails `peel_ok` at `(63.5, 63.5)`. The self-consistent minimum non-stalling excess (`1.001× exc_crit`) is **`exc = 0.114684`** (Regime `B1`), and preserving `v109`'s original `1.0361×` safety ratio (`0.0387 / 0.037352`) requires **`exc = 0.119288`** (Regime `B2`).

---

## 4. Complete Recalculated Ledger Across Remediation Regimes

Every row below is evaluated directly by the **`patch -p1`-patched upstream `model_bn254_v6.py`** (including its native 24-step bisection):

| Regime | $(l_f, l_g)$ | `exc` | `exc_crit` | $h^*$ | `surplus_u` | `nf` / `ng` | `log2_V` | `Ra` | `collection` | `la` | `lists` | `two_logs` | `exp_run` | **`claim` (0.39-gated)** | **$\Delta$ bits** | **Work ×** |
| --- | :---: | ---: | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **BASE** (buggy `v109`) | `63.50/63.50` | `0.038700` | `0.037352`* | `0.998490` | `2.13e-5` | `364.9/460.1` | `88.292` | `388.56` | `76.5600` | `70.1398` | `71.6266` | `74.4232` | `76.923350` | **`75.564899378`** | `+0.0000` | `1.00×` |
| **A** (Patch 01 only — fails `peel_ok`) | `63.50/63.50` | `0.038700` | `0.100112` | `0.999890` | `1.81e-6` | `364.9/460.1` | `88.292` | `388.56` | `76.5600` | `70.1398` | `71.6266` | `74.4232` | *fails `peel_ok`* | *invalid (`stalls=True`)* | — | — |
| **B1** (fixed `63.5`, min `1.001×`) | `63.50/63.50` | `0.114684` | `0.114569` | `0.999506` | `2.01e-5` | `374.4/462.5` | `90.678` | `445.98` | `78.8988` | `70.1398` | `72.7892` | `74.4232` | `78.996338` | **`77.637887291`** | **`+2.0730`** | **`4.21×`** |
| **B2** (fixed `63.5`, `1.0361×` margin) | `63.50/63.50` | `0.119288` | `0.115132` | `0.999472` | `2.21e-5` | `374.7/462.6` | `90.765` | `448.22` | `78.9844` | `70.1398` | `72.8319` | `74.4232` | `79.077524` | **`77.719072572`** | **`+2.1542`** | **`4.45×`** |
| **C1** (symmetric re-opt `65.0`, `1.001×`) | `65.00/65.00` | `0.076667` | `0.076590` | `0.999322` | `2.01e-5` | `371.7/461.8` | `89.955` | `427.74` | `78.4123` | `72.8529` | `72.4345` | `74.4232` | `78.586670` | **`77.228218444`** | **`+1.6633`** | **`3.17×`** |
| **C2** (symmetric re-opt `65.0`, `1.0361×`) | `65.00/65.00` | `0.079721` | `0.076944` | `0.999282` | `2.19e-5` | `372.0/461.9` | `90.039` | `429.83` | `78.4945` | `72.8529` | `72.4758` | `74.4232` | `78.661691` | **`77.303239523`** | **`+1.7383`** | **`3.34×`** |
| **C3** (`0.25`-b 2D opt `65.0/65.25`, `1.001×`) | `65.00/65.25` | `0.072760` | `0.072688` | `0.999292` | `2.01e-5` | `371.2/461.7` | `89.843` | `424.99` | `78.3376` | `73.1022` | `72.3799` | `74.4232` | `78.540382` | **`77.181930434`** | **`+1.6170`** | **`3.07×`** |
| **C4** (`0.25`-b 2D opt `65.0/65.25`, `1.0361×`) | `65.00/65.25` | `0.075656` | `0.073020` | `0.999251` | `2.19e-5` | `371.6/461.8` | `89.927` | `427.06` | `78.4195` | `73.1022` | `72.4211` | `74.4232` | `78.614138` | **`77.255687168`** | **`+1.6908`** | **`3.23×`** |
| **D1** (max `emitter_lt_2_64` `Ra ≤ 413.5`) | `66.00/67.25` | `0.048481` | `0.048432` | `0.999010` | `2.00e-5` | `369.4/461.3` | `89.348` | `413.01` | `78.5174` | `76.2227` | `72.1383` | `74.4232` | `79.254947` | **`77.896495701`** | **`+2.3316`** | **`5.03×`** |
| **D2** (unchanged `R_A_MAX=410`, `Ra ≤ 410`) | `67.00/67.25` | `0.045024` | `0.044979` | `0.998955` | `2.00e-5` | `369.0/461.2` | `89.221` | `409.98` | `79.0309` | `76.9581` | `72.0762` | `74.4232` | `79.750559` | **`78.392107593`** | **`+2.8272`** | **`7.10×`** |
| **D3** (symmetric `Ra ≤ 410`) | `67.25/67.25` | `0.043199` | `0.043156` | `0.998915` | `2.00e-5` | `368.9/461.1` | `89.180` | `409.02` | `79.6455` | `77.1919` | `72.0565` | `74.4232` | `80.222691` | **`78.864239640`** | **`+3.2993`** | **`9.84×`** |
| **E** (Botrel excess ref `0.283`) | `63.50/63.50` | `0.283000` | `0.128238` | `0.996391` | `2.68e-4` | `382.3/464.5` | `92.671` | `500.40` | `80.8734` | `70.1398` | `73.7737` | `74.4232` | `80.908900` | **`79.550448933`** | **`+3.9855`** | **`15.84×`** |

### 4.1 Local `0.25`-Bit 2D Optimality & 60-Digit Zero-Truncation `Decimal` Cross-Checks

- **Local 9-point `0.25`-bit neighborhood verification around `C3`:** `recalc_v109_fixed.py` evaluates all 9 points of `{64.75, 65.00, 65.25} × {65.00, 65.25, 65.50}` directly via the patched `model_bn254_v6.py`, verifying that `(65.00, 65.25)` (`77.1819`) strictly beats all 8 neighboring `0.25`-bit grid points (logged in `c3_local_0p25bit_neighborhood` of [`results/recalc_output.json`](results/recalc_output.json)).
- **60-digit zero-truncation `Decimal` fixed-point checks:** On every headline regime (`A`, `B1`, `B2`, `C3`, `D1`, `D2`, `D3`), solving the 670-bin fixed point in 60-digit `Decimal` with **no exponential cutoff** (`residual < 1e-45`) confirms `A` fails (`surplus_u = 1.8108e-6 <= 2e-5`, `stalls = True`) while `B1`, `B2`, `C3`, `D1`, `D2`, `D3` all satisfy `surplus_u > 2.004e-5` (`stalls = False`).

---

## 5. Official 44-Check Verifier (`audit_bn_cm.py`) & Secondary Cascade Failures

Running `v109`'s official verifier `audit_bn_cm.py` (with outward-rounded `declared.json` for repaired regimes) shows how repairing `peel_ok` triggers secondary failures in `v109`'s fixed-point certification chain:

| Audit Run | Exit Code | Checks Passed | Failed Checks | Diagnosis |
| --- | :---: | :---: | --- | --- |
| `BASE_unmodified` | `0` | `44/44` | `[]` | Passes only because of the `model_bn254_v6.py:966` cutoff bug. |
| `A_patch1_only` | `1` | `43/44` | `['peel_ok']` | 2-character fix immediately fails `peel_ok`. |
| `B1_fixed_63.5_min` | `1` | `43/44` | `['manifest_subbounds_ok']` | `peel_ok` and all 42 other checks pass, except `Ra = 445.98 > 415`. |
| `B2_fixed_63.5_margin` | `1` | `43/44` | `['manifest_subbounds_ok']` | `peel_ok` and all 42 other checks pass, except `Ra = 448.22 > 415`. |
| `C3_opt_65_65.25_min` | `1` | `39/44` | `['fp_node_prices_counted_from_kernels_ok', 'ram_ok', 'manifest_subbounds_ok', 'pt_light_ok', 'ht_pool_replay_and_pooled_bound_ok']` | Moving off `63.5` invalidates `v109`'s pre-certified `63.5` tables/RAM cap AND keeps `Ra = 424.99 > 415`. |
| `D1_ra413.5_66_67.25` | `1` | `38/44` | `['fp_node_prices_counted_from_kernels_ok', 'lattice_b2_ht256_ok', 'ram_ok', 'manifest_subbounds_ok', 'pt_light_ok', 'ht_pool_replay_and_pooled_bound_ok']` | `Ra = 413.01 ≤ 413.5` fits `stor_bound.py`'s single-emitter `2^64` B cap, but moving `(lf, lg)` off `63.5` fails 6 pre-certified `63.5` / `lat_b2` / `ram_ok` checks. |
| `D2_ra410_67_67.25` | `1` | `37/44` | `['fp_node_prices_counted_from_kernels_ok', 'lattice_b2_ht256_ok', 'trim_pairs_ok', 'ram_ok', 'manifest_subbounds_ok', 'pt_light_ok', 'ht_pool_replay_and_pooled_bound_ok']` | `Ra = 409.98 ≤ 410` preserves `v109`'s unchanged `R_A_MAX = 410`, but moving `(lf, lg)` off `63.5` fails 7 pre-certified `63.5` / `lat_b2` / `trim_pairs` / `ram_ok` checks. |

### 5.1 Exact Single-Emitter `2^64`-Byte RAM Ceiling in `stor_bound.py`

`v109`'s storage verifier `stor_bound.py:20` sets `R_A_MAX = F(410, 1)`, yielding `emitter_log2 = 63.95046 < 64.0`. Sweeping `R_A_MAX` in `stor_bound.py` pins the exact `emitter_lt_2_64` failure threshold between **`413.5`** and **`414.0`** (notice `audit_bn_cm.py:519` allows `Ra <= 415` in `manifest_subbounds_ok`, even though `stor_bound.py` already fails `emitter_lt_2_64` at `R_A_MAX = 414.0`!):

| `R_A_MAX` in `stor_bound.py` | Relevant Regime(s) | `stor_bound.ok` | `emitter_log2` (`< 64.0`?) | `machine_total_log2` | Failed Check |
| ---: | --- | :---: | ---: | ---: | --- |
| `410.0` *(v109 default)* | `BASE` (`388.56`), `D2` (`409.98`), `D3` (`409.02`) | `True` | `63.95046` (OK) | `93.3792` | `[]` |
| `412.0` | — | `True` | `63.97810` (OK) | `93.4477` | `[]` |
| `413.0` | — | `True` | `63.99197` (OK) | `93.4821` | `[]` |
| **`413.5`** | **`D1` (`Ra = 413.01`)** | **`True`** | **`63.99891` (OK)** | `93.4993` | `[]` |
| **`414.0`** | *(threshold crossed)* | **`False`** | **`64.00587` (FAIL)** | `93.5166` | `['emitter_lt_2_64']` |
| `415.0` | `audit_bn_cm.py:519` bound | **`False`** | **`64.01980` (FAIL)** | `93.5511` | `['emitter_lt_2_64']` |
| `425.0` | `C3` (`Ra = 424.99`) | **`False`** | **`64.16071` (FAIL)** | `93.9003` | `['emitter_lt_2_64']` |
| `446.0` | `B1` (`Ra = 445.98`) | **`False`** | **`64.46405` (FAIL)** | `94.6444` | `['emitter_lt_2_64']` |
| `450.0` | `B2` (`Ra = 448.22`) | **`False`** | **`64.52266` (FAIL)** | `94.7863` | `['emitter_lt_2_64']` |

Within `v109`'s cost and single-emitter storage model:
- Every configuration in Regimes **B** and **C** (`Ra = 425–448`) exceeds `stor_bound.py`'s `413.58` single-emitter `2^64`-byte limit and requires redesigning the emitter across multiple nodes (plus re-certifying `63.5`-specific tables for Regime C).
- Preserving `stor_bound.py`'s single-emitter `2^64`-byte cap (`Ra ≤ 413.5`) on the `0.25`-bit grid gives **`77.896`** (`+2.332` bits, `5.03×` work) at `(66.00, 67.25)` (**D1**); preserving `v109`'s unchanged `R_A_MAX = 410` gives **`78.392`** (`+2.827` bits, `7.10×` work) at `(67.00, 67.25)` (**D2**), or **`78.864`** (`+3.299` bits, `9.84×` work) symmetrically at `(67.25, 67.25)` (**D3**). All three still require regenerating `v109`'s `63.5`-specific verification artifacts (`fp_node`, `pt_light`, `ht_pool`, `lattice_b2`, `ram_ok`).

---

## 6. Five-Seed `AW` Density-Evolution Sensitivity on Large-Prime Slice `A7[:q]`

**Experimental scope:** `verify_aw_large_prime_de_sensitivity` in [`recalc_v109_fixed.py`](recalc_v109_fixed.py) evaluates 2-core density evolution on the length-`q` large-prime column slice `A7[:q]` at `log2U = 20` across **5 RNG seeds (`201..205`)**. It excludes the explicit small-prime columns `range(q, AJ)` and does not execute the full stochastic peeling+merge loop of `verify_live_filtsim_z6`.

| Configuration | `AW = 0.80` (`50.80b`) $1 - h^*$ 5-seed mean `[min, max]` | `AW = 0.70` (`44.45b`) $1 - h^*$ 5-seed mean `[min, max]` | `AW = 0.65` (`41.27b`) $1 - h^*$ 5-seed mean `[min, max]` | `E[surv_rows]` at $2^{20}$ (`AW = 0.65`, mean) | Shift `0.70 → 0.65` |
| --- | --- | --- | --- | ---: | ---: |
| Buggy `v109` (`exc = 0.0387`) | `1.519e-3` `[1.381e-3, 1.635e-3]` | `2.247e-4` `[1.382e-4, 3.296e-4]` | `2.019e-4` `[9.997e-5, 2.934e-4]` | `8.2` *(7.52× drop from `0.80`)* | `-10.1%` |
| Repaired **B1** (`exc = 0.114684`) | `1.840e-3` `[1.655e-3, 2.015e-3]` | `8.725e-4` `[5.795e-4, 1.119e-3]` | **`8.723e-4`** `[5.831e-4, 1.121e-3]` | **`104.9`** | **`-0.02%`** |
| Repaired **B2** (`exc = 0.119288`) | `1.874e-3` `[1.685e-3, 2.055e-3]` | `9.347e-4` `[6.381e-4, 1.189e-3]` | **`9.343e-4`** `[6.408e-4, 1.191e-3]` | **`116.9`** | **`-0.04%`** |

Once `exc` is raised into Regimes **B1/B2**, the 5-seed large-prime DE mean stabilizes between `AW = 0.70` and `AW = 0.65` to `< 0.05%` (confirming that `AW = 0.65` captures the active middle-prime peeling band in density evolution at the repaired excess). Validating full finite-scale LA caps (`NC27`, `NU_SW_CAP`, `NU_L_CAP`) still requires harmonizing `verify_live_filtsim_z6`'s parameters and running a complete multi-scale, multi-seed stochastic filtering ladder.
