# `v109-fixed-recalc`: Minimal Patches & Model-Internal Ledger Recalculation for `bn254-c6-v109-gt`

This directory contains minimal unified patches fixing the `EI` underflow-guard bug (`model_bn254_v6.py:966`) and lowering the filtering simulator's `t_dense` / `AW` cutoff (`verify_bn254_v6.py:434,454`) in `soispoke`'s pinned BN254 $\mathbb{G}_T$-DLP submission **`bn254-c6-v109-gt`** (`Layr-Labs/curvesma.sh` @ `32bc328cc3dd6cc13366037229b85f2b99f06346`, PR #6232, claimed score `75.564899379`), together with an end-to-end **model-internal** recalculation executed directly on the `patch -p1`-patched upstream `model_bn254_v6.py`.

**Scope note:** All scores below are evaluated inside `v109`'s unchanged `model_bn254_v6.py` cost model (keeping `v109`'s unchanged LA caps `NC27 = 5e-7`, `NU_SW_CAP = NU_L_CAP = 3.5e-6`, descent model, and `0.25`-bit `(lf, lg)` grid). They quantify the model-internal cost impact of repairing Bug #1; they are **not** unconditional lower bounds over redesigned BN254 attack architectures, nor turnkey valid submissions (see §5 of [`RECALC_REPORT.md`](RECALC_REPORT.md) for secondary verifier failures).

## Headline Recalculated Scores (Directly from Patched Upstream `model_bn254_v6.py`)

| Regime | $(l_f, l_g)$ | Repaired `exc` | True `exc_crit` | `peel_ok` | Recalculated Score (`claim`) | $\Delta$ vs. `v109` (`75.5649`) | Work Multiplier | `Ra` vs. `stor_bound.py` (`≤ 413.5` emitter cap) |
| --- | :---: | ---: | ---: | :---: | ---: | ---: | ---: | --- |
| **BASE** (buggy `v109`, `C < 1e2`) | `(63.50, 63.50)` | `0.038700` | `0.037352` *(buggy)* | `True` *(false)* | `75.564899378` | `+0.0000 b` | `1.00×` | `388.56` (OK `≤ 410`) |
| **A** (Patch 01 only) | `(63.50, 63.50)` | `0.038700` | **`0.100112`** | **`False` (STALLS)** | *invalid* | — | — | `388.56` |
| **B1** (fixed `63.5`, min `1.001×`) | `(63.50, 63.50)` | **`0.114684`** | `0.114569` | `True` | **`77.637887291`** | **`+2.0730 b`** | **`4.21×`** | **`445.98` (exceeds `2^64` B emitter cap)** |
| **B2** (fixed `63.5`, `1.0361×` margin) | `(63.50, 63.50)` | **`0.119288`** | `0.115132` | `True` | **`77.719072572`** | **`+2.1542 b`** | **`4.45×`** | **`448.22` (exceeds `2^64` B emitter cap)** |
| **C1** (symmetric re-opt `65.0`, `1.001×`) | `(65.00, 65.00)` | `0.076667` | `0.076590` | `True` | `77.228218444` | `+1.6633 b` | `3.17×` | `427.74` (exceeds `2^64` B emitter cap) |
| **C3** (`0.25`-b 2D opt `65.0/65.25`, `1.001×`) | `(65.00, 65.25)` | **`0.072760`** | `0.072688` | `True` | **`77.181930434`** | **`+1.6170 b`** | **`3.07×`** | **`424.99` (exceeds `2^64` B emitter cap)** |
| **C4** (`0.25`-b 2D opt `65.0/65.25`, `1.0361×`) | `(65.00, 65.25)` | `0.075656` | `0.073020` | `True` | `77.255687168` | `+1.6908 b` | `3.23×` | `427.06` (exceeds `2^64` B emitter cap) |
| **D1** (max `emitter_lt_2_64` `Ra ≤ 413.5`) | `(66.00, 67.25)` | `0.048481` | `0.048432` | `True` | **`77.896495701`** | **`+2.3316 b`** | **`5.03×`** | **`413.01` (OK `≤ 413.5`, fails `63.5` tables)** |
| **D2** (unchanged `R_A_MAX=410`, `Ra ≤ 410`) | `(67.00, 67.25)` | `0.045024` | `0.044979` | `True` | **`78.392107593`** | **`+2.8272 b`** | **`7.10×`** | **`409.98` (OK `≤ 410`, fails `63.5` tables)** |
| **D3** (symmetric `Ra ≤ 410`) | `(67.25, 67.25)` | `0.043199` | `0.043156` | `True` | **`78.864239640`** | **`+3.2993 b`** | **`9.84×`** | **`409.02` (OK `≤ 410`, fails `63.5` tables)** |
| **E** (Botrel Dec 2 excess ref `0.283`) | `(63.50, 63.50)` | `0.283000` | `0.128238` | `True` | `79.550448933` | `+3.9855 b` | `15.84×` | `500.40` (exceeds `2^64` B emitter cap) |

**Summary of model-internal findings:**
- On `v109`'s fixed `(63.5, 63.5)` factor base, restoring `peel_ok = True` adds **`+2.07 to +2.15 bits` (`4.21×–4.45×` expected work)** → **`77.638–77.719`** (Regimes `B1`/`B2`), while pushing `Ra = 446–448` past `stor_bound.py`'s single-emitter `2^64`-byte ceiling.
- On the unconstrained `0.25`-bit 2D `(lf, lg)` grid (keeping `v109`'s unchanged LA caps), the local minimum is `(65.00, 65.25)` (**C3**, verified against all 8 `0.25`-bit neighbors) at **`77.182` (`+1.617 bits`, `3.07×` work)**, which still exceeds the single-emitter `2^64`-byte ceiling (`Ra = 424.99 > 413.5`) and invalidates 5 `63.5`-specific checks in `audit_bn_cm.py`.
- Sweeping `R_A_MAX` in `stor_bound.py` pins the exact single-emitter `2^64`-byte limit (`emitter_lt_2_64`) between `413.5` (`63.99891 < 64.0`) and `414.0` (`64.00587 > 64.0`). Staying under `Ra ≤ 413.5` yields **`77.896` (`+2.332 bits`, `5.03×` work)** at `(66.00, 67.25)` (**D1**); preserving `v109`'s unchanged `R_A_MAX = 410` yields **`78.392` (`+2.827 bits`, `7.10×` work)** at `(67.00, 67.25)` (**D2**), or **`78.864` (`+3.299 bits`, `9.84×` work)** symmetrically at `(67.25, 67.25)` (**D3**). All three still require regenerating `v109`'s `63.5`-specific tables and RAM checks.

## One-Command Reproduction

```bash
python3 ../scripts/fetch_v109_upstream.py   # once after cloning (auto-invoked if missing)
python3 recalc_v109_fixed.py
```

Verifies all 32 pinned upstream files against [`../v109-bug-repro/upstream/MANIFEST.sha256.json`](../v109-bug-repro/upstream/MANIFEST.sha256.json) (fetching from `Layr-Labs/curvesma.sh` @ `32bc328cc3` if absent), applies [`patches/01-fix-ei-underflow-guard.patch`](patches/01-fix-ei-underflow-guard.patch) and [`patches/02-fix-filtsim-aw-cutoff.patch`](patches/02-fix-filtsim-aw-cutoff.patch) via `patch -p1` onto an isolated copy, loads the patched upstream `model_bn254_v6.py` directly, runs all 12 regimes + 9-point `C3` local optimality check + 7 60-digit zero-truncation `Decimal` checks + 7 official 44-check `audit_bn_cm.py` suites + fine `stor_bound.py` `R_A_MAX` sweep + 5-seed `A7[:q]` large-prime `AW` DE sensitivity check (~4.5 min, zero external dependencies), and writes [`results/recalc_output.json`](results/recalc_output.json).

## Files in This Directory

| Path | Description |
| --- | --- |
| [`RECALC_REPORT.md`](RECALC_REPORT.md) | Complete model-internal recalculation report, scope caveats, self-consistent `exc_crit` feedback loop, 12-regime ledger table, 60-digit `Decimal` checks, official `audit_bn_cm.py` check status, exact `stor_bound.py` `413.5/414.0` emitter ceiling, and 5-seed `A7[:q]` `AW` DE sensitivity. |
| [`patches/01-fix-ei-underflow-guard.patch`](patches/01-fix-ei-underflow-guard.patch) | Minimal 1-line unified diff fixing `model_bn254_v6.py:966` (`C < 1e2` → `C * F < 1e2`). |
| [`patches/02-fix-filtsim-aw-cutoff.patch`](patches/02-fix-filtsim-aw-cutoff.patch) | Unified diff lowering `verify_bn254_v6.py:434,454` `t_dense` / `AW` from `0.8` to `0.65`. |
| [`recalc_v109_fixed.py`](recalc_v109_fixed.py) | End-to-end recalculation and verifier harness (runs directly on the patched upstream module). |
| [`results/recalc_output.json`](results/recalc_output.json) | Full machine-readable output from `recalc_v109_fixed.py`. |
