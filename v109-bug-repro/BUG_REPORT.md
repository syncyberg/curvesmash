# Forensic Bug Report: Percolation Cutoff & Simulator Blind Spot in `bn254-c6-v109-gt`

## 1. Executive Conclusion & Evidence Boundaries

In the pinned commit `32bc328cc3dd6cc13366037229b85f2b99f06346` (`Layr-Labs/curvesma.sh`, PR #6232), `soispoke`'s BN254 $\mathbb{G}_T$-DLP submission `bn254-c6-v109-gt` contains a concrete coding error in its 2-core percolation model `EI` (`model_bn254_v6.py:966`), which applies its exponential underflow cutoff to the **initial** degree `C` rather than the **surviving** degree `C * F`.

- **Primary finding (airtight & dispositive):** Fixing **only** that 2-character condition (`if C<1e2:` → `if C*F<1e2:`), with no other changes to parameters or acceptance thresholds, causes the submission's own official verifier `audit_bn_cm.py` to change from **PASS (`44/44`, `rc = 0`)** to **FAIL (`43/44`, `rc = 1`, failed check: `peel_ok`)**. Moreover, tracing the verifier call chain (`audit_bn_cm.py:519` → `model_bn254_v6.py:1083–1088` → `EI(...)`) confirms that **`peel_ok` is driven 100% by the analytic `EI` model** and fails on **both** independent conjuncts (`stalls = True` and `exc_crit > exc`). Neither `verify_live_filtsim_z6` nor the pre-stored `filtsim_raw` table feeds `peel_ok`; Bug #2 is strictly explanatory, and discarding Bug #2 completely still leaves the `PASS → FAIL` flip intact.
- **Scope & contribution boundary:** This establishes that `v109`'s current verification chain cannot support its claimed score `75.564899379` and must be withdrawn and re-established. It is **not** an unconditional proof that every full-scale BN254 STNFS attack on genuine relations must fail, nor a claim of discovering a novel vulnerability class: both underlying mechanisms have prior public `yukon-autoresearch[bot]` review precedents on other CurveSmash PRs (the `EI` initial-degree cutoff on `bn254-gt-macro-stnfs-v10`, PR #6195; passive middle-prime row weights `w_mid` on PRs #5387, #5700, #5707, #5889, #6138, #6270), yet neither was raised on `v109` (PR #6232) or `v112` (PR #6259). The contribution here is independent target-version reproduction, formal Lean 4 support, model-internal recalculation ([`../v109-fixed-recalc/RECALC_REPORT.md`](../v109-fixed-recalc/RECALC_REPORT.md)), and repeatable automated leader regression auditing ([`../leaderboard_audit/`](../leaderboard_audit/)).

| Field | Value |
| --- | --- |
| **Submission** | `soispoke` / `bn254-c6-v109-gt` (`bn254-gt-dlp` track) |
| **Pinned Commit** | `Layr-Labs/curvesma.sh` @ `32bc328cc3dd6cc13366037229b85f2b99f06346` (PR #6232, `2026-12-08T00:29:26Z`) |
| **Yukon AI Review** | `AI validity: valid`, Claimed Score **`75.564899379`** (`exp_run = 76.923350464`, `success = 0.999998`) |
| **Operating Point** | `lf = 63.5`, `lg = 63.5`, `exc = 0.0387`, `TEXC_REL = 2e-6`, `nf = 364.8944`, `ng = 460.1398`, `log2_U = 56.4890` |
| **Repro Harness** | [`repro_v109_bugs.py`](repro_v109_bugs.py) → [`results/repro_output.json`](results/repro_output.json) (32/32 upstream files SHA-256 verified) |

*(Historical note on subsequent PRs: `v110` PR #6234 and `v111` PR #6238 were rejected by Yukon for unrelated Stage-4 issues — `H-EB1` and `_d6_tabs` — while carrying the exact same `if C<1e2` bug; the conclusions below do not depend on leaderboard rankings or subsequent PR statuses.)*

---

## 2. Shared Conceptual Root Cause

Both findings below stem from confusing a prime ideal's **initial expected degree** in the raw relation matrix ($C_i = a_i \cdot \mathrm{exc} \ge 100$) with its **surviving 2-core degree** during near-percolation peeling ($C_i (1 - h)$).

Near $h \approx 0.99989$ ($F = 1 - h \approx 1.10 \times 10^{-4}$), a prime of 44–51 bits has initial degree $C_i \in [103, 12176] \gg 100$, yet its surviving 2-core degree is only $C_i F \in [0.011, 1.34] = O(1)$, so its peeling probability $\exp(-C_i F) \in [0.26, 0.99]$ is far from zero. Omitting all primes with $C_i \ge 100$ in `EI` removes $\Delta B = 2.519$ from the density-evolution exponent, artificially inflating $1 - h^* = \exp(-B)$ by **$13.69\times$** and masking a sub-threshold 2-core contraction that fails the model's non-stalling gate (`stalls = True`, `surplus_u < TEXC_REL < 10 * TEXC_REL`).

---

## 3. Primary Finding (Bug #1): Wrong Underflow Guard in `model_bn254_v6.py:966` (`EI`)

### 3.1 Exact Source Code (`upstream/model_bn254_v6.py`, lines 956–983)

```python
# upstream/model_bn254_v6.py:956-983  (A=1.0, D=0.0)
def EI(lf,lg,exc,nf=403.5,ng=468.2):
	O=log2_U_z6(lf,lg);E=[]
	for(P,B)in((nf,lf),(ng,lg)):
		Q=P/B;R=V(N((B-3e1)*10))
		for S in C(R):I=3e1+S*.1;F=I+.1;J=kappa_rho(Q,F/B);E.append((2.**(O-F)*6.*J,J*log(F/I)))
	def T(e_val):
		def G(h):
			B=D;F=A-h
			for(G,H)in E:
				C=G*e_val
				if C<1e2:B+=H*exp(-C*F)           # <--- LINE 966: BUG! Tests C < 100 instead of C*F < 100!
			return A-exp(-B)
		B=A
		for H in C(100):
			F=G(B)
			if U(F-B)<1e-10:return F
			B=F
		return B
	def K(e_val):
		C=e_val;F=T(C);G=C*(A-F);H=D
		for(I,J)in E:B=I*G;H+=J/I*(A-(A+B)*exp(-B)if B<1e2 else A)   # <--- LINE 976: CORRECT! B = I*C*(1-F) = C_init * F_surv < 100
		return F,G-H
	X,L=K(exc);M,G=.01,A
	for Y in C(24):
		H=.5*(M+G)
		if K(H)[1]<=1e1*TEXC_REL:M=H
		else:G=H
	return W(h=X,exc_crit=G,surplus_u=L,stalls=L<=1e1*TEXC_REL)
```

Notice the internal contradiction **10 lines apart** in the same function:
- **Line 976 (`K(e_val)`):** sets `G = e_val * (1 - h)` and checks `B = I * G < 1e2` — i.e., **`C_init * (1 - h) < 100`**, a valid underflow guard for `exp(-B)` since $e^{-100} \approx 3.7 \times 10^{-44}$.
- **Line 966 (`G(h)`):** computes `C = G * e_val` (the **initial** degree $C_{\mathrm{init}}$, *not* multiplied by `F = 1 - h`) and checks **`if C < 1e2:`** before adding `H * exp(-C * F)`.

### 3.2 Exact 670-Bin Dissection on `v109` (`lf = lg = 63.5`, `exc = 0.0387`, `nf = 364.8944`, `ng = 460.1398`)

Of the **670** $0.1$-bit prime bins on $[30.0, 63.5]$ ($335$ on $f$ + $335$ on $g$), line 966 silently drops **424 bins** (`210` on $f$ covering $[30.0, 51.0]$ bits; `214` on $g$ covering $[30.0, 51.4]$ bits), keeping only **246 bins** with $\sum_{i \in \mathrm{kept}} b_i = 6.601715$ (out of $\sum_{\mathrm{all}} b_i = 14.092378$).

At the corrected fixed point $h^*_{\mathrm{true}} = 0.99988973$ ($F_{\mathrm{true}} = 1 - h^*_{\mathrm{true}} = 1.1027 \times 10^{-4}$), the 424 dropped bins contribute **`B_dropped = 2.518838`** alongside `B_kept = 6.593702`. Representative omitted bins:

| Side | Bit Bin | Initial Deg $C_{\mathrm{init}}$ | Dropped by Line 966? | Surviving Deg $C_{\mathrm{init}} \cdot F_{\mathrm{true}}$ | $\exp(-C_{\mathrm{init}} F_{\mathrm{true}})$ | Dropped $B$ Contribution |
| :---: | :---: | ---: | :---: | ---: | ---: | ---: |
| $f$ | `[41.9, 42.0]` | `35,738.03` | **YES** | `3.9410` | `0.019429` | `0.000310` |
| $g$ | `[41.9, 42.0]` | `44,134.56` | **YES** | `4.8669` | `0.007697` | `0.000152` |
| $f$ | `[43.9, 44.0]` | `9,754.23` | **YES** | `1.0756` | `0.341079` | `0.005671` |
| $g$ | `[43.9, 44.0]` | `12,175.70` | **YES** | `1.3427` | `0.261148` | `0.005420` |
| $f$ | `[45.9, 46.0]` | `2,661.60` | **YES** | `0.2935` | `0.745645` | `0.012943` |
| $g$ | `[45.9, 46.0]` | `3,358.34` | **YES** | `0.3703` | `0.690501` | `0.015123` |
| $f$ | `[47.9, 48.0]` | `726.07` | **YES** | `0.0801` | `0.923055` | `0.016754` |
| $g$ | `[47.9, 48.0]` | `926.13` | **YES** | `0.1021` | `0.902914` | `0.020904` |
| $f$ | `[49.9, 50.0]` | `198.02` | **YES** | `0.0218` | `0.978401` | `0.018597` |
| $g$ | `[49.9, 50.0]` | `255.35` | **YES** | `0.0282` | `0.972235` | `0.023830` |
| $f$ | `[50.9, 51.0]` | `103.40` | **YES** | `0.0114` | `0.988662` | `0.019240` |
| $g$ | `[50.9, 51.0]` | `134.07` | **YES** | `0.0148` | `0.985324` | `0.024863` |

### 3.3 Structural Call Chain & Official Verifier (`audit_bn_cm.py`) Failure

Tracing the exact source path proves that `peel_ok` depends **exclusively** on the analytic `EI` model (Bug #1 alone is dispositive):

```python
# upstream/model_bn254_v6.py:1082-1088
Bt = l, e, BC
if Bt not in Am: Am[Bt] = EI(l, e, BC, nf=BM, ng=BN)   # analytic density evolution (with C<1e2 bug)
Bu = Am[Bt]
...
la = W(..., peel=Bu)                                   # line 1088: sole input to la['peel']

# upstream/audit_bn_cm.py:519
peel_ok = (not A['la']['peel']['stalls']) and (A['la']['peel']['exc_crit'] < M.OP['exc'])
```

Crucially, `verify_live_filtsim_z6` does **not** feed `peel_ok` (it feeds separate checks: `live_filtsim_z6_and_wmid_ok`, `filtsim_8scale_ladder_ok`, `h3_scaling_and_nu_h_ok`, and hardcodes legacy `v69` defaults `u = v = 64.0, Cf = 373.92, Cg = 462.41` at `verify_bn254_v6.py:443`). Likewise, the `v109`-parameter finite-scale ladder (`m184_z6_63.50_63.50_e0.0387_W14_{20..28}`) is **pre-stored `filtsim_raw` data** replayed by `c6_adaptive.py:243`, not a live simulation.

Applying **only** the 2-character fix `C` → `C*F` on line 966 of `model_bn254_v6.py` (in an isolated temp copy, with zero other edits) flips `audit_bn_cm.py` from `PASS` to `FAIL`:

| Metric | Unmodified `v109` (`C < 1e2`) | 1-Line Fix (`C * F < 1e2`) | Ratio / Gate Status |
| --- | ---: | ---: | --- |
| `audit_bn_cm.py` exit code | `0` | **`1`** | **Verifier FAILS** |
| `all_ok` (`checks` passed) | `True` (`44/44`) | **`False` (`43/44`)** | **`peel_ok` FAILS** |
| `h*` | `0.99848997` | **`0.99988973`** | — |
| `1 - h*` | `1.5100e-3` | **`1.1027e-4`** | **`13.69×` drop** (still strictly $> 0$) |
| `g = exc · (1 - h*)` | `5.8438e-5` | **`4.2676e-6`** | **`13.69×` drop** |
| `surv_cols / U` | `3.7188e-5` | **`2.4568e-6`** | **`15.14×` drop** |
| `surplus_u` | `2.1250e-5` | **`1.8108e-6`** | **`11.74×` drop** (`< TEXC_REL = 2e-6`, `11.0×` below `2e-5` gate) |
| `exc_crit` | `0.037352` (`< 0.0387`) | **`0.100112`** (`> 0.0387`) | **`2.68×` jump** (`exc` is `2.59×` below `exc_crit`) |
| `stalls` (`surplus_u ≤ 2e-5`) | `False` | **`True`** | **Model non-stalling gate fails** |

Note on `stalls = True` and two-conjunct robustness: the corrected fixed point still has strictly positive surviving rows (`g ≈ 4.27e-6`), columns (`2.46e-6`), and surplus (`1.811e-6 > 0`), so the 2-core is **not** mathematically empty. Rather, `surplus_u` falls below both `10 * TEXC_REL = 2e-5` (triggering `stalls = True`) and `TEXC_REL = 2e-6`, while `exc_crit = 0.100112` independently exceeds `exc = 0.0387`. Because `peel_ok` fails on **both independent conjuncts**, the failure does not hinge on any single choice of stall multiplier.

### 3.4 Independent 60-Digit `Decimal` Zero-Truncation Cross-Check

To rule out float64 precision artifacts or sensitivity to the `C * F < 100` threshold, `repro_v109_bugs.py` converts all 670 upstream float64 bin pairs `(a_i, b_i)` exactly into 60-digit `Decimal` values and iterates the fixed-point map with **no exponential truncation at all** (`187` iterations, fixed-point residual `6.37e-46`):

- `1 - h*` = `1.102742783790257e-4` (`|diff vs 1e-12-tol float64| = 1.36e-12`; `1.4e-10` vs upstream `1e-10`-tol `model_bn254_v6.py`)
- `surplus_u` = `1.810799923794292e-6` (`< TEXC_REL = 2e-6` and `< 10 * TEXC_REL = 2e-5`, `stalls = True`)

*(This verifies numerical stability of the 670-bin fixed point on the upstream coefficients; it does not replace an interval-arithmetic proof of Dickman's $\rho$ or a distributional proof on genuine relations.)*

### 3.5 Machine-Checked Lean 4 Support (Strictly Separated from Hypotheses & Python Checks)

To avoid conflating kernel proofs with external inputs, the formal evidence in [`../H3Lean/PercolationAudit.lean`](../H3Lean/PercolationAudit.lean) is separated into three explicit layers:

1. **Machine-checked Lean 4.35.0 theorem conclusions** (`0 sorry`, `0 native_decide`, `0` custom global axioms; standard Lean axioms `[propext, Classical.choice, Quot.sound]` only):
   - `truncation_bias_theorem`: dropping any subset of nonnegative bins monotonically lowers (`≤`) `G_op` and every peeling iterate `peelIter`, weakly inflating `1 - h_n`.
   - `B_op_antitone_exc` / `G_op_antitone_exc` / `peelIter_antitone_exc`: lowering `exc` monotonically raises `B_op`, `G_op`, and `peelIter`.
   - **`bn254_v109_exact_670bin_EI_audit`** (instantiating **`bn254_exact_670bin_EI_audit_band`** directly at `v109`'s **`exc = 387 / 10000`**): proves that for the 670-bin table `E_exact` and any filter `keep` satisfying `keep b = true → b.a * (387 / 10000) < 100`:
     - Every iterate and every fixed point `h_true ∈ [0, 1]` satisfies `1999/2000 ≤ h_true` and `surplus_u E_exact (387/10000) h_true < 10 * TEXC_REL` (`stalls = True`);
     - Every iterate `n ≥ 1` and every fixed point `h_bug ≤ 1` of `E_exact.filter keep` satisfies `h_bug < 999/1000` and `2 * (1 - h_true) < 1 - h_bug`.
2. **Explicit mathematical hypotheses in the theorem signature** (*"zero custom global axioms" does NOT mean "zero input hypotheses"*):
   - `ExpField R` (3-axiom ordered exponential field interface), `exp ln2 = 2`,
   - `564889/10000 ≤ O ≤ 56489/1000` (bracketing `log2_U_z6(63.5, 63.5)`),
   - `exp (lnF S) = (301 + S)/(300 + S)` for `S < 335`,
   - Monotonicity, `≥ 1`, and the 41-point Dickman `κ_ρ` bracket tables `kfLoTab` / `kgLoTab` on `[43.5, 63.5]`.
3. **Numerical verification outside Lean (`repro_v109_bugs.py`):**
   - Verifies that `v109`'s upstream values (`O = 56.4889854115`, `nf = 364.8944`, `ng = 460.1398`) satisfy all 160 `kfLoTab`/`kgLoTab` grid inequalities (`min_margin_kf_lo = 0.0285`, `min_margin_kf_hi = 0.00333`, `min_margin_kg_lo = 0.0438`, `min_margin_kg_hi = 0.00097`), monotonicity, and `≥ 1`.
   - Computes the exact `13.69×` / `11.74×` ratios, `exc_crit = 0.100112`, the official `audit_bn_cm.py` failure, and the 60-digit `Decimal` fixed point.

---

## 4. Secondary Finding (Bug #2, Explanatory): Simulator Cutoff Blind Spot in `verify_bn254_v6.py:454-467` (`AW = 0.8`)

**Role in the argument:** As shown in §3.3, **`peel_ok` is 100% analytic (Bug #1)** — the stochastic simulator `verify_live_filtsim_z6` neither feeds `peel_ok` nor runs at `v109` parameters by default (it hardcodes legacy `v69` parameters `u = v = 64.0, Cf = 373.92, Cg = 462.41` at `verify_bn254_v6.py:443`), and the `v109`-parameter finite-scale ladder (`2^20..2^28`) is pre-stored `filtsim_raw` data replayed by `c6_adaptive.py:243`. **Discarding Bug #2 completely leaves the Bug #1 `PASS → FAIL` flip 100% intact.** Bug #2 is strictly explanatory: it shows why the corroborating finite-scale simulator story also looked clean, by exposing the same mid-band freeze mechanism in the second engine.

Inspection of `upstream/verify_bn254_v6.py:443, 454-467` reveals the same cutoff structure:

```python
# upstream/verify_bn254_v6.py:443, 454, 462-467
u, v, Cf, Cg, Bd = 64., 64., 373.92, 462.41, .105 if BY is S else BY   # line 443: hardcoded legacy v69 params!
AW = .8; B6 = min(AW * min(u, v), max(8., log2(i / 25.) + log2(3.)))   # line 454: freezes [lsmall, 0.80*u]
...
AX = [AW + (1.0 - AW) * (a + 0.5) / Ap for a in range(Ap)]             # ONLY samples peeling columns in [0.80, 1.00]!
...
# Lines 462-467: all primes in [lsmall, 0.80 * lf] are replaced by a static scalar weight w_mid = AO that NEVER peels!
```

At `lf = lg = 63.5`, `AW = 0.80` freezes every prime between `lsmall` and `0.80 * 63.5 = 50.80` bits into a passive scalar weight `w_mid`, excluding `[lsmall, 50.80]`-bit columns from peeling entirely.

### 4.1 Density-Evolution Sensitivity on the Large-Prime Column Slice `A7[:q]`

**Experimental scope:** `filtsim_aw_audit` in [`repro_v109_bugs.py`](repro_v109_bugs.py) samples only the length-`q` large-prime slice `A7[:q]` from `verify_bn254_v6.py:454-460` at `v109` parameters (`lf = lg = 63.5, nf = 364.8944, ng = 460.1398, exc = 0.0387, log2U = 20`) across **5 RNG seeds (`201..205`)** and solves 2-core density evolution on `A7[:q]`. It **excludes** the explicit small-prime columns `range(q, AJ)` and does **not** run the full stochastic peeling+merge loop (which is tested separately in §4.2).

| `AW` | Peeling Floor (bits) | Frozen `w_mid` | $1 - h^*$ (`seed=201`) | $1 - h^*$ (5-seed mean `[min, max]`) | $\mathbb{E}[\text{surv rows}]$ at $2^{20}$ (5-seed mean) | `surplus_u` DE (5-seed mean) |
| ---: | ---: | ---: | ---: | --- | ---: | ---: |
| **`0.80` (`v109`)** | `50.80 b` | `12.1011` | `1.381e-3` | **`1.519e-3`** `[1.381e-3, 1.635e-3]` | `61.7` | `5.484e-5` |
| `0.75` | `47.62 b` | `10.7486` | `3.658e-4` | **`4.707e-4`** `[3.658e-4, 5.657e-4]` | `19.1` | `1.576e-5` |
| `0.70` | `44.45 b` | `9.5018` | `1.382e-4` | **`2.247e-4`** `[1.382e-4, 3.296e-4]` | `9.1` | `6.060e-6` |
| **`0.65`** | `41.27 b` | `8.3474` | `9.997e-5` | **`2.019e-4`** `[9.997e-5, 2.934e-4]` | `8.2` | `4.113e-6` |
| `0.60` | `38.10 b` | `7.2733` | `9.474e-5` | **`1.989e-4`** `[9.448e-5, 2.930e-4]` | `8.1` | `3.853e-6` |

- Across 5 seeds (`201..205`), lowering `AW` from `0.80` to `0.65` reduces the mean large-prime DE survival `1 - h*` by **`7.52×`** (`1.519e-3 → 2.019e-4`, ranging `5.6×–13.8×` across individual seeds due to finite-sample variance in the ~280 sampled columns with $C \ge 100$ at $2^{20}$) and reduces mean `surplus_u` by **`13.3×`** (`5.484e-5 → 4.113e-6`).
- Between `AW = 0.65` (`41.27` bits) and `0.60` (`38.10` bits), the 5-seed mean shifts by only `1.5%`, showing that the omitted sensitivity is concentrated in the `[41.3, 50.8]`-bit band frozen into `w_mid`.

### 4.2 Full Stochastic Peel+Merge Corroboration (`verify_live_filtsim_z6`, `log2U = 22`, 6 Seeds)

To move beyond the density-evolution slice of §4.1, Step `[6/6]` of [`repro_v109_bugs.py`](repro_v109_bugs.py) patches an isolated temporary copy of `upstream/verify_bn254_v6.py` at exactly two lines:

```python
# verify_bn254_v6.py:443  (legacy v69 defaults -> v109 params)
u,v,Cf,Cg,Bd=63.5,63.5,364.8944,460.1398,.105 if BY is S else BY
# verify_bn254_v6.py:454  (make freeze ceiling AW sweepable)
AW=float(__import__('os').environ.get('SIM_AW','0.8'));B6=...
```

and executes the **full stochastic peel+merge simulator** `verify_live_filtsim_z6(22, seed=s, exc_override=0.0387)` across **6 seeds (`945..950`)** (`lsmall = 14.25` bits, target excess `texc = 8`):

| `AW` | Frozen Band Top (bits) | Frozen `w_mid` | Post-Peel `s0` (mean) | Final `ncols` (mean) | Final `surplus` (mean, `texc = 8`) | `ok` Fraction |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`0.80` (shipped)** | `50.80 b` | `11.5259` | **`26.17`** | `5.33` | **`8.00`** (`8` on all 6 seeds) | **`1.00` (`6/6`)** |
| `0.75` | `47.62 b` | `10.1734` | **`0.00`** | `4.33` | **`0.00`** (range `[-2, +2]`) | `0.83` (`5/6`)* |
| **`0.70`** | `44.45 b` | `8.9265` | **`0.00`** | **`0.00`** | **`0.00`** (`0` on all 6 seeds) | **`0.00` (`0/6`)** |
| `0.65` | `41.27 b` | `7.7722` | `0.00` | `0.00` | `0.00` (`0` on all 6 seeds) | `0.00` (`0/6`) |
| `0.60` | `38.10 b` | `6.6981` | `0.00` | `0.00` | `0.00` (`0` on all 6 seeds) | `0.00` (`0/6`) |

*\*At `AW = 0.75`, the initial post-peel surplus `s0` already collapses to `0` on all 6 seeds and the final post-merge `surplus` averages `0.00` (seeds `945..950`: `+2, -2, -1, 0, +1, 0`), far below `texc = 8`; `ok` remains `True` on `5/6` seeds only because `verify_bn254_v6.py:716` checks `N_sw > 0 and N_l > 0 and merges > 0` without enforcing `surplus >= texc` (or even `surplus > 0`).*

- At `AW = 0.80`, freezing `[14.25, 50.80]`-bit primes into static `w_mid` leaves a comfortable initial surplus (`s0 = 26.17`) and trims cleanly to `surplus = texc = 8` on every seed (`6/6`).
- Letting just the `[44.45, 50.80]`-bit band peel live (`AW = 0.70`, and likewise `0.65` and `0.60`) collapses the surviving 2-core completely to **zero (`s0 = 0, ncols = 0, surplus = 0, ok = False`) on 6/6 seeds**. This directly corroborates the same mid-band failure mechanism as Bug #1 inside the full stochastic peel+merge engine.
- **Honest scope boundary:** This remains a finite-scale (`2^22`) sensitivity probe — lowering `AW` diagnoses the blind spot rather than constituting a full-scale (`2^56`) proof or a complete redesign of the multi-scale simulator (`2^20..2^28`). Bug #2 therefore remains **strongly corroborated and explanatory**, while Bug #1 (§3) carries the entire dispositive weight of the `peel_ok` failure.

---

## 5. Downstream Coupling (`descent_bn254_v6.py` & `stor_bound.py`)

1. **Stage-4 descent (`model_bn254_v6.py:1085` → `descent_bn254_v6.py:458`):**
   - `model_bn254_v6.py:1085` passes `peel_h = Bu['h']` directly into `DESC.evaluate_descent`.
   - Because `v109` sets `DESC.G_HI_ONE_ON = True`, `G` is conservatively forced to `1.0` for `D >= 544` (`≥ 54.4` bits), so the corrupted `peel_h` does **not** alter `two_logs` while `G_HI_ONE_ON = True`. For `D < 544` (`30.0..54.3` bits), line 458 hardcodes `0.4` rather than `peel_h`.
2. **Per-node 64-bit RAM ceiling (`stor_bound.py:20`):**
   - `v109` sets `R_A_MAX = F(410, 1)`, giving `emitter_log2 = 63.9505` — only `0.0495` bits below `stor_bound.py`'s `2^64`-byte per-node ceiling (`emitter_lt_2_64`).
   - As quantified in [`../v109-fixed-recalc/RECALC_REPORT.md`](../v109-fixed-recalc/RECALC_REPORT.md), raising `exc` within `v109`'s model to restore `peel_ok = True` increases the sieve radius `Ra` above `410` (to `425–448` in Regimes B–C), failing `emitter_lt_2_64` unless either the emitter is redesigned or `(lf, lg)` is raised to keep `Ra ≤ 410`.
