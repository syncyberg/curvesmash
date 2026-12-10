# Formal Verification Report: BN254 STNFS Hypothesis H3

This document provides the complete technical specification of what has been formally proved, formally refuted, and empirically audited in the standalone Lean 4 repository [`ec-dlp-h3`](../).

- **Toolchain:** `leanprover/lean4:v4.35.0` (zero external dependencies / zero Mathlib)
- **Codebase size:** **9,189 lines** across 5 Lean files (`H3Lean.lean`: 35; `ClassNumber.lean`: 3,298; `FilteringCore.lean`: 1,507; `PercolationAudit.lean`: 2,754; `V112AuditAndBridges.lean`: 1,595)
- **Clean build:** `lake clean && lake build` (7 jobs, **0 errors, 0 warnings**)
- **Hygiene:** **0 `sorry`**, **0 `native_decide`**, **0 `admit`**, **0 custom axioms** across all **100 audited headline public theorems** ([`scripts/axiom_audit.lean`](../scripts/axiom_audit.lean))

---

## 1. Summary of Completed Work by H3 Sub-Clause

Hypothesis **H3** in BN254 Special Tower NFS (Botrel ePrint 2026/2831 Table 11; `soispoke` v86 `proof.md` / `RANK-BRIDGE.md` / `ADAPTIVE.md`) bundles three distinct claims:
- **H3-c (Class-number coprimality):** $\gcd(h(K), r) = 1$, or more specifically triviality of the $r$-torsion $\mathrm{Cl}(K)[r] = 0$ (and its $\chi$-isotypic component $\mathrm{Cl}(K)_\chi[r] = 0$) for the BN254 tower fields $K \in \{K_h, K_f, K_g\}$.
- **H3-a (Filtering completion):** Guarded zero-column-loss filtering (Algorithm 3) terminates without stalling or losing observed columns.
- **H3-b (Residual-core size caps):** The surviving linear-algebra core stays within the charged matrix-size and weight caps at full cryptographic scale ($U' \approx 2^{56.49}$ in v86, $2^{56.98}$ in Botrel Dec 2).

| Sub-Clause | Prior Status | Result in `ec-dlp-h3` | Headline Lean Theorems |
| --- | --- | --- | --- |
| **H3-c** (`Cl(K)[r] = 0`) | Assumed without certificate in both Botrel Table 11 and v86 `RANK-BRIDGE.md §1` | **Formally discharged** ($h(K) < r$ for $K_h, K_f, K_g$, deriving all three Rankin bounds inside Lean directly from Minkowski's ideal-counting sum) | [`isPrime_R_BN254`](../H3Lean/ClassNumber.lean#L774), [`h_dedekind_2_maximal`](../H3Lean/ClassNumber.lean#L1658), [`v86_tower_poly_match`](../H3Lean/ClassNumber.lean#L1677), [`minkowski_to_rankin_s2`](../H3Lean/ClassNumber.lean#L1936), [`minkowski_to_rankin_s13_12`](../H3Lean/ClassNumber.lean#L2068), [`H3c_discharge_bn254_from_minkowski`](../H3Lean/ClassNumber.lean#L3258) |
| **H3-a/b (Deterministic Core)** | No Lean formalization of Algorithm 3 dynamic filtering state machine or trim-vs-rank separation | **Formally proved** (termination, zero-column-loss invariant, LIFO back-substitution, multi-step trim-free kernel bijection, `ExcessTrim` kernel-enlargement counterexample, stall characterization, Schur-complement full-rank equivalence) | [`H3_filtering_pipeline_theorem`](../H3Lean/FilteringCore.lean#L1063), [`trimFree_trace_kernel_bijection`](../H3Lean/FilteringCore.lean#L1132), [`excessTrim_can_enlarge_kernel`](../H3Lean/FilteringCore.lean#L747), [`schur_complement_kernel_bijection`](../H3Lean/FilteringCore.lean#L1410), [`schur_complement_trivial_kernel_iff`](../H3Lean/FilteringCore.lean#L1457) |
| **H3-a/b (v86 / v109 / v112 `EI` Percolation Audit & Quadrature Dominance)** | `v86`, `v109`, and `#1 v112` claimed `stalls = False`; midpoint `EK()` comparison conflated quadrature with cutoff | **Formally refuted (exact 670-bin & 720-bin tables) + Quadrature Direction Theorem proved** (`peelIter_le_of_binsDom` proves right-endpoint is strictly more conservative than midpoint; exact 720-bin `v112` refutation + `1/1000`-bit unit bridge + `D1`-vs-`0.4` gap cert) | [`truncation_bias_theorem`](../H3Lean/PercolationAudit.lean#L472), [`bn254_exact_670bin_EI_audit_band`](../H3Lean/PercolationAudit.lean#L1566), [`peelIter_le_of_binsDom`](../H3Lean/V112AuditAndBridges.lean#L236), [`bn254_v112_exact_720bin_EI_audit`](../H3Lean/V112AuditAndBridges.lean), [`curvesmash_unit_bridge_tight`](../H3Lean/V112AuditAndBridges.lean), [`d1_vs_hardcoded_0p4_gap_cert`](../H3Lean/V112AuditAndBridges.lean), [`stratified_bn254_ledger_ordering`](../H3Lean/V112AuditAndBridges.lean) |
| **H3-a/b (Full-Scale Distributional Extrapolation)** | Empirical synthetic ladders up to $2^{28}$ extrapolated ~28.5–29 doublings to $2^{56.5}$–$2^{57}$ | **Open (formally bounded + simulator bias demonstrated)** (`verify_live_filtsim_z6` hardcodes `AW = 0.8` = 50.8 bits, masking the same `[41, 50.8]`-bit peeling band) | [`finite_ladder_non_identifiable`](../H3Lean/PercolationAudit.lean#L2721), [`monotone_ladder_extrapolation_gap`](../H3Lean/PercolationAudit.lean#L2742) |

---

## 2. Module 1: Formal Discharge of H3-c ([`H3Lean/ClassNumber.lean`](../H3Lean/ClassNumber.lean))

For Ethereum BN254 ($u = \texttt{0x44e992b44a6909f1}$, 254-bit prime subgroup order $r$), we prove the strict inequality $h(K) < r$ for all three fields in the BN254 $(6, 2)$ tower:
- $K_h = \mathbb{Q}[y]/(h(y))$, degree $6$ ($r_1 = 0, r_2 = 3$),
- $K_f = K_h[x]/(f_{M1}(x))$, degree $48$ ($r_1 = 0, r_2 = 24$),
- $K_g = K_h(\sqrt{-((u+1)w + 2)})$, degree $12$ ($r_1 = 0, r_2 = 6$).

Because $r$ is prime, $h(K) < r$ implies $\gcd(h(K), r) = 1$, hence by Lagrange's theorem on finite abelian groups (`FiniteAbGroup.trivial_r_torsion_of_lt_prime`) every $r$-torsion element of $\mathrm{Cl}(K)$ is trivial ($\mathrm{Cl}(K)[r] = 0$, and a fortiori $\mathrm{Cl}(K)_\chi[r] = 0$).

### 2.1 Primality and BN254 Arithmetic Certificates
- [`isPrime_R_BN254`](../H3Lean/ClassNumber.lean#L774): Complete from-scratch recursive Pocklington primality proof for the 254-bit order `R_BN254`, using structurally recursive modular exponentiation `powModFuel` and explicit Bézout coprimality witnesses `a * x = b * y + 1` down to trial-division leaves `< 6000` (all checked in the Lean kernel with `decide`, zero `native_decide`).
- [`bn254_chi_identities`](../H3Lean/ClassNumber.lean#L825) and [`bn254_gcd_r_p6_minus_1`](../H3Lean/ClassNumber.lean#L834): Kernel proofs of $\chi^2 - \chi + 1 \equiv 0 \pmod r$ and $\gcd(r, p^6 - 1) = 1$.

### 2.2 Explicit Suborders, Discriminants, Dedekind 2-Maximality & v86 Tower Match
1. **Base sextic CM field $K_h$ ($h(y) = y^6 - 2y^5 + y^4 + 2y^3 - 4y + 3$):**
   - [`h_bn254_totally_complex`](../H3Lean/ClassNumber.lean#L1260): Exact algebraic identity $h(y) = (y^3 - y^2 + 1)^2 + 2(y - 1)^2 > 0$ over any `LinOrdField R`, certifying $r_1 = 0, r_2 = 3$.
   - [`sInKh_sq_eq_neg2`](../H3Lean/ClassNumber.lean#L1441): Explicit embedding $\sqrt{-2} \in K_h$ via $w = -2 + \sqrt{-2}$.
   - [`Oh_mul_closed`](../H3Lean/ClassNumber.lean#L1476), [`Oh_disc_and_eisenstein_19`](../H3Lean/ClassNumber.lean#L1494), [`Oh_index_3_check`](../H3Lean/ClassNumber.lean#L1515): Constructs an explicit rank-3 $\mathbb{Z}[\sqrt{-2}]$-suborder $\mathcal{O}_h \subset \mathcal{O}_{K_h}$ of index $[\mathcal{O}_h : \mathbb{Z}[y]] = 3$ with relative trace Gram determinant $-17 + 6\sqrt{-2}$ of norm $361 = 19^2$, certifying $|\Delta_{K_h}| \le |\operatorname{disc}(\mathcal{O}_h)| = 184{,}832$ (exact via Eisenstein at $\mathfrak{p}_{19} = 1 + 3\sqrt{-2}$).
   - [`h_irred_mod_5`](../H3Lean/ClassNumber.lean#L1378), [`h_mod_2_inertia`](../H3Lean/ClassNumber.lean#L1381), and [`h_dedekind_2_maximal`](../H3Lean/ClassNumber.lean#L1658): Certifies irreducibility mod 5, $h(y) \equiv (y^3 + y^2 + 1)^2 \pmod 2$ with $y^3 + y^2 + 1$ irreducible over $\mathbb{F}_2$, and Dedekind's 2-maximality criterion in $\mathbb{Z}[y]$ via $h(y) = (y^3 - y^2 + 1)^2 + 2(y - 1)^2$ and the explicit Bézout identity $(y^3 + y^2 + 1)y + (y^2 + 1)(y^2 + y + 1) \equiv 1 \pmod 2$. Hence $2 \nmid [\mathcal{O}_{K_h} : \mathbb{Z}[y]]$, so $2\mathcal{O}_{K_h} = \mathfrak{P}^2$ with $N(\mathfrak{P}) = 8$, guaranteeing at most 2 primes above $2$ in $K_g$, each of norm $\ge 8$.
   - [`v86_tower_poly_match`](../H3Lean/ClassNumber.lean#L1677): Kernel-checked coefficient-by-coefficient match between our Lean tower polynomials (`F_coeffs_s`, `w = sInKh - 2`, `Oh_u3 2`) and v86 `model_bn254_v6.py:70` (`F_REC_COEFFS`, `W_COEFFS`, `SIGMA_NUM`).
2. **Degree-48 field $K_f = K_h[x]/(F(x^2))$:**
   - [`F_irred_mod_17`](../H3Lean/ClassNumber.lean#L1396) & [`fM1_irred_witness_43`](../H3Lean/ClassNumber.lean#L1407): Irreducibility certificates establishing $[K_f : \mathbb{Q}] = 48$ ($r_1 = 0, r_2 = 24$).
   - [`O1_basis_def_check`](../H3Lean/ClassNumber.lean#L1556), [`O1_mul_closed`](../H3Lean/ClassNumber.lean#L1582), [`O1_and_Kf_disc_cert`](../H3Lean/ClassNumber.lean#L1606): Constructs the explicit rank-4 $\mathbb{Z}[\sqrt{-2}]$-suborder
     $$\mathcal{O}_1 = \mathbb{Z}[\sqrt{-2}]\!\left\{1,\; t,\; \frac{(t + 1 - s)^2}{3s},\; \frac{(t + 1 - s)^3}{3s}\right\} \subset \mathcal{O}_{L_f^+}$$
     with relative trace Gram determinant $108$ (norm $2^4 3^6$), reducing $|\Delta_{L_f^+}|$ by $324^2 = 104{,}976\times$ down to $2^{16} 3^6$ and yielding the explicit integral suborder discriminant $|\Delta_{K_f}| \le |\operatorname{disc}(\mathcal{O}_f)| = 2^{144} \cdot 3^{42} \cdot 19^{16}$.
3. **Degree-12 field $K_g = K_h(\sqrt{-((u+1)w + 2)})$:**
   - [`Kg_beta_and_disc_cert`](../H3Lean/ClassNumber.lean#L1629): Since $u$ is odd, $-((u+1)w + 2) = (\sqrt{-2})^2 \beta$ with $\beta = -u + \frac{u+1}{2}\sqrt{-2} \in \mathbb{Z}[\sqrt{-2}]$, extracting an exact square factor $4^3 = 64$ from the relative discriminant. Moreover $17 \mid N(\beta)$ and $17^2 \nmid N(\beta)$ certifies $[K_g : K_h] = 2$, yielding $|\Delta_{K_g}| \le 184{,}832^2 \cdot 4^6 \cdot N(\beta)^3$.

### 2.3 In-Lean Minkowski-to-Rankin Derivation (Using Only $\pi > 3$)
Rather than taking Rankin bounds as external axioms, [`H3Lean/ClassNumber.lean`](../H3Lean/ClassNumber.lean) derives all three bounds inside Lean directly from Minkowski's finite ideal-counting sum `Cl.order ≤ finSumNat (fun m => a (m + 1)) B` ($B \le M_K$) using purely algebraic finite telescoping sums over any `LinOrdField R`:
- [`sum_divCount_mul_le_pow`](../H3Lean/ClassNumber.lean#L1838): Multiplicative divisor-sum bound $\sum_{m=1}^{B} d_n(m) f(m) \le (\sum_{k=1}^{B} f(k))^n$.
- [`minkowski_to_rankin_s2`](../H3Lean/ClassNumber.lean#L1936) (with [`sum_inv_sq_lt_two`](../H3Lean/ClassNumber.lean#L2511)): Derives $h(K) < 2^n M_K^2$ from `Cl.order ≤ ∑_{m=1}^B a(m)` and $a(m) \le d_n(m)$.
- [`padicVal2_oddPart_spec`](../H3Lean/ClassNumber.lean#L2049) & [`minkowski_to_rankin_s13_12`](../H3Lean/ClassNumber.lean#L2068) (with [`sum_odd_pow13_12_lt_seven`](../H3Lean/ClassNumber.lean#L2615) and [`sum_two_part_lt_64_49`](../H3Lean/ClassNumber.lean#L2771)): Splits $m = 2^{v_2(m)} m_{\mathrm{odd}}$ and derives $h(K)^{12} < (64/49)^{12} \cdot 7^{12 n} \cdot M_K^{13}$ via elementary binomial convexity $b^{12} - a^{12} \le 12(b-a)b^{11}$.
- [`padTuple_injective_and_valid`](../H3Lean/ClassNumber.lean#L2425): Combinatorial proof of $a_K(p^k) \le d_n(p^k)$ via injective tuple padding.

| Field | Degree $n$ | Rankin Exponent $s$ | Pure-Nat Kernel Theorem | Verified Margin ($\log_2(r / \text{upper bound})$) |
| --- | ---: | :---: | --- | ---: |
| $K_h$ | 6 | $s = 2$ | [`bn254_Kh_bound_nat`](../H3Lean/ClassNumber.lean#L2852) | **239.65 bits** |
| $K_f$ | 48 | $s = 2$ | [`bn254_Kf_bound_nat`](../H3Lean/ClassNumber.lean#L2857) | **37.40 bits** |
| $K_g$ | 12 | $s = 13/12$ | [`bn254_Kg_bound_nat`](../H3Lean/ClassNumber.lean#L2863) | **3.94 bits** |

End-to-end theorem: [`H3c_discharge_bn254_from_minkowski`](../H3Lean/ClassNumber.lean#L3258) (strictly subsuming [`H3c_discharge_bn254`](../H3Lean/ClassNumber.lean#L3203)).

---

## 3. Module 2: Deterministic H3 Filtering Core ([`H3Lean/FilteringCore.lean`](../H3Lean/FilteringCore.lean))

Formalizes the complete deterministic filtering pipeline of Botrel Algorithm 3 (§6.2) and v86 `verify_live_filtsim_z6` / `RANK-BRIDGE.md §1`:

1. **Eisenstein Ring & Modular Homomorphism (`ZOmega`, lines 38–189):**
   - Exact ring $\mathbb{Z}[\omega]$ ($\omega^2 - \omega + 1 = 0$), exact 6-unit group `isUnit` / `invUnit`, ring homomorphism $\varphi_\chi : \mathbb{Z}[\omega] \to \mathbb{Z}/r\mathbb{Z}$ (`phiChi_add`, `phiChi_sub`, `phiChi_mul`, `phiChi_unit_inv`), and BN254 instantiation `bn254_chi_eisenstein_hom`.
2. **Dynamic Guarded Filtering State Machine (`FiltState`, lines 352–1240):**
   - Models all three guarded steps (`SafePeelGuard`/`safePeelStep`, `ExcessTrimGuard`/`excessTrimStep`, `GuardedMergeGuard`/`guardedMergeStep`), LIFO reconstruction stack `stackWellOrdered`, and zero-column-loss invariant `ZeroLossInv` (`activeCols ∪ stackCols = obs`, disjoint, every active column has degree $\ge 1$).
   - [`H3_filtering_pipeline_theorem`](../H3Lean/FilteringCore.lean#L1063): For *every* finite trace `FiltTrace steps s0 sf`, proves:
     1. **Termination:** `steps + sf.rowAliveCount = s0.rowAliveCount` ($\implies$ `steps ≤ R`),
     2. **Zero-column-loss conservation:** `ZeroLossInv s0 obs → ZeroLossInv sf obs` (`n_lost_cols = 0`),
     3. **Forward kernel soundness:** `s0.InKernel r chi w → sf.InKernel r chi w`,
     4. **LIFO back-substitution soundness:** `backSub r chi sf.stack w_core` preserves all active coordinates and satisfies every stacked pivot equation mod $r$.
   - [`trimFree_trace_kernel_bijection`](../H3Lean/FilteringCore.lean#L1132): Full **multi-step exact kernel bijection** $\ker_{\mathbb{Z}/r\mathbb{Z}}(s_0) \cong \ker_{\mathbb{Z}/r\mathbb{Z}}(s_f)$ via `backSub r chi sf.stack` (including exact backward lift into *every* initially alive row of $s_0$) for any trace of `SafePeel` + `GuardedMerge` steps (extending single-step [`safePeel_kernel_bijection`](../H3Lean/FilteringCore.lean#L654) and [`guardedMerge_kernel_bijection`](../H3Lean/FilteringCore.lean#L971)).
   - [`excessTrim_can_enlarge_kernel`](../H3Lean/FilteringCore.lean#L747): Explicit witness over $\mathbb{Z}[\omega]$ mod $r = 7, \chi = 3$ (`Row 0 = [1, 1], Row 1 = [1, 1], Row 2 = [1, 2]`) proving that a legal **zero-column-loss** `ExcessTrim` step can strictly enlarge the kernel from $\{0\}$ to $\langle [1, 6]\rangle$, formally separating H3 zero-column-loss from H-R full rank.
   - [`safePeel_stall_iff`](../H3Lean/FilteringCore.lean#L1198) & [`multiSingleton_stall_witness`](../H3Lean/FilteringCore.lean#L1231): Exact characterization of `SafePeel` stalls plus an explicit unit-entry stall witness.
3. **Topological Partial Triangulation & Schur-Complement Equivalence (`TopoTriangular`, lines 1245–1505):**
   - Formalizes v86's timestamp ordering (`verify_bn254_v6.py:683-695`): unique forward-substitution solvability (`mul_invMul`, `unique_solve`), [`schur_complement_kernel_bijection`](../H3Lean/FilteringCore.lean#L1410), and [`schur_complement_trivial_kernel_iff`](../H3Lean/FilteringCore.lean#L1457):
     $$\ker_{\mathbb{Z}/r\mathbb{Z}}\!\begin{pmatrix} L_{\mathrm{rec}} & B_{\mathrm{rec}} \\ E_{\mathrm{live}} & M_{\mathrm{live}} \end{pmatrix} \;\cong\; \ker_{\mathbb{Z}/r\mathbb{Z}}(M_{\mathrm{prod}}), \qquad \ker = \{0\} \iff \ker(M_{\mathrm{prod}}) = \{0\}.$$

---

## 4. Module 3: v86 `EI` Percolation Bug & Zero-Gap Formal Refutation ([`H3Lean/PercolationAudit.lean`](../H3Lean/PercolationAudit.lean))

### 4.1 Discovery of the `model_bn254_v6.py:965` Underflow-Guard Bug
In `soispoke`'s pinned commit `e0f264bfad067b5adcf4a8776a9e798e05732860`, `model_bn254_v6.py:961-966` evaluates the 2-core density-evolution operator $G_E(h) = 1 - \exp(-B_E(h))$ as:

```python
def G(h):
    B = 0.0; F = 1.0 - h
    for (G_i, H_i) in E:
        C = G_i * e_val
        if C < 1e2: B += H_i * exp(-C * F)   # BUG: tests C < 100 instead of C * F < 100
    return 1.0 - exp(-B)
```

Compare line 975 (`K(e_val)`), which correctly checks `C * F < 1e2`. Testing `C < 100` on line 965 silently deletes **424 of the 670 prime bins** (all primes below ~51.1–51.4 bits at `exc = 0.0394`), even though near $h \approx 0.9999$ ($F = 1 - h \approx 10^{-4}$) those `[42, 51]`-bit primes have surviving 2-core exponent $C \cdot F \in [0.01, 5]$ where $\exp(-C \cdot F)$ reaches $0.86$.

**Shared conceptual blind spot in v86's simulator (`verify_bn254_v6.py:454-468`):**
Direct inspection of `verify_live_filtsim_z6` reveals the identical misconception: it hardcodes `AW = 0.8` (`t_dense = 0.8`, i.e., `50.8` bits at `lf = 63.5`) and replaces all primes in `[lsmall, 50.8]` bits with a static unpeeled weight `w_mid = AO`, conflating initial prime degree $C \ge 50..100$ with surviving 2-core degree $C(1 - h)$. Re-running v86's exact peeling distribution with `AW = 0.80` vs. `AW = 0.65` (`41.3` bits) empirically produces an **8.4×–10.0× collapse** in `surplus_u`:
- `log2U = 20`: `surplus_u` drops from `3.82e-5` (`AW = 0.80`) to `3.82e-6` (`AW = 0.65`, **10.0×**).
- `log2U = 22`: `surplus_u` drops from `6.01e-5` (`AW = 0.80`) to `7.15e-6` (`AW = 0.65`, **8.4×**).

### 4.2 Exact Numerical Audit (120-Digit Dickman $\rho$ + Independent RK4 ODE Cross-Check)
Dickman's $\rho(u)$ was independently computed to 120-digit `Decimal` precision and cross-checked against an independent RK4 ODE integration of $u\rho'(u) = -\rho(u-1)$ (max relative error `7.57e-4` at $u = 7.5$, `1.23e-14` at $u = 2.0$), confirming `O = log2_U_z6(63.5, 63.5) = 56.4889854114838117...` and all 41 half-bit Dickman $\kappa_\rho$ grid brackets (`kfLoTab`, `kgLoTab`):

| Configuration | `EI` Mode | $h^*$ | $1 - h^*$ | $g = \mathrm{exc}(1 - h^*)$ | `cols` | `surplus_u` | `exc_crit` | `stalls` (`≤ 2e-5`) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| **v86 (`63.5/63.5, exc = 0.0394`)** | **Buggy (`C < 100`)** | `0.998490117` | `1.510e-3` | `5.949e-5` | `3.789e-5` | `2.160e-5` | `0.037348` | `False` |
| **v86 (`63.5/63.5, exc = 0.0394`)** | **Corrected (`C*F < 100`)** | `0.999887446` | `1.126e-4` | `4.435e-6` | `2.557e-6` | **`1.877e-6`** | **`0.100335`** | **`True`** |
| **v86 default (`nf=403.5, ng=468.2`)** | Corrected (`C*F < 100`) | `0.999975577` | `2.442e-5` | `9.623e-7` | `5.536e-7` | `4.086e-7` | `0.170036` | `True` |
| **Botrel Dec 2 (`64/64, exc = 0.283`, evaluated under `v86` `2e-5` gate)** | Buggy (`C < 100`) | `0.986176846` | `1.382e-2` | `3.912e-3` | `2.907e-3` | `1.005e-3` | — | `False` |
| **Botrel Dec 2 (`64/64, exc = 0.283`, evaluated under `v86` `2e-5` gate)** | Corrected (`C*F < 100`) | `0.990508602` | `9.491e-3` | `2.686e-3` | `1.966e-3` | `7.200e-4` | — | `False` |
| **Botrel `bn254-c6-v60-gt` (own `DZ`, `TEXC_REL = 4.8e-5`)** | **Corrected (`C*E < 100`)** | `0.994912970` | `5.087e-3` | `1.440e-3` | `1.061e-3` | **`3.786e-4`** | **`0.300929`** | **`True` (`≤ 4.8e-4`)** |

Important clarifications across versions:
- Under `v86`/`v109`'s relaxed `TEXC_REL = 2e-6` gate (`10 · TEXC_REL = 2e-5`), `(64, 64, exc = 0.283)` remains supercritical (`7.20e-4 >> 2e-5`). However, inside Botrel's actual `bn254-c6-v60-gt` submission (`bc6493238d16`), `TEXC_REL = 4.8e-5` (`10 · TEXC_REL = 4.8e-4`, `nf = 382.56, ng = 464.59`): fixing the same `C < 100` guard inside `v60`'s `DZ` drops `surplus_u` from `7.037e-4` to `3.786e-4 ≤ 4.8e-4` (`stalls = True`, `exc_crit = 0.3009 > 0.283`), failing `v60`'s own `peel_ok` gate and requiring a modest `+0.1791`-bit excess adjustment (`exc = 0.2830 → 0.3030`, `79.7812 → 79.9603`).
- Stage-4 coupling (`peel_h = Bu['h']`): in `v20–v70d` (where `G_HI_ONE_ON = False`), changing `peel_h` directly alters Stage-4 descent `two_logs` and `claim`; in `v76d–v112` (where `G_HI_ONE_ON = True`), `G` is forced to `1.0` for `D >= 544`, so `peel_ok` fails solely via `EI` while `two_logs` is unchanged until `exc` is raised. See [`../v109-bug-repro/BUG_REPORT.md`](../v109-bug-repro/BUG_REPORT.md) and [`../v109-fixed-recalc/RECALC_REPORT.md`](../v109-fixed-recalc/RECALC_REPORT.md).

### 4.3 Formal Lean 4 Proofs in `PercolationAudit.lean`
Extending `LinOrdField` with only three `ExpField` axioms (`exp 0 = 1`, `exp (x + y) = exp x * exp y`, `∀ t, 1 + t ≤ exp t`), we prove:
1. [`truncation_bias_theorem`](../H3Lean/PercolationAudit.lean#L472) and [`B_op_antitone_exc`](../H3Lean/PercolationAudit.lean#L434) / [`peelIter_antitone_exc`](../H3Lean/PercolationAudit.lean#L456): Filtering out *any* subset of nonnegative bins monotonically lowers (`≤`) $G_E(h)$ and every peeling iterate `peelIter E exc n`, weakly inflating $1 - h_n$; lowering `exc` monotonically raises `peelIter E exc n`.
2. **Exact 670-bin audit across `exc ∈ [0.0387, 0.0394]`** ([`bn254_exact_670bin_EI_audit_band`](../H3Lean/PercolationAudit.lean#L1566), instantiated at `v86` in [`bn254_v86_exact_670bin_EI_audit`](../H3Lean/PercolationAudit.lean#L2636) and at `v109` in [`bn254_v109_exact_670bin_EI_audit`](../H3Lean/PercolationAudit.lean#L2678)):
   - Takes **no `hdom` dominance hypothesis and no `hsum_bug` hypothesis** (taking explicit `ExpField`, `O`, `lnF`, and 41-point Dickman `κ_ρ` grid hypotheses directly in the theorem signature).
   - Directly constructs `v86_EI_bins_exact O ln2 lnF kf kg` (all 335 $f$-bins + 335 $g$-bins matching `model_bn254_v6.py:956-959`).
   - Derives [`ln2_bracket`](../H3Lean/PercolationAudit.lean#L1256) ($0.691 < \ln 2 < 0.696$) solely from `exp ln2 = 2` via `pow128Nat`, and [`log_bounds_of_exp`](../H3Lean/PercolationAudit.lean#L187) ($(F-I)/F \le \ln(F/I) \le (F-I)/I$) solely from `exp_ge_one_add`.
   - Certifies 80-bin split-$f$/$g$ dominance ([`ep80_dominance_cert`](../H3Lean/PercolationAudit.lean#L1429)) and 10-step staircase ([`ep80_staircase_cert`](../H3Lean/PercolationAudit.lean#L1430)), proving for *every* `exc ∈ [0.0387, 0.0394]`, *every* iterate, and *every* fixed point $h_{\mathrm{true}} \in [0, 1]$:
     $$h_{\mathrm{true}} \ge \frac{1999}{2000} \quad\text{and}\quad \mathrm{surplus}_u(E_{\mathrm{exact}}, \mathrm{exc}, h_{\mathrm{true}}) < 10 \cdot \mathrm{TEXC\_REL}.$$
   - Certifies that all 424 bins below the cutoff (`S < 210` on $f$, `S < 214` on $g$) satisfy $C \ge 100$ even at `exc = 0.0387` ([`dropped_bins_v109_cert`](../H3Lean/PercolationAudit.lean#L1450)), bounds the kept 246 bins by $\sum b_i \le 670/100$ ([`kept_bins_sumB_cert`](../H3Lean/PercolationAudit.lean#L1470)), and proves $h_{\mathrm{bug}} < 999/1000$ ([`buggy_670_cert`](../H3Lean/PercolationAudit.lean#L1471)), yielding $2(1 - h_{\mathrm{true}}) < 1 - h_{\mathrm{bug}}$ for all iterates $n \ge 1$ and all fixed points.
3. **Tight super-bin audit** ([`bn254_v86_true_EI_stalls`](../H3Lean/PercolationAudit.lean#L959), [`bn254_v86_buggy_vs_true_divergence`](../H3Lean/PercolationAudit.lean#L1163)): Certifies $h^*_{\mathrm{true}} \ge 2499/2500$, $\mathrm{surplus}_u \le 1576/10^8 < 2000/10^8$, and $1 - h^*_{\mathrm{bug}} > \frac{5}{2}(1 - h^*_{\mathrm{true}})$ (exact numerical ratio $13.4\times$).
4. **Extrapolation non-identifiability** ([`finite_ladder_non_identifiable`](../H3Lean/PercolationAudit.lean#L2721), [`monotone_ladder_extrapolation_gap`](../H3Lean/PercolationAudit.lean#L2742)): Formal proof that verifying any property or strictly monotone cap ladder on $k \le 28$ leaves $k = 56$ logically underdetermined.

---

## 5. Module 4: Exact 720-Bin `#1 v112` Audit, Quadrature Dominance & Reconciliation Bridges ([`H3Lean/V112AuditAndBridges.lean`](../H3Lean/V112AuditAndBridges.lean))

1. **Quadrature Direction Theorem (`B_op_le_of_binsDom`, `G_op_le_of_binsDom`, `peelIter_le_of_binsDom`, `append_bins_peelIter_mono`):** Proves over any `ExpField R` that pairwise dominance `a_hi ≤ a_lo` and `b_lo ≤ b_hi` implies `peelIter E_lo exc n ≤ peelIter E_hi exc n` (`1 - h_hi ≤ 1 - h_lo`) at every iteration. Paired with the 2,060-bin verification in [`scripts/reproduce_paper_tables.py`](../scripts/reproduce_paper_tables.py) (`0` violations across `v85/v86`, `v109`, and `v112`), this proves right-endpoint quadrature is strictly *more conservative* than midpoint quadrature (`+8.24%` to `+10.06%` higher survival under midpoint).
2. **Exact 720-bin `#1 bn254-c6-v112-gt` formal refutation (`bn254_v112_exact_720bin_EI_audit`):** Uses 100 two-bin (`0.2`-bit) bands over `[46.0, 66.0]`, a 101-point Dickman grid, `pow256Nat`, and a 9-step staircase (`ep200_dominance_v112_cert`, `ep200_staircase_v112_cert`) to prove $h_{\mathrm{true}} \ge 1999/2000$ and $\mathrm{surplus}_u < 1.5\times 10^{-5}$ with zero dominance or $\sum b_i$ hypotheses, while proving the buggy `C < 100` filter drops all 226 low $f$-bins and 228 low $g$-bins (`dropped_bins_v112_cert`), keeps $\sum b_i \le 6.55$ (`kept_bins_sumB_v112_cert`), and yields $h_{\mathrm{bug}} < 999/1000$ and $2(1 - h_{\mathrm{true}}) < 1 - h_{\mathrm{bug}}$ (`buggy_655_cert`).
3. **Reconciliation bridges with Sullivan (`grittygrease/ecdlp.dev`, Paper II):**
   - `curvesmash_unit_bridge_tight`: exact `1/1000`-bit kernel proof $15.646 < \log_2(20{,}000 / 0.39) < 15.647$ (tightening Sullivan's `1/16`-bit bracket by `62.5×`).
   - `d1_vs_hardcoded_0p4_gap_cert`: kernel proof of the `> 793×` survival inflation and `> 9.2×` 2-core coverage deficit remaining on our `EI`-only `v112` repair `D1` against legacy `h = 0.4`.
   - `stratified_bn254_ledger_ordering`: strict four-layer ledger ordering across Layer 0 (buggy), Layer 1 (our Stage-3 `EI`-only bounds), Layer 2 (Sullivan's zero-`0.4` supercritical models), and Layer 3 (external `1 EB` physical-memory quote).

---

## 6. Axiom Audit Breakdown ([`scripts/axiom_audit.lean`](../scripts/axiom_audit.lean))

Running `lake env lean scripts/axiom_audit.lean` inspects **100 headline theorems** (`34` in `ClassNumber`, `19` in `FilteringCore`, `33` in `PercolationAudit`, `14` in `V112AuditAndBridges`):
- **0** `sorryAx`, **0** `Lean.ofReduceBool`, **0** `Lean.trustCompiler`, **0** custom axioms.
- **18 pure zero-axiom (`[]`) kernel certificates**:
  - `bn254_chi_identities`, `h_mod_2_inertia`, `fM1_irred_witness_43`, `Kg_beta_and_disc_cert`, `bn254_Kh_bound_nat`, `bn254_Kf_bound_nat`, `bn254_Kg_bound_nat`,
  - `ZOmega.omega_rel`, `ZOmega.bn254_chi_eisenstein_hom`,
  - `bn254Staircase_cert`, `bn254Buggy_cert`, `ln2_lo_cert`, `ln2_hi_cert`, `ep80_staircase_cert`, `buggy_670_cert`,
  - `ep200_staircase_v112_cert`, `buggy_655_cert`, `stratified_bn254_ledger_ordering`.
- Remaining **82** theorems depend strictly on subsets of Lean 4's standard core foundation `[propext, Classical.choice, Quot.sound]`.
