# Trusted Computing Base (TCB) & Remaining Gaps

This document draws a strict epistemic boundary around [`ec-dlp-h3`](../): **what you must trust to accept each theorem**, **what assumptions are explicitly parameterized as theorem hypotheses (not hidden axioms)**, and **what scientific or formalization gaps remain open**.

---

## 1. Trusted Computing Base (TCB)

We separate the TCB into three distinct layers: **(A) Proof-assistant kernel**, **(B) Explicit mathematical interfaces in Lean theorem signatures**, and **(C) External validation / specification fidelity**.

### 1.1 Proof-Assistant & Build TCB (Minimal)

| Component | Status in `ec-dlp-h3` | Notes |
| --- | --- | --- |
| **Lean 4 kernel** | **Trusted** (`leanprover/lean4:v4.35.0`) | All proofs are checked solely by the Lean 4 typechecking kernel (`lake build`). |
| **Standard Lean logical axioms** | **Trusted** (`propext`, `Classical.choice`, `Quot.sound`) | Every theorem in [`scripts/axiom_audit.lean`](../scripts/axiom_audit.lean) (100 headline theorems across 4 modules) uses only a subset of these three standard axioms; 18 pure kernel certificates use **`[]` (zero axioms)**. |
| **Lean compiler / native codegen** | **NOT trusted** | **Zero `native_decide`** (`0` occurrences of `Lean.ofReduceBool` or `Lean.trustCompiler`). Every computational certificate is reduced purely inside the Lean kernel via `decide`. |
| **External Lean libraries (Mathlib, Batteries, etc.)** | **NOT trusted / NOT used** | Zero external dependencies ([`lakefile.toml`](../lakefile.toml)). All finite-field arithmetic, Pocklington primality, ordered-field algebra, polynomial arithmetic, and Eisenstein arithmetic are self-contained. |
| **External CAS / SMT oracles** | **NOT trusted inside proofs** | No PARI/GP, Z3, or Python output is axiomatized inside the Lean kernel; any externally computed numerical grid (see §1.2) appears explicitly as a universally quantified theorem hypothesis. |

---

### 1.2 Explicit Mathematical Interface Hypotheses (Per Module)

Because `ec-dlp-h3` is zero-dependency (no Mathlib algebraic number theory or real-analysis library), standard textbook theorems and external numerical bounds are passed **explicitly as theorem hypotheses** rather than declared as global `axiom`s. Every consumer of a theorem sees its exact premises directly in its type signature.

#### A. [`H3Lean/ClassNumber.lean`](../H3Lean/ClassNumber.lean) — [`H3c_discharge_bn254_from_minkowski`](../H3Lean/ClassNumber.lean#L3258)

| Hypothesis in Lean Signature | Mathematical Meaning | How It Is Backed |
| --- | --- | --- |
| `LinOrdField R` + `hpi : 3 < pi` | Ordered field representing $\mathbb{R}$ with $\pi > 3$ | Standard property of $\mathbb{R}$. |
| `h_mink` (for each $K \in \{K_h, K_f, K_g\}$): `Cl.order ≤ finSumNat (fun m => a (m + 1)) B` with `B ≤ M_K` and `M_K² = (n!/n^n)² (4/π)^n |Δ_K|` | **Minkowski's ideal-counting theorem**: every ideal class in $\mathrm{Cl}(K)$ contains an integral ideal of norm $\le M_K$. | Classical algebraic number theory (Neukirch, *Algebraic Number Theory*, Ch. I, §6). |
| Suborder discriminant inequalities (`D_Kh ≤ 184832`, `D_Kf ≤ 2^144 · 3^42 · 19^16`, `D_Kg ≤ 184832² · 4^6 · N(β)^3`) | $|\Delta_K| \le |\operatorname{disc}(\mathcal{O})|$ for any full-rank integral suborder $\mathcal{O} \subseteq \mathcal{O}_K$. | **Suborder integrality, multiplication closure, basis checks, irreducibility, and exact Gram determinants are ALL kernel-proved in Lean** (`Oh_mul_closed`, `Oh_disc_and_eisenstein_19`, `O1_mul_closed`, `O1_and_Kf_disc_cert`, `Kg_beta_and_disc_cert`, `h_bn254_totally_complex`, `v86_tower_poly_match`). Only the textbook theorem $|\Delta_K| \mid \operatorname{disc}(\mathcal{O})$ is external. |
| Ideal-counting divisor bounds (`a(m) ≤ d_n(m)` for $K_h, K_f$; 2-adic split `a_Kg(m) ≤ twoPartBound(v2(m)) · d_12(oddPart(m))`) | Number of ideals of norm $m$ is bounded by the $n$-fold divisor function $d_n(m)$, and for $K_g$ every prime above $2$ has norm $\ge 8$ with at most 2 primes above $2$. | **Kernel-proved combinatorial & 2-adic certificates in Lean**: `padTuple_injective_and_valid` ($a_K(p^k) \le d_n(p^k)$) and `h_dedekind_2_maximal` + `h_mod_2_inertia` (Dedekind 2-maximality $2 \nmid [\mathcal{O}_{K_h}:\mathbb{Z}[y]]$, $2\mathcal{O}_{K_h} = \mathfrak{P}^2$, $N(\mathfrak{P})=8$). Only Dedekind unique factorization of ideals is external. |

**Fully internalized (ZERO external assumptions):** 254-bit primality of `R_BN254`, $\chi^2 - \chi + 1 \equiv 0 \pmod r$, $\gcd(r, p^6 - 1) = 1$, total complexity of $K_h$, all suborder closures & Gram determinants, Dedekind 2-maximality, exact v86 polynomial match, **all three Minkowski-to-Rankin finite-sum derivations** (`minkowski_to_rankin_s2`, `minkowski_to_rankin_s13_12`), all integer margin inequalities, and finite-abelian-group $r$-torsion triviality.

#### B. [`H3Lean/FilteringCore.lean`](../H3Lean/FilteringCore.lean)

- **Mathematical hypotheses: NONE.** Every theorem (`ZOmega`, `FiltState`, `H3_filtering_pipeline_theorem`, `trimFree_trace_kernel_bijection`, `excessTrim_can_enlarge_kernel`, `safePeel_stall_iff`, `TopoTriangular.schur_complement_kernel_bijection`, `schur_complement_trivial_kernel_iff`) is 100% self-contained over `Nat`, `Int`, and `Fin`.
- **Specification-fidelity boundary (outside Lean):** One must check by code inspection that a concrete filtering implementation (Botrel Algorithm 3 or v86 `verify_live_filtsim_z6`) obeys the `SafePeelGuard`, `ExcessTrimGuard`, `GuardedMergeGuard`, and timestamp-ordering (`TopoTriangular`) invariants modeled in Lean.

#### C. [`H3Lean/PercolationAudit.lean`](../H3Lean/PercolationAudit.lean) & [`H3Lean/V112AuditAndBridges.lean`](../H3Lean/V112AuditAndBridges.lean)

| Hypothesis in Lean Signature | Mathematical Meaning | How It Is Backed |
| --- | --- | --- |
| `ExpField R` (`exp 0 = 1`, `exp (x+y) = exp x * exp y`, `∀ t, 1 + t ≤ exp t`) | Minimal algebraic interface of $(\mathbb{R}, \exp)$. | Standard real exponential; every rational exponential bound, `ln2_bracket` ($0.691 < \ln 2 < 0.696$), and `log_bounds_of_exp` ($(F-I)/F \le \ln(F/I) \le (F-I)/I$) is proved purely from these 3 axioms inside Lean. |
| `hO_lo`, `hO_hi` (`[56.4889, 56.489]` for `v86`/`v109`; `[58.9319, 58.932]` for `v112`) | Full-scale log-pool size $O = \log_2 U'(l_f, l_g)$ (`56.488985...` at `63.5`; `58.931954...` at `66.0`). | Independently verified via 60–120-digit `Decimal` evaluation in [`scripts/reproduce_paper_tables.py`](../scripts/reproduce_paper_tables.py). |
| `hkf_ge1`, `hkg_ge1`, `hkf_mono`, `hkg_mono`, and `41`-point (`v86`/`v109`) / `101`-point (`v112`) Dickman grids | Monotonicity, lower bound $\ge 1$, and $10^{-3}$-precision brackets of Dickman's $\kappa_\rho(u) = \rho(u-1)/\rho(u)$ on `[43.5, 63.5]` (`0.5`-b) and `[46.0, 66.0]` (`0.2`-b). | Independently verified via 60–120-digit `Decimal` power-series evaluation of Dickman $\rho(u)$ AND cross-checked against an independent RK4 ODE solver for $u\rho'(u) = -\rho(u-1)$. |
| `hkeep : ∀ b, keep b = true → b.a * exc < 100` (`exc ∈ [0.0387, 0.0394]` or `0.023`) | Specification of `v86`/`v109`/`v112`'s buggy cutoff (`if C < 1e2`). | Direct inspection of pinned commits `e0f264bfad06` (`v86`), `32bc328cc3dd` (`v109`), and `d5bbe7407bd5` (`v112`). |

**Fully internalized (ZERO `hdom` / `hsum_bug` gap; ZERO hypotheses for Quadrature Direction & Unit Bridge):** Dominance of both the exact 670-bin (`v86`/`v109`) and 720-bin (`v112`) tables, all peeling staircases to $h_{\mathrm{true}} \ge 1999/2000$, `surplus_u < 10 · TEXC_REL`, low-bit bin drops, `sumB E_bug`, $h_{\mathrm{bug}} < 999/1000$, `2*(1-h_true) < 1-h_bug`, `peelIter_le_of_binsDom`, `curvesmash_unit_bridge_tight`, `d1_vs_hardcoded_0p4_gap_cert`, and `stratified_bn254_ledger_ordering`.

#### D. Stage-3→4 Reconciliation Boundary (`h = 0.4` Hardcoded Shortcut)
As analyzed in [`paper/curvesmash_bn254_ei_audit.pdf`](../paper/curvesmash_bn254_ei_audit.pdf) §5 and Nick Sullivan's Paper II (`grittygrease/ecdlp.dev`), repairing Stage-3 `EI` alone (`v112 D1`: `76.7039`, `v109 B1`: `77.6379`) leaves `descent_bn254_v6.py:294`'s hardcoded `h = 0.4` below `54.4` bits intact (`793.88×` survival inflation, `9.21×` 2-core coverage gap on `D1`). Those scores are therefore strictly **Layer 1 Stage-3 `EI`-only model-internal lower bounds**; removing `h = 0.4` pushes into Sullivan's **Layer 2** supercritical models (`79.80`–`80.81` u = `95.45`–`96.46` b complete `Ir`).

---

## 2. Catalog of Remaining Gaps

We distinguish **scientific / attack-soundness gaps** (which affect whether a CurveSmash score is mathematically justified) from **formalization-engineering gaps** (which would only shrink the TCB further without changing any mathematical conclusion).

### 2.1 Open Scientific Gap (Attack-Soundness Critical)

1. **Full-scale distributional H3-a/b on genuinely collected BN254 relations (OPEN):**
   - **What is missing:** For *genuinely sieved* BN254 STNFS relations at cryptographic scale ($U' \approx 2^{56.49}$–$2^{56.98}$) — **retaining all middle primes in `[41, 51]` bits inside the peeling graph** (neither dropped by `C < 100` nor collapsed into a static `w_mid` by `AW = 0.8`) — there is currently **no proof** that guarded Algorithm 3 filtering avoids stalling and keeps the residual core within the charged caps with failure probability $\le 10^{-8}$.
   - **Why finite ladders do not close it:** Both Botrel's 36-run ladder and v86's 50-run ladder stop at $U' = 2^{28}$ (~28.5–29 doublings below full scale) and use synthetic generators. As proved in [`finite_ladder_non_identifiable`](../H3Lean/PercolationAudit.lean#L2721) and [`monotone_ladder_extrapolation_gap`](../H3Lean/PercolationAudit.lean#L2742), finite-scale pass/monotonicity checks leave full-scale behavior logically underdetermined without an explicit asymptotic/distributional theorem.
   - **Specific vulnerability across submissions (`v86`/`v109`/`v112` vs. Botrel `v60`):**
     - In **`v86` (`exc = 0.0394`), `v109` (`exc = 0.0387`), and `v112` (`exc = 0.023`)**, the corrected independent-Poisson `EI` percolation model fails `peel_ok` by `2.07×–2.59×` in critical excess (`exc_crit = 0.1003 / 0.1001 / 0.0475`), adding `+1.32` to `+2.07` bits at fixed `(lf, lg)` before even addressing single-emitter RAM caps.
     - In **Botrel Dec 2 `bn254-c6-v60-gt` (`exc = 0.283`, `TEXC_REL = 4.8e-5`)**, the same `C < 100` bug is present in `DZ`: under `v86`'s relaxed `2e-5` stall gate `(64, 64, 0.283)` stays supercritical, but under `v60`'s own stricter `10 · TEXC_REL = 4.8e-4` gate `surplus_u` falls to `3.786e-4 ≤ 4.8e-4` (`exc_crit = 0.3009 > 0.283`), failing `peel_ok` and requiring a much smaller `+0.179`-bit excess adjustment (`exc = 0.283 → 0.3030`, `79.7812 → 79.9603`).

### 2.2 Out-of-Scope Neighboring Hypotheses (Not Part of H3)

Discharging H3-c and verifying deterministic filtering **does not** discharge:
- **H-R (full rank of $M_{\mathrm{prod}}$ and $A = [M_{\mathrm{prod}} \mid S_{\mathrm{prod}}]$):** Explicitly separated from H3 by [`excessTrim_can_enlarge_kernel`](../H3Lean/FilteringCore.lean#L747).
- **H-SM (Schirokauer map injectivity)** and **H-X (finite Krylov controllability/observability lengths)**.
- **H1 / H2 (smoothness, de Bruijn local-density residual bias, sampling)**, **H-ECM / H5 / H5-W (individual-logarithm descent)**, and **H4 / H-FFT / memory wall**.

See [`docs/integration-with-outer-stnfs.md`](integration-with-outer-stnfs.md) for how these hypotheses compose with `ec-dlp-h3`.

### 2.3 Formalization-Engineering Gaps (Optional TCB Shrinkage)

These do **not** affect the mathematical truth of the results, but would further shrink the interface TCB in §1.2:

1. **Internalize Minkowski's theorem & Dedekind ideal factorization in Mathlib (`ClassNumber.lean`):** Would replace the `h_mink`, discriminant-divisibility, and ideal-counting interfaces with Mathlib's `NumberField.RingOfIntegers` library (at the cost of adopting Mathlib as a large dependency).
2. **Formalize Dickman's $\rho(u)$ delay differential equation (`PercolationAudit.lean`):** Would prove the 41-point `kfLoTab`/`kgLoTab` brackets and `O ∈ [56.4889, 56.489]` inside Lean via interval arithmetic on $u\rho'(u) = -\rho(u-1)$, eliminating the external 120-digit Python/RK4 verification table.
3. **Code-to-model refinement (`FilteringCore.lean`):** Formulating a refinement proof from concrete C/Python filtering loops (Botrel Algorithm 3 / v86 `verify_live_filtsim_z6`) to `FiltState` / `TopoTriangular`.
4. **Generalize `ClassNumber.lean` to BLS12-381:** Currently `H3Lean/ClassNumber.lean` is instantiated specifically for Ethereum BN254; applying the same suborder + Rankin template to BLS12-381 (base field $\mathbb{Q}(\zeta_{15})$, degree 8; $K_f, K_g$ of higher degree) is future work.
