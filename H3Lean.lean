/-
  H3Lean.lean

  Root library module for the standalone Lean 4.35.0 formal verification suite of
  Hypothesis H3 (Filtering & Class-Number Triviality) and 2-Core Percolation Audits
  for BN254 GT-DLP STNFS attacks (Botrel ePrint 2026/2831, CurveSmash `v86`/`v109`/`v112`,
  and cross-reconciliation with Sullivan `ecdlp.dev`).

  Modules:
    - `H3Lean.ClassNumber`         : Complete formal discharge of H3-c (`Cl(K)[r] = 0` for
                                     `K ∈ {K_h, K_f, K_g}` via recursive Pocklington primality
                                     proof of `r`, suborder discriminants, Dedekind 2-maximality
                                     and 2-adic inertia, exact v86 polynomial match, and
                                     in-Lean Minkowski-to-Rankin derivation using only `π > 3`).
    - `H3Lean.FilteringCore`       : Complete deterministic verification of H3 filtering over
                                     `Z[ω]` (`SafePeel`, `ExcessTrim`, `GuardedMerge`), LIFO
                                     back-substitution, full multi-step trim-free kernel
                                     bijection, H3-vs-H-R kernel-enlargement counterexample,
                                     stall characterization, and topological Schur-complement
                                     kernel bijection + full-rank equivalence (`L_rec`, `M_prod`).
    - `H3Lean.PercolationAudit`    : 2-core density-evolution operator theory, Truncation Bias
                                     Theorem, certified BN254 `v86`/`v109` exact 670-bin audit
                                     of the `model_bn254_v6.py` `C < 1e2` bug, and finite-scale
                                     extrapolation non-identifiability theorem.
    - `H3Lean.V112AuditAndBridges` : Bin-by-bin quadrature dominance theorem (right-endpoint vs.
                                     midpoint), exact 720-bin `#1 bn254-c6-v112-gt` `EI` refutation
                                     (`bn254_v112_exact_720bin_EI_audit`), tight 1/1000-bit unit
                                     bridge (`15.646 < log2(20,000/0.39) < 15.647`), `D1` vs.
                                     `h = 0.4` gap certificates, and stratified ledger ordering.
-/

import H3Lean.ClassNumber
import H3Lean.FilteringCore
import H3Lean.PercolationAudit
import H3Lean.V112AuditAndBridges
