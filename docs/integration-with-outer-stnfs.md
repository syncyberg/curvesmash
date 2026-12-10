# Integration with Outer STNFS Work (Botrel, Sullivan, and CurveSmash)

This document explains how our formal verification library (`H3Lean/`) and percolation audit fit into the broader **Special Tower NFS (STNFS)** ecosystem — specifically **Gautam Botrel's (GB) December 2, 2026 revision** (*Twisted Towers*, IACR ePrint 2026/2831), **Nick Sullivan's December 2026 Papers I & II** (`grittygrease/ecdlp.dev`, commit `5aa0db7f`), and the CurveSmash `bn254-gt-dlp` benchmark (`v60`, `v85-6g`, `v86`, `v109`, `v112`).

---

## 1. End-to-End STNFS Pipeline & Formal Coverage Map

In Botrel's framework (ePrint 2026/2831, §2–§8 & Table 11), a BN254 $\mathbb{G}_T$-DLP cost claim depends on four algorithmic stages plus run-gating, each backed by specific hypotheses:

```mermaid
flowchart TD
    S1["Stage 1: Relation Collection (H1, H2)<br/>BN254 (6,2) tower, Z[ω] orbits, B = 2^64 (GB) / 2^63.5 (v86)"]
    S2["Stage 2: Guarded Filtering (H3-a/b)<br/>Algorithm 3: SafePeel + GuardedMerge + ExcessTrim"]
    CN["Tower Class Groups (H3-c)<br/>Cl(K_h)[r] = Cl(K_f)[r] = Cl(K_g)[r] = 0"]
    S3["Stage 3: Block Wiedemann LA (H-SM, H-R, H-X)<br/>Schur complement M_prod + shifted σ-basis (Prop. 13)"]
    S4["Stage 4: Individual-Log Descent (H-ECM, H-EA, H5, H5-W)<br/>Consumes peel_h = h* from Stage 2"]
    Gate["Step 0 Run-Gating & Cost Ledger (H4, H-FFT, GB Thm. 14)<br/>Expected work in 20,000-Ir reference units"]

    S1 -->|"Raw Z[ω] relations & excess exc"| S2
    CN -->|"H3Lean.ClassNumber (DISCHARGED)<br/>No r-torsion obstruction mod r"| S3
    S2 -->|"H3Lean.FilteringCore (PROVED)<br/>Zero-loss + trim-free kernel bijection"| S3
    S2 -->|"H3Lean.PercolationAudit<br/>v60 +0.18b; v86/v109/v112 STALL (+1.32–2.07b)"| S4
    S3 -->|"GB stnfs_sge_rank_theorem.lean (Thm. 12)<br/>+ Prop. 13 virtual logs"| S4
    S4 -->|"Failure budget & retry work"| Gate
    S1 --> Gate
    S3 --> Gate
```

---

## 2. Exact Composition with Gautam Botrel's (GB) Lean 4.36 Artifacts

Botrel's December 2 revision (ePrint 2026/2831, §9.1 & Appendix C, p. 46) reports two standalone, zero-dependency Lean 4.36 files:
1. **`cm_split_and_gate_theorems.lean`** — universal $j = 0$ CM Eisenstein splitting identities and **Theorem 14** (run-gate variance floor & MRL early-truncation equivalence).
2. **`stnfs_sge_rank_theorem.lean`** — **Theorem 12** (signed block-triangular SGE kernel isomorphism $\ker_{\mathbb{Z}/r\mathbb{Z}}(M^T) \cong \ker_{\mathbb{Z}/r\mathbb{Z}}(C^T)$ for invertible lower-triangular $L$, plus a constructive signed SCDD box-injection bound and prime-modulus full-rank corollary).

`ec-dlp-h3` is specifically designed to **complement** (not duplicate) GB's two Lean files, closing the H3 gap that sits *between* them:

### 2.1 Layer 1: Tower Algebra & Class-Group Coprimality (Composing with `cm_split_and_gate_theorems.lean` & Table 11 H3)

| Layer | GB (`cm_split_and_gate_theorems.lean` / PARI scripts) | `ec-dlp-h3` (`H3Lean/ClassNumber.lean`) | Combined Effect |
| --- | --- | --- | --- |
| Curve & CM splitting | Universal $j = 0$ CM splitting, $\chi^2 - \chi + 1 \equiv 0 \pmod r$, order-6 BN254 automorphism quotient over $\mathbb{Z}[\omega]$ | Independent kernel proof of `isPrime_R_BN254`, `bn254_chi_identities`, `bn254_gcd_r_p6_minus_1`, `v86_tower_poly_match`, and `ZOmega.bn254_chi_eisenstein_hom` | Shared verified arithmetic base for the BN254 $(6, 2)$ tower over $\mathbb{Q}(\sqrt{-2})$. |
| Class-number clause of **H3** (`Cl(K)[r] = 0`) | **Left unproved in Table 11** ("class numbers coprime to $r$") | **Discharged in Lean** via `H3c_discharge_bn254_from_minkowski` ($h(K_h), h(K_f), h(K_g) < r \implies \mathrm{Cl}(K)[r] = 0$) | **Removes H3-c from Table 11's open hypotheses for BN254.** Guarantees that the $\chi$-isotypic class groups $\mathrm{Cl}(K_f)_\chi[r]$ and $\mathrm{Cl}(K_g)_\chi[r]$ are trivial when lifting relations mod $r$ into virtual logarithms and Schirokauer columns (`H-SM`). |

### 2.2 Layer 2: Dynamic Filtering to Static SGE Block Form (Composing Upstream of `stnfs_sge_rank_theorem.lean`, Theorem 12)

Notice the exact architectural seam between Algorithm 3 (§6.2) and Theorem 12 (§6.3):
- **GB Theorem 12** takes as input an *already assembled* static block-triangular matrix
  $$M = \begin{pmatrix} L & 0 \\ E & C \end{pmatrix} \in \mathbb{Z}^{(k+m)\times(k+m)}$$
  with lower-triangular $L$ having pivots coprime to $r$, and proves $\ker_{\mathbb{Z}/r\mathbb{Z}}(M^T) \cong \ker_{\mathbb{Z}/r\mathbb{Z}}(C^T)$ plus an SCDD full-rank certificate for small cores. As Botrel explicitly remarks on p. 25, Theorem 12 *"does not bound the production shrinkage ratios $N_l / U'$ or prove that large production cores are SCDD."*
- **`ec-dlp-h3` (`H3Lean/FilteringCore.lean`)** supplies the **upstream operational bridge** from the dynamic Algorithm 3 filtering loop to Theorem 12 and Proposition 13:
  1. **Dynamic execution soundness (`H3_filtering_pipeline_theorem`):** Certifies that arbitrary sequences of `SafePeel`, `GuardedMerge`, and `ExcessTrim` over $\mathbb{Z}[\omega]$ terminate in $\le R$ steps, conserve every observed column (`ZeroLossInv`, `n_lost_cols = 0`), and maintain a valid LIFO back-substitution stack.
  2. **Multi-step trim-free kernel preservation (`trimFree_trace_kernel_bijection`):** Proves that the entire `SafePeel` + `GuardedMerge` phase induces an exact bijection $\ker_{\mathbb{Z}/r\mathbb{Z}}(s_0) \cong \ker_{\mathbb{Z}/r\mathbb{Z}}(s_f)$ over $\mathbb{Z}/r\mathbb{Z}$ via `backSub`.
  3. **Exact Schur-complement full-rank equivalence (`TopoTriangular.schur_complement_trivial_kernel_iff`):** For the topologically triangulated output $\begin{pmatrix} L_{\mathrm{rec}} & B_{\mathrm{rec}} \\ E_{\mathrm{live}} & M_{\mathrm{live}} \end{pmatrix}$ (matching v86's timestamp ordering and the transposed form of GB Theorem 12(a)), proves
     $$\ker_{\mathbb{Z}/r\mathbb{Z}}\!\begin{pmatrix} L_{\mathrm{rec}} & B_{\mathrm{rec}} \\ E_{\mathrm{live}} & M_{\mathrm{live}} \end{pmatrix} = \{0\} \iff \ker_{\mathbb{Z}/r\mathbb{Z}}(M_{\mathrm{prod}}) = \{0\},$$
     connecting directly into GB's **H-R** ($\operatorname{rank}(M_{\mathrm{prod}}) = N_l$) and **Proposition 13** (Block Wiedemann shifted $\sigma$-basis extraction under H-R + H-X).
  4. **Formal isolation of the `ExcessTrim` / H-R seam (`excessTrim_can_enlarge_kernel`):** Proves via an explicit $\mathbb{Z}[\omega]$ mod $7$ witness that `ExcessTrim` preserves zero-column-loss (H3) yet *can strictly enlarge the kernel*, formally confirming Botrel's §6.1 observation that row trimming sits strictly inside the empirical **H-R** premise, never discharged by zero-column-loss or Theorem 12 alone.

### 2.3 Layer 3: Technical Recipe for Unified Lean Composition

Both GB's Lean files and `ec-dlp-h3` are **zero-dependency standalone Lean 4 libraries** (`v4.36` vs. `v4.35.0`). Once GB's two `.lean` files are obtained from his companion repository, composing them into a single unified Lake workspace requires only three lightweight glue steps:
1. **Align toolchain:** Bump `ec-dlp-h3/lean-toolchain` from `v4.35.0` to `v4.36.0` (no Mathlib migration issues since both repos are zero-dependency).
2. **Transpose/ring adapter:** Instantiate GB Theorem 12(a)'s integer block matrix $M$ with the image of `FilteringCore.TopoTriangular` under $\varphi_\chi : \mathbb{Z}[\omega] \to \mathbb{Z}/r\mathbb{Z}$ (applying `ZOmega.bn254_chi_eisenstein_hom` to transport unit pivots in $\mathbb{Z}[\omega]^\times$ to invertible pivots mod $r$).
3. **Combined BN254 certificate:** Bundle `H3c_discharge_bn254_from_minkowski` + `trimFree_trace_kernel_bijection` + `TopoTriangular.schur_complement_trivial_kernel_iff` + GB Theorem 12 + GB Theorem 14 into a single top-level BN254 verification file — leaving only the cleanly isolated empirical premises (**H1/H2**, **H3-a/b full-scale distribution**, **H-SM/H-R/H-X**, **H-ECM/H5**, **H4/H-FFT**).

---

## 3. Concrete Impact on CurveSmash BN254 Cost Ledgers (`v60`, `v86`, `v109`, `v112`)

Our percolation audit in [`H3Lean/PercolationAudit.lean`](../H3Lean/PercolationAudit.lean), [`v109-bug-repro/`](../v109-bug-repro/), [`v109-fixed-recalc/`](../v109-fixed-recalc/), and [`leaderboard_audit/`](../leaderboard_audit/) quantifies the impact of the `C < 100` cutoff bug across the headline BN254 submissions:

| Property | Botrel `v60` (`bc64932`) | `soispoke` `v86` (`e0f264b`) | `soispoke` `v109` (`32bc328`) | `soispoke` `v112` (`169feb0`) |
| --- | --- | --- | --- | --- |
| Smoothness bound $(B_f, B_g)$ | $(2^{64}, 2^{64})$ | $(2^{63.5}, 2^{63.5})$ | $(2^{63.5}, 2^{63.5})$ | $(2^{66}, 2^{66})$ |
| Claimed excess `exc` / `TEXC_REL` | `0.283` / `4.8e-5` | `0.0394` / `2e-6` | `0.0387` / `2e-6` | `0.0230` / `1.5e-6` |
| Claimed BN254 GT-DLP score | `79.7812` | `75.7259` | `75.5649` | `75.4613` |
| **H3-c (`Cl(K)[r] = 0`)** | **Discharged** | **Discharged** | **Discharged** | **Discharged** |
| **Corrected `EI`/`DZ` gate (`C*F < 100`)** | **FAIL** (`surp = 3.79e-4 ≤ 4.8e-4`, `crit = 0.3009`) | **FAIL** (`surp = 1.88e-6 ≤ 2e-5`, `crit = 0.1003`) | **FAIL** (`surp = 1.81e-6 ≤ 2e-5`, `crit = 0.1001`) | **FAIL** (`surp = 2.86e-6 ≤ 1.5e-5`, `crit = 0.0475`) |
| **Self-consistent fixed-`(lf, lg)` repair** | `exc → 0.3030`: **`79.9603` (`+0.1791 b`)** | `exc → 0.1147`: **`77.7315` (`+2.0056 b`)** | `exc → 0.1147`: **`77.6379` (`+2.0730 b`)** | `exc → 0.0523`: **`76.7778` (`+1.3165 b`)** |
| **Downstream Stage-4 coupling (`peel_h`)** | `G_HI_ONE_ON = False`: unretuned `two_logs` jumps `+0.163 b` | `G_HI_ONE_ON = True`: unretuned `two_logs` unchanged | `G_HI_ONE_ON = True`: unretuned `two_logs` unchanged | `G_HI_ONE_ON = True`: unretuned `two_logs` unchanged |

---

## 4. Constructive Composition with Nick Sullivan (`grittygrease/ecdlp.dev`, Papers I & II)

Our work and Sullivan's independent December 2026 analysis (`grittygrease/ecdlp.dev@5aa0db7f`) form complementary layers of the same BN254 STNFS audit:
1. **Algebraic closure (`H-SM`):** Sullivan's Paper II (§2.1 & `v115_pi/RANK-BRIDGE.md`) leaves trivial $\chi$-isotypic class-group $r$-torsion $\mathrm{Cl}(K_i)[r]_\chi = 0$ as an unproved hypothesis (`H-SM`). Our `H3Lean/ClassNumber.lean` (`H3c_discharge_bn254_from_minkowski`) formally discharges $\mathrm{Cl}(K_h)[r] = \mathrm{Cl}(K_f)[r] = \mathrm{Cl}(K_g)[r] = 0$ (leaving Al Aswad–Pierrot–Thomé's GSM evaluation-rank Assumption 21 strictly separate).
2. **Factorizing `EI` vs. midpoint `EK()`:** Our Quadrature Direction Theorem (`H3Lean/V112AuditAndBridges.lean::peelIter_le_of_binsDom`) proves across all 2,060 bins (`v85/v86`, `v109`, `v112`) that right-endpoint quadrature is strictly *more conservative* on $1-h^*$ than midpoint quadrature (`+8.24%`–`+10.06%` higher survival under midpoint), isolating the `C < 100` cutoff as the sole driver of the `6.67×`–`13.69×` survival collapse.
3. **Stratified Stage-3 vs. Stage-3→4 reconciliation:** Fixing Stage-3 `EI` alone yields Layer 1 model-internal lower bounds (`v112 D1`: `76.7039`, `v109 B1`: `77.6379`) that still retain `descent_bn254_v6.py:294`'s legacy `h = 0.4` below `54.4` bits (`793.88×` survival inflation, `9.21×` 2-core coverage gap, certified in `d1_vs_hardcoded_0p4_gap_cert`). Removing `h = 0.4` moves cleanly into Sullivan's Layer 2 supercritical models (`v115` `79.7990` = `95.4451` b complete `Ir`, diagnostic `79.9055`, bulk-sync `v109`/`v110` `80.8090`, incorporating `KNAP-6G/9G` early abort), bridged by `curvesmash_unit_bridge_tight` ($15.646 < \log_2(20{,}000/0.39) < 15.647$).
4. **Dual epistemic boundaries:** Our `finite_ladder_non_identifiable` (scale extrapolation obstruction from $U' \le 2^{28}$ to $2^{56.5}$) pairs directly with Sullivan's `reconstructlog_star_counterexample` (showing row-surplus alone does not preclude core-unanchored star collapse).

---

## 5. Completed Audits & Remaining Open Work

- **Completed in this repository:**
  - Compiled 21-page academic paper PDF (`Lab`): [`../paper/curvesmash_bn254_ei_audit.pdf`](../paper/curvesmash_bn254_ei_audit.pdf).
  - Four-module, 100-theorem zero-dependency Lean 4.35.0 suite: [`../H3Lean/`](../H3Lean/).
  - Deterministic paper-table & 2,060-bin dominance verifier (8/8 PASS): [`../scripts/reproduce_paper_tables.py`](../scripts/reproduce_paper_tables.py).
  - Exact offline reproductions, patched-model recalculations, and `stor_bound.py` $2^{64}$ B single-emitter RAM ceiling sweeps for `#1 v112` and `#2 v109`: [`../leader-v112/`](../leader-v112/), [`../v109-bug-repro/`](../v109-bug-repro/), [`../v109-fixed-recalc/`](../v109-fixed-recalc/).
  - Automated three-layer (L1/L2/L3) leader and batch regression auditor covering all 172 AI-validated submissions (37/37 unit tests OK): [`../leaderboard_audit/`](../leaderboard_audit/).
- **Remaining open research & formalization work:**
  1. **Genuine-relation full-scale H3-a/b:** Test genuinely sieved small-scale BN254 relations retaining the `[41, 53]`-bit middle-prime band and derive distributional tail bounds at cryptographic scale ($U' \approx 2^{56.5}$–$2^{59.2}$).
  2. **Unified Lean 4.36 workspace:** Link GB's `cm_split_and_gate_theorems.lean` and `stnfs_sge_rank_theorem.lean` per §2.3, and audit remaining Table 11 / `RANK-BRIDGE` empirical hypotheses (GSM Assumption 21, **H1/H2**, **H-R/H-X**, **H5/H5-W**, **H4**).
