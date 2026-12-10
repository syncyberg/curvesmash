/-
  H3Lean/V112AuditAndBridges.lean

  Zero-dependency, zero-custom-axiom Lean 4.35.0 extension of `H3Lean.PercolationAudit`:
    1. Bin-by-Bin Quadrature Dominance Theorem (`B_op_le_of_binsDom`, `G_op_le_of_binsDom`,
       `peelIter_le_of_binsDom`, `append_bins_peelIter_mono`): formally proves over ANY
       `ExpField R` that right-endpoint quadrature (`a_right ≤ a_mid` and `b_mid ≤ b_right`)
       is monotonically MORE conservative on 2-core survival `1 - h` than midpoint quadrature
       at every iteration `n`, isolating the `C < 100` initial-degree cutoff as the true driver
       of the 12x–13.4x survival collapse in Sullivan's midpoint `EK()` comparison.
    2. Exact 720-Bin `#1 bn254-c6-v112-gt` `EI` Audit (`bn254_v112_exact_720bin_EI_audit`):
       machine-checked refutation of the `C < 1e2` bug on the exact 720-bin table of the
       #1 CurveSmash leader `v112` (`lf = lg = 66.0`, `exc = 0.023`, `TEXC_REL = 1.5e-6`),
       with ZERO dominance or `sumB` gap hypotheses.
    3. Tight Unit-Bridge & Stratified Reconciliation Certificates interfacing directly with
       Sullivan (Dec 2026, `grittygrease/ecdlp.dev`):
         - `curvesmash_unit_bridge_tight`: `15.646 < log2(20,000 / 0.39) < 15.647` (1/1000-bit
           kernel certificate tightening Sullivan's 1/16-bit `[15.625, 15.6875]` bracket by 62.5x).
         - `d1_vs_hardcoded_0p4_gap_cert`: exact arithmetic certificates showing that even our
           `EI`-only `v112` repair `D1` (`1 - h = 7.558e-4`) retains a `> 793x` survival inflation
           and `> 9x` 2-core coverage gap against the legacy hardcoded `h = 0.4` constant.
         - `stratified_bn254_ledger_ordering`: strict monotonic ordering across all four
           reconciliation layers in both normalized CurveSmash units and complete scalar `Ir`.
-/

import H3Lean.PercolationAudit

namespace H3Lean.V112AuditAndBridges

open H3Lean.ClassNumber
open H3Lean.ClassNumber.LinOrdField
open H3Lean.PercolationAudit

/-! ## Local Ordered-Field Helpers -/

private theorem neg_le_neg {R : Type} [LinOrdField R] {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right (-a + -b) h
  have hL : a + (-a + -b) = -b := by rw [← add_assoc, add_neg_cancel, zero_add]
  have hR : b + (-a + -b) = -a := by rw [add_comm (-a), ← add_assoc, add_neg_cancel, zero_add]
  rwa [hL, hR] at h1

private theorem neg_lt_neg {R : Type} [LinOrdField R] {a b : R} (h : a < b) : -b < -a := by
  have h1 := add_lt_add_right (-a + -b) h
  have hL : a + (-a + -b) = -b := by rw [← add_assoc, add_neg_cancel, zero_add]
  have hR : b + (-a + -b) = -a := by rw [add_comm (-a), ← add_assoc, add_neg_cancel, zero_add]
  rwa [hL, hR] at h1

private theorem sub_le_sub_left {R : Type} [LinOrdField R] (a : R) {b c : R} (h : b ≤ c) :
    a - c ≤ a - b := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add_left _ _ a (neg_le_neg h)

private theorem sub_lt_sub_left {R : Type} [LinOrdField R] (a : R) {b c : R} (h : b < c) :
    a - c < a - b := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_lt_add_left a (neg_lt_neg h)

private theorem sub_le_sub {R : Type} [LinOrdField R] {a b c d : R}
    (h1 : a ≤ c) (h2 : d ≤ b) : a - b ≤ c - d := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add h1 (neg_le_neg h2)

private theorem sub_sub_self_eq {R : Type} [LinOrdField R] (a c : R) : a - (a - c) = c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]

private theorem div_mul_div_eq {R : Type} [LinOrdField R] (a b c d : R) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / c) * (b / d) = (a * b) / (c * d) := by
  have hcd : c * d ≠ 0 := by
    intro h0
    have h1 := congrArg (fun t => t * (1 / d)) h0
    rw [zero_mul, mul_assoc, mul_inv_cancel d hd, mul_one] at h1
    exact hc h1
  have hmul : (c * d) * ((a / c) * (b / d)) = a * b := by
    rw [div_eq_mul_inv a c, div_eq_mul_inv b d]
    have hre : (c * d) * (a * (1 / c) * (b * (1 / d))) =
        (c * (1 / c)) * (d * (1 / d)) * (a * b) := by ac_rfl
    rw [hre, mul_inv_cancel c hc, mul_inv_cancel d hd, one_mul, one_mul]
  have h2 := congrArg (fun t => t * (1 / (c * d))) hmul
  rw [mul_comm (c * d), mul_assoc, mul_inv_cancel (c * d) hcd, mul_one, ← div_eq_mul_inv] at h2
  exact h2

private theorem div_powR_eq {R : Type} [LinOrdField R] (a b : R) (hb : b ≠ 0) (n : Nat) :
    powR (a / b) n = powR a n / powR b n := by
  induction n with
  | zero =>
    show (1 : R) = 1 / 1
    have h1 := mul_inv_cancel (1 : R) (ne_of_lt zero_lt_one).symm
    rw [one_mul] at h1
    exact h1.symm
  | succ k ih =>
    have hbn : powR b k ≠ 0 := by
      clear ih
      induction k with
      | zero => exact (ne_of_lt zero_lt_one).symm
      | succ j ihk =>
        intro h0
        have h1 := congrArg (fun t => t * (1 / b)) h0
        rw [zero_mul, powR, mul_assoc, mul_inv_cancel b hb, mul_one] at h1
        exact ihk h1
    rw [powR, powR, powR, ih, div_mul_div_eq _ _ _ _ hbn hb]

private theorem ofNat_sub_eq {R : Type} [LinOrdField R] {m n : Nat} (h : n ≤ m) :
    (ofNat (m - n) : R) = ofNat m - ofNat n := by
  have heq : m - n + n = m := Nat.sub_add_cancel h
  have hR : (ofNat (m - n) : R) + ofNat n = ofNat m := by
    rw [← ofNat_add, heq]
  have h2 := congrArg (fun t => t + -ofNat n) hR
  rw [add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at h2
  exact h2

private theorem sumB_append {R : Type} [ExpField R] (E1 E2 : List (Bin R)) :
    sumB (E1 ++ E2) = sumB E1 + sumB E2 := by
  induction E1 with
  | nil => simp [sumB, zero_add]
  | cons x xs ih => show x.b + sumB (xs ++ E2) = x.b + sumB xs + sumB E2; rw [ih, add_assoc]

private theorem sumB_filter_le {R : Type} [ExpField R] (E : List (Bin R)) (keep : Bin R → Bool)
    (hE : BinsNonneg E) : sumB (E.filter keep) ≤ sumB E := by
  induction E with
  | nil => exact le_refl 0
  | cons x xs ih =>
    have hx := hE x (List.Mem.head _)
    have hxs : BinsNonneg xs := fun y hy => hE y (List.Mem.tail _ hy)
    cases hk : keep x with
    | true =>
      simp only [List.filter_cons, hk, ↓reduceIte]
      show x.b + sumB (xs.filter keep) ≤ x.b + sumB xs
      exact add_le_add_left _ _ x.b (ih hxs)
    | false =>
      simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte]
      show sumB (xs.filter keep) ≤ x.b + sumB xs
      simpa [zero_add] using add_le_add hx.2 (ih hxs)

private theorem filter_nil_of_all_false {α : Type} (l : List α) (p : α → Bool)
    (h : ∀ x ∈ l, p x = false) : l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.Mem.head _)
    simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun y hy => h y (List.Mem.tail _ hy))

private theorem mem_rangeBins_iff {R : Type} (f : Nat → Bin R) :
    ∀ (lo n : Nat) (x : Bin R), x ∈ rangeBins f lo n ↔ ∃ i, i < n ∧ x = f (lo + i)
  | _, 0, _ => ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => by omega⟩
  | lo, n + 1, x => by
    simp only [rangeBins, List.mem_cons]
    constructor
    · rintro (rfl | hmem)
      · exact ⟨0, by omega, by simp⟩
      · rcases (mem_rangeBins_iff f (lo + 1) n x).mp hmem with ⟨i, hi, rfl⟩
        exact ⟨i + 1, by omega, by congr 1; omega⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => left; simp
      | succ i' =>
        right
        exact (mem_rangeBins_iff f (lo + 1) n _).mpr ⟨i', by omega, by congr 1; omega⟩

private theorem exp_nat_mul_ln2 {R : Type} [ExpField R] {ln2 : R} (h2 : ExpField.exp ln2 = ofNat 2)
    (q : Nat) : ExpField.exp (ofNat q * ln2) = ofNat (2 ^ q) := by
  rw [← ExpField.exp_powR, h2, ofNat_pow]

private theorem exp_neg_nat_mul_ln2 {R : Type} [ExpField R] {ln2 : R} (h2 : ExpField.exp ln2 = ofNat 2)
    (q : Nat) : ExpField.exp (-(ofNat q * ln2)) = (1 : R) / ofNat (2 ^ q) := by
  rw [ExpField.exp_neg, exp_nat_mul_ln2 h2 q]

/-! ## Section 1: Bin-by-Bin Quadrature Dominance Theorem (Right-Endpoint vs. Midpoint) -/

/-- Pairwise bin-dominance relation `BinsDom E_lo E_hi`:
    `E_lo` and `E_hi` have equal length and at every bin index satisfy
    `0 ≤ b_lo ≤ b_hi` and `0 ≤ a_hi ≤ a_lo`.
    In BN254 `EI`/`EK`, `E_lo` represents midpoint quadrature and `E_hi` represents
    right-endpoint quadrature (where `a_right < a_mid` and `b_mid < b_right` across
    all 670 bins of `v85`/`v86`/`v109` and all 720 bins of `v112`). -/
inductive BinsDom {R : Type} [LinOrdField R] : List (Bin R) → List (Bin R) → Prop where
  | nil : BinsDom [] []
  | cons {x y : Bin R} {xs ys : List (Bin R)}
      (ha_nn : (0 : R) ≤ y.a) (ha_le : y.a ≤ x.a)
      (hb_nn : (0 : R) ≤ x.b) (hb_le : x.b ≤ y.b)
      (hrest : BinsDom xs ys) : BinsDom (x :: xs) (y :: ys)

theorem binsNonneg_left_of_binsDom {R : Type} [ExpField R] {E_lo E_hi : List (Bin R)}
    (h : BinsDom E_lo E_hi) : BinsNonneg E_lo := by
  induction h with
  | nil => intro _ hm; cases hm
  | cons ha_nn ha_le hb_nn _ _ ih =>
    intro z hm
    cases hm with
    | head => exact ⟨le_trans _ _ _ ha_nn ha_le, hb_nn⟩
    | tail _ hm' => exact ih z hm'

theorem binsNonneg_right_of_binsDom {R : Type} [ExpField R] {E_lo E_hi : List (Bin R)}
    (h : BinsDom E_lo E_hi) : BinsNonneg E_hi := by
  induction h with
  | nil => intro _ hm; cases hm
  | cons ha_nn _ hb_nn hb_le _ ih =>
    intro z hm
    cases hm with
    | head => exact ⟨ha_nn, le_trans _ _ _ hb_nn hb_le⟩
    | tail _ hm' => exact ih z hm'

/-- Pointwise dominance of the exponent sum `B_op`: if `BinsDom E_lo E_hi`, then
    `B_op E_lo exc h ≤ B_op E_hi exc h` for all `exc ≥ 0` and `h ≤ 1`. -/
theorem B_op_le_of_binsDom {R : Type} [ExpField R] {E_lo E_hi : List (Bin R)}
    (hdom : BinsDom E_lo E_hi) {exc h : R} (hexc : (0 : R) ≤ exc) (hh : h ≤ 1) :
    B_op E_lo exc h ≤ B_op E_hi exc h := by
  have h1mh : (0 : R) ≤ 1 - h := by
    have := sub_le_sub_left 1 hh; rwa [sub_self] at this
  have hg_nn : (0 : R) ≤ exc * (1 - h) := mul_nonneg _ _ hexc h1mh
  induction hdom with
  | nil => exact le_refl 0
  | @cons x y xs ys ha_nn ha_le hb_nn hb_le _ ih =>
    rw [B_op_cons, B_op_cons]
    have hmul_a : y.a * (exc * (1 - h)) ≤ x.a * (exc * (1 - h)) := mul_le_mul_of_nonneg_right ha_le hg_nn
    have hexp_le : ExpField.exp (-(x.a * exc * (1 - h))) ≤ ExpField.exp (-(y.a * exc * (1 - h))) := by
      rw [mul_assoc x.a exc (1 - h), mul_assoc y.a exc (1 - h)]
      exact ExpField.exp_mono (neg_le_neg hmul_a)
    have hterm : x.b * ExpField.exp (-(x.a * exc * (1 - h))) ≤ y.b * ExpField.exp (-(y.a * exc * (1 - h))) :=
      mul_le_mul hb_le hexp_le (ExpField.exp_nonneg _) (le_trans _ _ _ hb_nn hb_le)
    exact add_le_add hterm ih

/-- Pointwise dominance of the density-evolution operator `G_op`. -/
theorem G_op_le_of_binsDom {R : Type} [ExpField R] {E_lo E_hi : List (Bin R)}
    (hdom : BinsDom E_lo E_hi) {exc h : R} (hexc : (0 : R) ≤ exc) (hh : h ≤ 1) :
    G_op E_lo exc h ≤ G_op E_hi exc h :=
  one_sub_exp_neg_mono (B_op_le_of_binsDom hdom hexc hh)

/-- **Quadrature Direction Theorem (`peelIter_le_of_binsDom`):**
    Under pairwise bin dominance (`a_hi ≤ a_lo` and `b_lo ≤ b_hi`), EVERY peeling iterate satisfies
    `peelIter E_lo exc n ≤ peelIter E_hi exc n` (equivalently `1 - h_hi ≤ 1 - h_lo`).
    Applied to BN254 `EI` vs. midpoint `EK()`, this formally proves that right-endpoint quadrature
    shifts `h` upward (making survival `1 - h` strictly MORE conservative, not optimistic). -/
theorem peelIter_le_of_binsDom {R : Type} [ExpField R] {E_lo E_hi : List (Bin R)}
    (hdom : BinsDom E_lo E_hi) {exc : R} (hexc : (0 : R) ≤ exc) :
    ∀ n : Nat, peelIter E_lo exc n ≤ peelIter E_hi exc n :=
  peelIter_le_of_B_le (binsNonneg_left_of_binsDom hdom) (binsNonneg_right_of_binsDom hdom)
    hexc (fun _ hh => B_op_le_of_binsDom hdom hexc hh)

/-- Extending the bin table with additional nonnegative bins (e.g., lowering the bin floor
    from 30 bits down to 20 bits) monotonically raises every peeling iterate. -/
theorem append_bins_peelIter_mono {R : Type} [ExpField R] {E E_extra : List (Bin R)}
    (hE : BinsNonneg E) (hEx : BinsNonneg E_extra) {exc : R} (hexc : (0 : R) ≤ exc) :
    ∀ n : Nat, peelIter E exc n ≤ peelIter (E ++ E_extra) exc n := by
  have hApp : BinsNonneg (E ++ E_extra) := fun z hz =>
    match List.mem_append.mp hz with
    | Or.inl h1 => hE z h1
    | Or.inr h2 => hEx z h2
  apply peelIter_le_of_B_le hE hApp hexc
  intro h _
  rw [B_op_append]
  simpa [add_zero] using add_le_add_left _ _ (B_op E exc h) (B_op_nonneg hEx exc h)

/-! ## Section 2: Exact 720-Bin `#1 bn254-c6-v112-gt` `EI` Formal Refutation -/

/-- Exact 256th power via one additional squaring on top of `pow128Nat`. -/
def pow256Nat (x : Nat) : Nat :=
  let a := pow128Nat x
  a * a

theorem pow256Nat_eq (x : Nat) : pow256Nat x = x ^ 256 := by
  unfold pow256Nat
  rw [pow128Nat_eq, ← Nat.pow_add]

/-- Exact 720-bin constructor matching `v112` `model_bn254_v6.py:799-800`
    (`360` bins on `f`-side + `360` bins on `g`-side over `[30.0, 66.0]` in `0.1`-bit steps). -/
def v112_EI_bins_exact {R : Type} [ExpField R] (O ln2 : R) (lnF kf kg : Nat → R) : List (Bin R) :=
  rangeBins (v86_EI_bin O ln2 lnF kf) 0 360 ++ rangeBins (v86_EI_bin O ln2 lnF kg) 0 360

/-- 101-point certified Dickman `κ_ρ` lower-bound tables (scaled by `1000`, `k_hi = k_lo + 1`)
    on the `0.2`-bit grid `F_k = 46.0 + 0.2*k` (`k = 0..100`) for `v112`
    (`lf = lg = 66.0`, `nf = 362.3047`, `ng = 459.4895`, verified to 60 digits in
    `scripts/reproduce_paper_tables.py`). -/
def kfLoTab_v112 : List Nat :=
  [ 7065, 7124, 7182, 7242, 7301, 7362, 7422, 7484, 7545, 7607,
    7670, 7733, 7797, 7861, 7926, 7991, 8057, 8123, 8190, 8257,
    8325, 8393, 8462, 8532, 8602, 8672, 8743, 8815, 8887, 8960,
    9033, 9107, 9182, 9257, 9333, 9409, 9486, 9563, 9641, 9720,
    9799, 9879, 9960, 10041, 10123, 10206, 10289, 10373, 10457, 10542,
    10628, 10714, 10801, 10889, 10978, 11067, 11157, 11247, 11339, 11431,
    11523, 11617, 11711, 11806, 11901, 11998, 12095, 12193, 12291, 12391,
    12491, 12592, 12694, 12796, 12899, 13004, 13108, 13214, 13321, 13428,
    13536, 13645, 13755, 13866, 13977, 14090, 14203, 14317, 14432, 14548,
    14665, 14783, 14901, 15021, 15141, 15263, 15385, 15508, 15632, 15757,
    15883 ]

def kgLoTab_v112 : List Nat :=
  [ 8892, 8975, 9059, 9143, 9229, 9315, 9402, 9489, 9578, 9667,
    9757, 9848, 9939, 10032, 10125, 10220, 10315, 10411, 10507, 10605,
    10704, 10803, 10904, 11005, 11107, 11210, 11314, 11419, 11525, 11632,
    11740, 11849, 11959, 12070, 12182, 12294, 12408, 12523, 12639, 12756,
    12874, 12993, 13114, 13235, 13357, 13481, 13606, 13731, 13858, 13986,
    14115, 14246, 14377, 14510, 14644, 14779, 14915, 15053, 15192, 15332,
    15473, 15616, 15759, 15904, 16051, 16199, 16348, 16498, 16650, 16803,
    16958, 17114, 17271, 17430, 17590, 17751, 17914, 18079, 18245, 18412,
    18581, 18752, 18924, 19097, 19272, 19449, 19627, 19807, 19988, 20171,
    20356, 20542, 20730, 20920, 21111, 21304, 21499, 21696, 21894, 22094,
    22296 ]

/-- 100 endpoint-derived `0.2`-bit super-bands `(af_hi, bf_lo_1e5, ag_hi, bg_lo_1e5)` on
    `[46.0, 66.0]`, certified purely inside Lean from `kfLoTab_v112`, `kgLoTab_v112`,
    `O ≤ 58932/1000`, and `ln 2 < 696/1000`. -/
def epBandsNat_v112 : List (Nat × Nat × Nat × Nat) :=
  [ (315826, 3058, 397875, 3849), (275757, 3070, 347816, 3868),
    (241131, 3082, 304418, 3887), (211075, 3094, 266806, 3907),
    (185032, 3106, 234111, 3927), (164518, 3119, 208401, 3947),
    (143676, 3131, 182162, 3967), (125609, 3144, 159450, 3986),
    (109960, 3156, 139734, 4007), ( 96386, 3169, 122609, 4027),
    ( 85706, 3182, 109143, 4048), ( 74842, 3195,  95400, 4069),
    ( 65435, 3208,  83504, 4090), ( 57286, 3221,  73177, 4111),
    ( 50210, 3235,  64214, 4132), ( 44648, 3248,  57159, 4154),
    ( 38986, 3261,  49965, 4176), ( 34087, 3275,  43729, 4197),
    ( 29839, 3289,  38323, 4219), ( 26154, 3302,  33627, 4242),
    ( 23255, 3316,  29932, 4264), ( 20307, 3330,  26166, 4286),
    ( 17755, 3344,  22901, 4309), ( 15543, 3359,  20069, 4332),
    ( 13622, 3373,  17609, 4355), ( 12113, 3387,  15674, 4378),
    ( 10577, 3401,  13701, 4402), (  9247, 3416,  11992, 4425),
    (  8095, 3431,  10509, 4449), (  7095, 3446,   9221, 4473),
    (  6309, 3460,   8208, 4498), (  5509, 3475,   7175, 4522),
    (  4816, 3491,   6280, 4547), (  4216, 3506,   5503, 4571),
    (  3695, 3521,   4828, 4596), (  3286, 3537,   4298, 4621),
    (  2869, 3552,   3757, 4647), (  2508, 3568,   3288, 4672),
    (  2196, 3584,   2881, 4698), (  1925, 3600,   2528, 4724),
    (  1711, 3615,   2250, 4750), (  1494, 3631,   1967, 4776),
    (  1306, 3648,   1722, 4803), (  1144, 3664,   1509, 4830),
    (  1002, 3681,   1324, 4857), (   891, 3697,   1179, 4884),
    (   778, 3714,   1030, 4911), (   681, 3731,    902, 4939),
    (   596, 3748,    790, 4967), (   522, 3765,    693, 4995),
    (   464, 3782,    617, 5023), (   405, 3799,    540, 5051),
    (   355, 3816,    472, 5080), (   310, 3834,    414, 5109),
    (   272, 3851,    363, 5138), (   242, 3869,    323, 5167),
    (   211, 3887,    283, 5196), (   185, 3905,    247, 5226),
    (   162, 3923,    217, 5256), (   142, 3941,    190, 5286),
    (   126, 3959,    170, 5317), (   110, 3978,    148, 5347),
    (    96, 3996,    130, 5378), (    84, 4015,    114, 5409),
    (    74, 4034,    100, 5441), (    66, 4053,     89, 5472),
    (    58, 4072,     78, 5504), (    50, 4091,     68, 5536),
    (    44, 4110,     60, 5568), (    39, 4130,     53, 5601),
    (    35, 4149,     47, 5633), (    30, 4169,     41, 5666),
    (    27, 4189,     36, 5700), (    23, 4209,     32, 5733),
    (    20, 4229,     28, 5767), (    18, 4249,     25, 5800),
    (    16, 4269,     22, 5835), (    14, 4290,     19, 5869),
    (    12, 4311,     17, 5904), (    11, 4331,     15, 5939),
    (    10, 4352,     13, 5974), (     9, 4373,     12, 6010),
    (     8, 4394,     10, 6046), (     7, 4415,      9, 6081),
    (     6, 4437,      8, 6118), (     5, 4458,      7, 6154),
    (     5, 4480,      6, 6191), (     4, 4502,      6, 6228),
    (     4, 4524,      5, 6265), (     3, 4546,      4, 6303),
    (     3, 4568,      4, 6341), (     3, 4590,      4, 6379),
    (     2, 4613,      3, 6417), (     2, 4636,      3, 6456),
    (     2, 4658,      3, 6495), (     2, 4681,      2, 6534),
    (     2, 4704,      2, 6574), (     1, 4728,      2, 6614),
    (     1, 4751,      2, 6654), (     1, 4774,      2, 6695) ]

def ep200BinsNat_v112 : List (Nat × Nat) :=
  epBandsNat_v112.flatMap fun (af, bf, ag, bg) => [(af, bf), (ag, bg)]

def ep200StaircaseNat_v112 : List (Nat × Nat × Nat) :=
  [ (   1,   14, 2681), (  14,   97, 4624), (  97,  347, 5917),
    ( 347,  757, 6716), ( 757, 1196, 7186), (1196, 1555, 7456),
    (1555, 1802, 7608), (1802, 1957, 7693), (1957, 2000, 7740) ]

def sumCertNum_v112 (d : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: rest =>
    let D := 16000 * d
    (if 23 * p.1 ≤ D then p.2 * pow16Nat (D - 23 * p.1) else 0) + sumCertNum_v112 d rest

def checkEpBandNat_v112 (k : Nat) : Bool :=
  let (af, bf, ag, bg) := epBandsNat_v112.getD k (0, 0, 0, 0)
  let kf_lo := kfLoTab_v112.getD k 0
  let kf_hi := kfLoTab_v112.getD (k + 1) 0 + 1
  let kg_lo := kgLoTab_v112.getD k 0
  let kg_hi := kgLoTab_v112.getD (k + 1) 0 + 1
  let Rk10 := 462 + 2 * k
  let D2 : Nat := 2000000
  let D2_16 := pow16Nat D2
  let ok_b := decide (bf * Rk10 ≤ kf_lo * 200) && decide (bg * Rk10 ≤ kg_lo * 200)
  if 200 * k ≤ 12832 then
    let num := 12832 - 200 * k
    let q := num / 1000
    let r := num % 1000
    let dr16 := pow16Nat (D2 - 87 * r)
    ok_b &&
      decide (2 ^ q * D2_16 * 6 * kf_hi ≤ af * 1000 * dr16) &&
      decide (2 ^ q * D2_16 * 6 * kg_hi ≤ ag * 1000 * dr16)
  else
    let negNum := 200 * k - 12832
    let qAbs := (negNum + 999) / 1000
    let r := 1000 * qAbs - negNum
    let dr16 := pow16Nat (D2 - 87 * r)
    ok_b &&
      decide (D2_16 * 6 * kf_hi ≤ af * 1000 * 2 ^ qAbs * dr16) &&
      decide (D2_16 * 6 * kg_hi ≤ ag * 1000 * 2 ^ qAbs * dr16)

def checkEp200StepNat_v112 (d_cur d_next B_1000 : Nat) : Bool :=
  let D := 16000 * d_cur
  decide (B_1000 * 100 * pow16Nat D ≤ sumCertNum_v112 d_cur ep200BinsNat_v112) &&
  decide (d_next * pow256Nat 256000 ≤ pow256Nat (256000 + B_1000))

def checkDroppedBandF_v112 (k : Nat) : Bool :=
  let d10k := 127319 - 2000 * k
  let q := d10k / 10000
  let r := d10k % 10000
  let D8 : Nat := 80000000
  let p8 := pow8Nat (D8 + 691 * r)
  let rhs := 100000000 * pow8Nat D8
  decide (rhs ≤ 2 ^ q * p8 * 6 * kfLoTab_v112.getD k 0 * 23)

def checkDroppedBandG_v112 (k : Nat) : Bool :=
  let d10k := 127319 - 2000 * k
  let q := d10k / 10000
  let r := d10k % 10000
  let D8 : Nat := 80000000
  let p8 := pow8Nat (D8 + 691 * r)
  let rhs := 100000000 * pow8Nat D8
  decide (rhs ≤ 2 ^ q * p8 * 6 * kgLoTab_v112.getD k 0 * 23)

def keptBugCeil1e6_v112 : Nat :=
  let uf := (List.range 67).foldl (fun acc j =>
    let k := 33 + j
    let num := (kfLoTab_v112.getD (k + 1) 0 + 1) * 2000
    let den := 460 + 2 * k
    acc + (num + den - 1) / den) 0
  let ug := (List.range 66).foldl (fun acc j =>
    let k := 34 + j
    let num := (kgLoTab_v112.getD (k + 1) 0 + 1) * 2000
    let den := 460 + 2 * k
    acc + (num + den - 1) / den) 0
  uf + ug

/-- Pure zero-axiom kernel certificates for the exact 720-bin `v112` audit. -/
theorem ep200_dominance_v112_cert : (List.range 100).all checkEpBandNat_v112 = true := by decide
set_option maxRecDepth 2000 in
theorem ep200_staircase_v112_cert :
    ep200StaircaseNat_v112.all (fun t => checkEp200StepNat_v112 t.1 t.2.1 t.2.2) = true := by decide
theorem dropped_bins_v112_cert :
    (List.range 33).all checkDroppedBandF_v112 = true ∧
    (List.range 34).all checkDroppedBandG_v112 = true ∧
    100 * 1000 ≤ 2 ^ 12 * 6 * 23 := by decide
theorem kept_bins_sumB_v112_cert : keptBugCeil1e6_v112 ≤ 6550000 := by decide
theorem buggy_655_cert : pow128Nat 12800 < 1000 * pow128Nat (12800 - 655) := by decide

/-- Soundness of `sumCertNum_v112` at `exc = 23 / 1000`. -/
private theorem sumCertNum_v112_sound {R : Type} [ExpField R] (d : Nat) (hd : 0 < d)
    (bins : List (Nat × Nat)) :
    let exc : R := ofNat 23 / ofNat 1000
    let h : R := 1 - 1 / ofNat d
    let D : Nat := 16000 * d
    (ofNat (sumCertNum_v112 d bins) : R) / (ofNat 100000 * ofNat (pow16Nat D)) ≤
      B_op (bins.map natPairToBin) exc h := by
  intro exc h D
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hD_posR : (0 : R) < ofNat D := ofNat_pos hD_pos
  have hD_ne : (ofNat D : R) ≠ 0 := (ne_of_lt hD_posR).symm
  have h1e5_posR : (0 : R) < ofNat 100000 := ofNat_pos (by decide)
  have h1e5_ne : (ofNat 100000 : R) ≠ 0 := (ne_of_lt h1e5_posR).symm
  have hD16_posR : (0 : R) < ofNat (pow16Nat D) := by
    rw [pow16Nat_eq, ofNat_pow]; exact powR_pos hD_posR 16
  have h1subh : (1 : R) - h = 1 / ofNat d := by
    dsimp only [h]
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
  induction bins with
  | nil =>
    show (ofNat 0 : R) / (ofNat 100000 * ofNat (pow16Nat D)) ≤ 0
    rw [ofNat, div_eq_mul_inv, zero_mul]
    exact le_refl 0
  | cons p rest ih =>
    have hfold : sumCertNum_v112 d (p :: rest) =
        (if 23 * p.1 ≤ D then p.2 * pow16Nat (D - 23 * p.1) else 0) + sumCertNum_v112 d rest := rfl
    rw [hfold, List.map_cons, B_op_cons, ofNat_add,
        div_eq_mul_inv _ (ofNat 100000 * ofNat (pow16Nat D)), right_distrib,
        ← div_eq_mul_inv, ← div_eq_mul_inv]
    apply add_le_add _ ih
    by_cases hle : 23 * p.1 ≤ D
    · simp only [hle, ↓reduceIte]
      have h16_ne : (ofNat 16 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h1k_pos : (0 : R) < ofNat 1000 := ofNat_pos (by decide)
      have h1k_ne : (ofNat 1000 : R) ≠ 0 := (ne_of_lt h1k_pos).symm
      have hd_posR : (0 : R) < ofNat d := ofNat_pos hd
      have hd_ne : (ofNat d : R) ≠ 0 := (ne_of_lt hd_posR).symm
      have hterm_eq : (ofNat (p.2 * pow16Nat (D - 23 * p.1)) : R) / (ofNat 100000 * ofNat (pow16Nat D)) =
          (ofNat p.2 / ofNat 100000) * powR (1 - (ofNat p.1 * exc * (1 - h)) / ofNat 16) 16 := by
        rw [ofNat_mul, ← div_mul_div_eq _ _ _ _ h1e5_ne (ne_of_lt hD16_posR).symm]
        congr 1
        rw [pow16Nat_eq, pow16Nat_eq, ofNat_pow, ofNat_pow, ← div_powR_eq _ _ hD_ne 16]
        congr 1
        rw [ofNat_sub_eq hle, div_eq_mul_inv, sub_mul, mul_inv_cancel _ hD_ne, ← div_eq_mul_inv]
        congr 1
        rw [h1subh]
        dsimp only [exc]
        have hD_eq : (ofNat D : R) = ofNat 1000 * ofNat d * ofNat 16 := by
          dsimp only [D]
          rw [← ofNat_mul, ← ofNat_mul]
          have : 16000 * d = 1000 * d * 16 := by omega
          rw [this]
        rw [ofNat_mul, hD_eq, div_eq_mul_inv (ofNat 23), div_eq_mul_inv _ (ofNat 16),
            div_eq_mul_inv _ (ofNat 1000 * ofNat d * ofNat 16)]
        have hinv_prod : (1 : R) / (ofNat 1000 * ofNat d * ofNat 16) =
            (1 / ofNat 1000) * (1 / ofNat d) * (1 / ofNat 16) := by
          have h1 := div_mul_div_eq (1 : R) 1 (ofNat 1000) (ofNat d) h1k_ne hd_ne
          have h2 := div_mul_div_eq (1 : R) 1 (ofNat 1000 * ofNat d) (ofNat 16)
            (ne_of_lt (mul_pos h1k_pos hd_posR)).symm h16_ne
          rw [one_mul] at h1 h2
          rw [← h2, ← h1]
        rw [hinv_prod]; ac_rfl
      rw [hterm_eq]
      show (ofNat p.2 / ofNat 100000) * powR (1 - (ofNat p.1 * exc * (1 - h)) / ofNat 16) 16 ≤
        (ofNat p.2 / ofNat 100000) * ExpField.exp (-(ofNat p.1 * exc * (1 - h)))
      have hb_nn : (0 : R) ≤ ofNat p.2 / ofNat 100000 := by
        rw [div_eq_mul_inv]; exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos h1e5_posR))
      apply mul_le_mul_of_nonneg_left _ hb_nn
      apply ExpField.exp_neg_ge_pow (by decide : 0 < 16)
      have h1kd_pos : (0 : R) < ofNat 1000 * ofNat d := mul_pos h1k_pos hd_posR
      have h1kd_ne : (ofNat 1000 * ofNat d : R) ≠ 0 := (ne_of_lt h1kd_pos).symm
      have hmul_le := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (R := R) hle) (le_of_lt (inv_pos h1kd_pos))
      have hLHS : (ofNat (23 * p.1) : R) * (1 / (ofNat 1000 * ofNat d)) = ofNat p.1 * exc * (1 - h) := by
        rw [ofNat_mul, h1subh]; dsimp only [exc]; rw [div_eq_mul_inv (ofNat 23)]
        have hinv : (1 : R) / (ofNat 1000 * ofNat d) = (1 / ofNat 1000) * (1 / ofNat d) := by
          have := div_mul_div_eq (1 : R) 1 (ofNat 1000) (ofNat d) h1k_ne hd_ne
          simpa [one_mul] using this.symm
        rw [hinv]; ac_rfl
      have hRHS : (ofNat D : R) * (1 / (ofNat 1000 * ofNat d)) = ofNat 16 := by
        have hDeq : (ofNat D : R) = ofNat 16 * (ofNat 1000 * ofNat d) := by
          dsimp only [D]; rw [← ofNat_mul, ← ofNat_mul]
          have : 16000 * d = 16 * (1000 * d) := by omega
          rw [this]
        rw [hDeq, mul_assoc, mul_inv_cancel _ h1kd_ne, mul_one]
      rwa [hLHS, hRHS] at hmul_le
    · simp only [hle, ↓reduceIte]
      show (ofNat 0 : R) / (ofNat 100000 * ofNat (pow16Nat D)) ≤
        (ofNat p.2 / ofNat 100000) * ExpField.exp (-(ofNat p.1 * exc * (1 - h)))
      rw [ofNat, div_eq_mul_inv, zero_mul]
      have hb_nn : (0 : R) ≤ ofNat p.2 / ofNat 100000 := by
        rw [div_eq_mul_inv]; exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos h1e5_posR))
      exact mul_nonneg _ _ hb_nn (ExpField.exp_nonneg _)

/-- **END-TO-END EXACT 720-BIN `#1 bn254-c6-v112-gt` `EI` AUDIT (`lf = lg = 66.0`, `exc = 0.023`):**
    Takes explicit mathematical hypotheses (`ExpField R`, `exp ln2 = 2`, `O ∈ [58.9319, 58.9320]`,
    `exp (lnF S) = (301 + S)/(300 + S)`, monotonicity + `≥ 1` + the 101-point Dickman `κ_ρ` grid
    bounds `kfLoTab_v112`/`kgLoTab_v112`, and any `C < 100` filter `keep`) and proves with ZERO
    `hdom` or `hsum_bug` gap:
      1. Corrected 720-bin `EI` fails `v112`'s `10 * TEXC_REL = 1.5e-5` non-stalling gate
         (`1999/2000 ≤ h_true` and `surplus_u < 1.5e-5`) for EVERY iterate and EVERY fixed point.
      2. Buggy `C < 100` filtered 720-bin `EI` strictly diverges (`h_bug < 999/1000` and
         `2 * (1 - h_true) < 1 - h_bug`) for EVERY iterate `n ≥ 1` and EVERY fixed point `h_bug ≤ 1`. -/
theorem bn254_v112_exact_720bin_EI_audit {R : Type} [ExpField R]
    (O ln2 : R) (lnF kf kg : Nat → R) (keep : Bin R → Bool)
    (hln2 : ExpField.exp ln2 = ofNat 2)
    (hO_lo : ofNat 589319 / ofNat 10000 ≤ O)
    (hO_hi : O ≤ ofNat 58932 / ofNat 1000)
    (hlnF : ∀ S : Nat, S < 360 → ExpField.exp (lnF S) = ofNat (301 + S) / ofNat (300 + S))
    (hkf_ge1 : ∀ S : Nat, (1 : R) ≤ kf S)
    (hkg_ge1 : ∀ S : Nat, (1 : R) ≤ kg S)
    (hkf_mono : ∀ S1 S2 : Nat, S1 ≤ S2 → kf S1 ≤ kf S2)
    (hkg_mono : ∀ S1 S2 : Nat, S1 ≤ S2 → kg S1 ≤ kg S2)
    (hkf_lo_grid : ∀ k : Nat, k < 100 → ofNat (kfLoTab_v112.getD k 0) / ofNat 1000 ≤ kf (160 + 2 * k))
    (hkf_hi_grid : ∀ k : Nat, k < 100 → kf (161 + 2 * k) ≤ ofNat (kfLoTab_v112.getD (k + 1) 0 + 1) / ofNat 1000)
    (hkg_lo_grid : ∀ k : Nat, k < 100 → ofNat (kgLoTab_v112.getD k 0) / ofNat 1000 ≤ kg (160 + 2 * k))
    (hkg_hi_grid : ∀ k : Nat, k < 100 → kg (161 + 2 * k) ≤ ofNat (kgLoTab_v112.getD (k + 1) 0 + 1) / ofNat 1000)
    (hkeep : ∀ bin : Bin R, keep bin = true → bin.a * (ofNat 23 / ofNat 1000) < ofNat 100) :
    let E_exact := v112_EI_bins_exact O ln2 lnF kf kg
    let E_bug := E_exact.filter keep
    let exc : R := ofNat 23 / ofNat 1000
    let texc_rel : R := ofNat 3 / ofNat 2000000
    (∀ n : Nat, ofNat 1999 / ofNat 2000 ≤ peelIter E_exact exc n ∧
      surplus_u E_exact exc (peelIter E_exact exc n) < ofNat 10 * texc_rel) ∧
    (∀ h_true : R, 0 ≤ h_true → h_true ≤ 1 → G_op E_exact exc h_true = h_true →
      ofNat 1999 / ofNat 2000 ≤ h_true ∧ surplus_u E_exact exc h_true < ofNat 10 * texc_rel) ∧
    (∀ n : Nat, 1 ≤ n → peelIter E_bug exc n < ofNat 999 / ofNat 1000 ∧
      ofNat 2 * (1 - peelIter E_exact exc n) < 1 - peelIter E_bug exc n) ∧
    (∀ h_true h_bug : R, 0 ≤ h_true → h_true ≤ 1 → G_op E_exact exc h_true = h_true →
      h_bug ≤ 1 → G_op E_bug exc h_bug = h_bug →
      h_bug < ofNat 999 / ofNat 1000 ∧ ofNat 2 * (1 - h_true) < 1 - h_bug) := by
  intro E_exact E_bug exc texc_rel
  rcases ln2_bracket hln2 with ⟨hln2_lo, hln2_hi⟩
  have hln2_pos : (0 : R) < ln2 := lt_trans (div_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))) hln2_lo
  have hlnF_bounds : ∀ S : Nat, S < 360 →
      (1 : R) / ofNat (301 + S) ≤ lnF S ∧ lnF S ≤ (1 : R) / ofNat (300 + S) := by
    intro S hS
    have hlog := ExpField.log_bounds_of_exp (ofNat_pos (by omega : 0 < 300 + S))
      (ofNat_pos (by omega : 0 < 301 + S)) (hlnF S hS)
    have hsub1 : (ofNat (301 + S) : R) - ofNat (300 + S) = 1 := by
      have := ofNat_sub_eq (R := R) (show 300 + S ≤ 301 + S by omega)
      have h1 : 301 + S - (300 + S) = 1 := by omega
      rw [h1] at this; have h1eq : (ofNat 1 : R) = 1 := by simp only [ofNat, zero_add]
      rw [h1eq] at this; exact this.symm
    rwa [hsub1] at hlog
  have hE_pos : BinsPosA E_exact := by
    intro bin hmem
    have hside : ∀ (J : Nat → R), (∀ S, (1 : R) ≤ J S) →
        bin ∈ rangeBins (v86_EI_bin O ln2 lnF J) 0 360 → (0 : R) < bin.a ∧ (0 : R) ≤ bin.b := by
      intro J hJ hm
      rcases (mem_rangeBins_iff _ 0 360 bin).mp hm with ⟨S, hS, rfl⟩
      simp only [Nat.zero_add, v86_EI_bin]
      have hJpos : (0 : R) < J S := lt_of_lt_of_le zero_lt_one (hJ S)
      have hln_nn : (0 : R) ≤ lnF S :=
        le_trans _ _ _ (le_of_lt (inv_pos (ofNat_pos (by omega)))) (hlnF_bounds S hS).1
      exact ⟨mul_pos (mul_pos (ExpField.exp_pos _) (ofNat_pos (by decide))) hJpos,
             mul_nonneg _ _ (le_of_lt hJpos) hln_nn⟩
    rcases List.mem_append.mp hmem with hm | hm
    · exact hside kf hkf_ge1 hm
    · exact hside kg hkg_ge1 hm
  have hE_nn : BinsNonneg E_exact := binsNonneg_of_posA hE_pos
  have hexc_nn : (0 : R) ≤ exc := by
    dsimp only [exc]; rw [div_eq_mul_inv]
    exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos (ofNat_pos (by decide))))
  -- Part A: Prove `∀ h ≤ 1, B_op (ep200BinsNat_v112.map natPairToBin) exc h ≤ B_op E_exact exc h`
  have hdom_ep200 : ∀ h : R, h ≤ 1 →
      B_op (ep200BinsNat_v112.map natPairToBin) exc h ≤ B_op E_exact exc h := by
    intro h hh
    have hband_dom : ∀ k : Nat, k < 100 →
        let (af, bf, ag, bg) := epBandsNat_v112.getD k (0, 0, 0, 0)
        (ofNat bf / ofNat 100000) * ExpField.exp (-(ofNat af * exc * (1 - h))) ≤
          B_op (rangeBins (v86_EI_bin O ln2 lnF kf) (160 + 2 * k) 2) exc h ∧
        (ofNat bg / ofNat 100000) * ExpField.exp (-(ofNat ag * exc * (1 - h))) ≤
          B_op (rangeBins (v86_EI_bin O ln2 lnF kg) (160 + 2 * k) 2) exc h := by
      intro k hk
      have hchk := List.all_eq_true.mp ep200_dominance_v112_cert k (List.mem_range.mpr hk)
      unfold checkEpBandNat_v112 at hchk
      dsimp only at hchk ⊢
      have hexp_band_ub : ∀ (s : Nat), s < 2 →
          ∀ (af_hi k_hi_n : Nat) (J : Nat → R),
            (0 : R) ≤ J (160 + 2 * k + s) →
            J (160 + 2 * k + s) ≤ ofNat k_hi_n / ofNat 1000 →
            (if 200 * k ≤ 12832 then
              let num := 12832 - 200 * k; let q := num / 1000; let r := num % 1000
              2 ^ q * pow16Nat 2000000 * 6 * k_hi_n ≤ af_hi * 1000 * pow16Nat (2000000 - 87 * r)
            else
              let negNum := 200 * k - 12832; let qAbs := (negNum + 999) / 1000; let r := 1000 * qAbs - negNum
              pow16Nat 2000000 * 6 * k_hi_n ≤ af_hi * 1000 * 2 ^ qAbs * pow16Nat (2000000 - 87 * r)) →
            (v86_EI_bin O ln2 lnF J (160 + 2 * k + s)).a ≤ ofNat af_hi := by
        intro s hs af_hi k_hi_n J hJ_nn hJ_ub hnat_a
        simp only [v86_EI_bin]
        have hF_ge : (ofNat (461 + 2 * k) : R) / ofNat 10 ≤ ofNat (301 + (160 + 2 * k + s)) / ofNat 10 := by
          rw [div_eq_mul_inv (ofNat (461 + 2 * k)), div_eq_mul_inv (ofNat (301 + (160 + 2 * k + s)))]
          exact mul_le_mul_of_nonneg_right (ofNat_le_ofNat (by omega)) (le_of_lt (inv_pos (ofNat_pos (by decide))))
        have hdiff_le : O - ofNat (301 + (160 + 2 * k + s)) / ofNat 10 ≤
            ofNat 58932 / ofNat 1000 - ofNat (461 + 2 * k) / ofNat 10 :=
          sub_le_sub hO_hi hF_ge
        have h1000_pos : (0 : R) < ofNat 1000 := ofNat_pos (by decide)
        have h10_pos : (0 : R) < ofNat 10 := ofNat_pos (by decide)
        have hD2_pos : (0 : R) < ofNat 2000000 := ofNat_pos (by decide)
        have hD2_16_pos : (0 : R) < ofNat (pow16Nat 2000000) := by
          rw [pow16Nat_eq, ofNat_pow]; exact powR_pos hD2_pos 16
        have hexp_r_ub : ∀ r : Nat, r < 1000 →
            ExpField.exp ((ofNat r / ofNat 1000 : R) * ln2) ≤
            ofNat (pow16Nat 2000000) / ofNat (pow16Nat (2000000 - 87 * r)) := by
          intro r hr
          have hr_nn : (0 : R) ≤ ofNat r / ofNat 1000 := by
            rw [div_eq_mul_inv]; exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos h1000_pos))
          have harg_le : (ofNat r / ofNat 1000 : R) * ln2 ≤ (ofNat r / ofNat 1000) * (ofNat 696 / ofNat 1000) :=
            mul_le_mul_of_nonneg_left (le_of_lt hln2_hi) hr_nn
          have hx_eq : (ofNat r / ofNat 1000 : R) * (ofNat 696 / ofNat 1000) / ofNat 16 =
              ofNat (87 * r) / ofNat 2000000 := by
            have h16_ne : (ofNat 16 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
            have h1k_ne : (ofNat 1000 : R) ≠ 0 := (ne_of_lt h1000_pos).symm
            have h2m_ne : (ofNat 2000000 : R) ≠ 0 := (ne_of_lt hD2_pos).symm
            have h8_ne : (ofNat 8 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
            rw [div_mul_div_eq _ _ _ _ h1k_ne h1k_ne, div_eq_mul_inv _ (ofNat 16),
                div_eq_mul_inv (ofNat r * ofNat 696), mul_assoc]
            have hden : (1 : R) / (ofNat 1000 * ofNat 1000) * (1 / ofNat 16) =
                (1 / ofNat 8) * (1 / ofNat 2000000) := by
              have h1 := div_mul_div_eq (1 : R) 1 (ofNat 1000 * ofNat 1000) (ofNat 16)
                (ne_of_lt (mul_pos h1000_pos h1000_pos)).symm h16_ne
              have h2 := div_mul_div_eq (1 : R) 1 (ofNat 8) (ofNat 2000000) h8_ne h2m_ne
              rw [one_mul] at h1 h2
              rw [h1, h2, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
            rw [hden, show (ofNat 696 : R) = ofNat 8 * ofNat 87 by rw [← ofNat_mul],
                ofNat_mul 87 r, div_eq_mul_inv (ofNat 87 * ofNat r)]
            have hre : (ofNat r : R) * (ofNat 8 * ofNat 87) * ((1 / ofNat 8) * (1 / ofNat 2000000)) =
                (ofNat 8 * (1 / ofNat 8)) * (ofNat 87 * ofNat r * (1 / ofNat 2000000)) := by ac_rfl
            rw [hre, mul_inv_cancel _ h8_ne, one_mul]
          have hx_lt16 : (ofNat r / ofNat 1000 : R) * (ofNat 696 / ofNat 1000) < ofNat 16 := by
            have h1 : (ofNat r / ofNat 1000 : R) * (ofNat 696 / ofNat 1000) / ofNat 16 < 1 := by
              rw [hx_eq, div_eq_mul_inv]
              have hlt : (ofNat (87 * r) : R) < ofNat 2000000 := ofNat_lt_ofNat (by omega)
              have hm := mul_lt_mul_of_pos_right hlt (inv_pos hD2_pos)
              rwa [mul_inv_cancel _ (ne_of_lt hD2_pos).symm] at hm
            have hm := mul_lt_mul_of_pos_right h1 (ofNat_pos (by decide : 0 < 16))
            rw [one_mul, mul_comm, ExpField.ofNat_mul_div_self (by decide : 0 < 16)] at hm
            exact hm
          have h1 := le_trans _ _ _ (ExpField.exp_mono harg_le) (ExpField.exp_pos_le_inv_pow (by decide : 0 < 16) hx_lt16)
          rw [hx_eq] at h1
          have hbase : (1 : R) - ofNat (87 * r) / ofNat 2000000 = ofNat (2000000 - 87 * r) / ofNat 2000000 := by
            rw [ofNat_sub_eq (by omega : 87 * r ≤ 2000000), div_eq_mul_inv (ofNat 2000000 - _),
                sub_mul, mul_inv_cancel _ (ne_of_lt hD2_pos).symm, ← div_eq_mul_inv]
          rw [hbase, div_powR_eq _ _ (ne_of_lt hD2_pos).symm 16,
              ← ofNat_pow, ← ofNat_pow, ← pow16Nat_eq, ← pow16Nat_eq] at h1
          have hdr_pos : (0 : R) < ofNat (pow16Nat (2000000 - 87 * r)) := by
            rw [pow16Nat_eq, ofNat_pow]; exact powR_pos (ofNat_pos (by omega)) 16
          have hinv_eq : (1 : R) / (ofNat (pow16Nat (2000000 - 87 * r)) / ofNat (pow16Nat 2000000)) =
              ofNat (pow16Nat 2000000) / ofNat (pow16Nat (2000000 - 87 * r)) := by
            have hq_ne : (ofNat (pow16Nat (2000000 - 87 * r)) / ofNat (pow16Nat 2000000) : R) ≠ 0 :=
              (ne_of_lt (div_pos hdr_pos hD2_16_pos)).symm
            have hmul : (ofNat (pow16Nat (2000000 - 87 * r)) / ofNat (pow16Nat 2000000) : R) *
                (ofNat (pow16Nat 2000000) / ofNat (pow16Nat (2000000 - 87 * r))) = 1 := by
              rw [div_mul_div_eq _ _ _ _ (ne_of_lt hD2_16_pos).symm (ne_of_lt hdr_pos).symm,
                  mul_comm (ofNat (pow16Nat (2000000 - 87 * r))), div_eq_mul_inv,
                  mul_inv_cancel _ (ne_of_lt (mul_pos hD2_16_pos hdr_pos)).symm]
            have hs := congrArg (fun t => (1 / (ofNat (pow16Nat (2000000 - 87 * r)) / ofNat (pow16Nat 2000000))) * t) hmul
            rw [mul_one, ← mul_assoc, mul_comm (1 / _), mul_inv_cancel _ hq_ne, one_mul] at hs
            exact hs.symm
          rwa [hinv_eq] at h1
        have hF1000 : (ofNat (461 + 2 * k) : R) / ofNat 10 = ofNat (100 * (461 + 2 * k)) / ofNat 1000 := by
          have h100_ne : (ofNat 100 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
          rw [ofNat_mul, show (ofNat 1000 : R) = ofNat 100 * ofNat 10 by rw [← ofNat_mul],
              ← div_mul_div_eq _ _ _ _ h100_ne (ne_of_lt h10_pos).symm,
              div_eq_mul_inv (ofNat 100), mul_inv_cancel _ h100_ne, one_mul]
        by_cases hpos : 200 * k ≤ 12832
        · simp only [hpos, ↓reduceIte] at hnat_a
          let num := 12832 - 200 * k
          let q := num / 1000
          let r := num % 1000
          have hnum_eq : 100 * (461 + 2 * k) + num = 58932 := by dsimp only [num]; omega
          have hqr_eq : num = 1000 * q + r := (Nat.div_add_mod num 1000).symm
          have hdiff_split : (ofNat 58932 : R) / ofNat 1000 - ofNat (461 + 2 * k) / ofNat 10 =
              ofNat q + ofNat r / ofNat 1000 := by
            rw [hF1000, ← hnum_eq, ofNat_add, div_eq_mul_inv _ (ofNat 1000), right_distrib,
                ← div_eq_mul_inv (ofNat (100 * (461 + 2 * k))), ← div_eq_mul_inv (ofNat num)]
            have hcan : (ofNat (100 * (461 + 2 * k)) / ofNat 1000 : R) + ofNat num / ofNat 1000 -
                ofNat (100 * (461 + 2 * k)) / ofNat 1000 = ofNat num / ofNat 1000 := by
              rw [sub_eq_add_neg, add_comm (ofNat (100 * (461 + 2 * k)) / ofNat 1000), add_assoc,
                  add_neg_cancel, add_zero]
            rw [hcan, hqr_eq, ofNat_add, ofNat_mul, div_eq_mul_inv _ (ofNat 1000), right_distrib,
                mul_comm (ofNat 1000), mul_assoc, mul_inv_cancel _ (ne_of_lt h1000_pos).symm, mul_one,
                ← div_eq_mul_inv]
          have hexp_ub : ExpField.exp ((O - ofNat (301 + (160 + 2 * k + s)) / ofNat 10) * ln2) ≤
              ofNat (2 ^ q) * (ofNat (pow16Nat 2000000) / ofNat (pow16Nat (2000000 - 87 * r))) := by
            have h1 := ExpField.exp_mono (mul_le_mul_of_nonneg_right hdiff_le (le_of_lt hln2_pos))
            rw [hdiff_split, right_distrib, ExpField.exp_add, exp_nat_mul_ln2 hln2 q] at h1
            exact le_trans _ _ _ h1 (mul_le_mul_of_nonneg_left (hexp_r_ub r (Nat.mod_lt num (by decide)))
              (ofNat_le_ofNat (Nat.zero_le _)))
          have hprod_ub : ExpField.exp ((O - ofNat (301 + (160 + 2 * k + s)) / ofNat 10) * ln2) * ofNat 6 * J (160 + 2 * k + s) ≤
              ofNat (2 ^ q) * (ofNat (pow16Nat 2000000) / ofNat (pow16Nat (2000000 - 87 * r))) * ofNat 6 * (ofNat k_hi_n / ofNat 1000) := by
            have h1 := mul_le_mul_of_nonneg_right hexp_ub (ofNat_le_ofNat (Nat.zero_le 6))
            have hdr_pos : (0 : R) < ofNat (pow16Nat (2000000 - 87 * r)) := by
              rw [pow16Nat_eq, ofNat_pow]; exact powR_pos (ofNat_pos (by have := Nat.mod_lt num (by decide : 0 < 1000); omega)) 16
            have hbase_nn : (0 : R) ≤ ofNat (2 ^ q) * (ofNat (pow16Nat 2000000) / ofNat (pow16Nat (2000000 - 87 * r))) * ofNat 6 :=
              mul_nonneg _ _ (mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (div_pos hD2_16_pos hdr_pos))) (ofNat_le_ofNat (Nat.zero_le _))
            exact mul_le_mul h1 hJ_ub hJ_nn hbase_nn
          have hdr_pos : (0 : R) < ofNat (pow16Nat (2000000 - 87 * r)) := by
            rw [pow16Nat_eq, ofNat_pow]; exact powR_pos (ofNat_pos (by have := Nat.mod_lt num (by decide : 0 < 1000); omega)) 16
          have hden_pos : (0 : R) < ofNat 1000 * ofNat (pow16Nat (2000000 - 87 * r)) := mul_pos h1000_pos hdr_pos
          have hm := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (R := R) hnat_a) (le_of_lt (inv_pos hden_pos))
          have hinv : (1 : R) / (ofNat 1000 * ofNat (pow16Nat (2000000 - 87 * r))) =
              (1 / ofNat 1000) * (1 / ofNat (pow16Nat (2000000 - 87 * r))) := by
            have := div_mul_div_eq (1 : R) 1 (ofNat 1000) (ofNat (pow16Nat (2000000 - 87 * r))) (ne_of_lt h1000_pos).symm (ne_of_lt hdr_pos).symm
            simpa [one_mul] using this.symm
          have hL : (ofNat (2 ^ q * pow16Nat 2000000 * 6 * k_hi_n) : R) * (1 / (ofNat 1000 * ofNat (pow16Nat (2000000 - 87 * r)))) =
              ofNat (2 ^ q) * (ofNat (pow16Nat 2000000) / ofNat (pow16Nat (2000000 - 87 * r))) * ofNat 6 * (ofNat k_hi_n / ofNat 1000) := by
            rw [ofNat_mul, ofNat_mul, ofNat_mul, hinv, div_eq_mul_inv (ofNat (pow16Nat 2000000)), div_eq_mul_inv (ofNat k_hi_n)]
            have hre : ∀ a b c d e f : R, (a * b * c * d) * (e * f) = a * (b * f) * c * (d * e) :=
              fun a b c d e f => by ac_rfl
            exact hre _ _ _ _ _ _
          have hR : (ofNat (af_hi * 1000 * pow16Nat (2000000 - 87 * r)) : R) * (1 / (ofNat 1000 * ofNat (pow16Nat (2000000 - 87 * r)))) = ofNat af_hi := by
            rw [ofNat_mul, ofNat_mul, mul_assoc (ofNat af_hi), mul_assoc (ofNat af_hi),
                mul_inv_cancel _ (ne_of_lt hden_pos).symm, mul_one]
          rw [hL, hR] at hm
          exact le_trans _ _ _ hprod_ub hm
        · simp only [hpos, ↓reduceIte] at hnat_a
          let negNum := 200 * k - 12832
          let qAbs := (negNum + 999) / 1000
          let r := 1000 * qAbs - negNum
          have hr_lt : r < 1000 := by dsimp only [r, qAbs, negNum]; omega
          have hneg_eq : 58932 + negNum = 100 * (461 + 2 * k) := by dsimp only [negNum]; omega
          have hqr_eq : negNum + r = 1000 * qAbs := by dsimp only [r, qAbs, negNum]; omega
          have hdiff_split : (ofNat 58932 : R) / ofNat 1000 - ofNat (461 + 2 * k) / ofNat 10 =
              -(ofNat qAbs) + ofNat r / ofNat 1000 := by
            rw [hF1000, ← hneg_eq, ofNat_add, div_eq_mul_inv (ofNat 58932 + ofNat negNum), right_distrib,
                ← div_eq_mul_inv (ofNat 58932), ← div_eq_mul_inv (ofNat negNum)]
            have hcan : (ofNat 58932 : R) / ofNat 1000 - (ofNat 58932 / ofNat 1000 + ofNat negNum / ofNat 1000) =
                -(ofNat negNum / ofNat 1000) := by
              rw [sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]
            rw [hcan]
            have hqR : (ofNat negNum : R) / ofNat 1000 + ofNat r / ofNat 1000 = ofNat qAbs := by
              rw [div_eq_mul_inv (ofNat negNum), div_eq_mul_inv (ofNat r), ← right_distrib, ← ofNat_add,
                  hqr_eq, ofNat_mul, mul_comm (ofNat 1000), mul_assoc, mul_inv_cancel _ (ne_of_lt h1000_pos).symm, mul_one]
            have h2 := congrArg (fun t => -(ofNat qAbs : R) + -(ofNat negNum / ofNat 1000) + t) hqR
            have hL2 : -(ofNat qAbs : R) + -(ofNat negNum / ofNat 1000) +
                (ofNat negNum / ofNat 1000 + ofNat r / ofNat 1000) = -(ofNat qAbs) + ofNat r / ofNat 1000 := by
              rw [add_assoc (-(ofNat qAbs)), ← add_assoc (-(ofNat negNum / ofNat 1000)),
                  neg_add_cancel, zero_add]
            have hR2 : -(ofNat qAbs : R) + -(ofNat negNum / ofNat 1000) + ofNat qAbs =
                -(ofNat negNum / ofNat 1000) := by
              rw [add_comm (-(ofNat qAbs)), add_assoc, neg_add_cancel, add_zero]
            rw [hL2, hR2] at h2; exact h2.symm
          have hexp_ub : ExpField.exp ((O - ofNat (301 + (160 + 2 * k + s)) / ofNat 10) * ln2) ≤
              (1 / ofNat (2 ^ qAbs)) * (ofNat (pow16Nat 2000000) / ofNat (pow16Nat (2000000 - 87 * r))) := by
            have h1 := ExpField.exp_mono (mul_le_mul_of_nonneg_right hdiff_le (le_of_lt hln2_pos))
            rw [hdiff_split, right_distrib, neg_mul, ExpField.exp_add, exp_neg_nat_mul_ln2 hln2 qAbs] at h1
            exact le_trans _ _ _ h1 (mul_le_mul_of_nonneg_left (hexp_r_ub r hr_lt)
              (le_of_lt (inv_pos (ofNat_pos (Nat.pow_pos (by decide : 0 < 2))))))
          have h2q_pos : (0 : R) < ofNat (2 ^ qAbs) := ofNat_pos (Nat.pow_pos (by decide : 0 < 2))
          have hdr_pos : (0 : R) < ofNat (pow16Nat (2000000 - 87 * r)) := by
            rw [pow16Nat_eq, ofNat_pow]; exact powR_pos (ofNat_pos (by omega)) 16
          have hprod_ub : ExpField.exp ((O - ofNat (301 + (160 + 2 * k + s)) / ofNat 10) * ln2) * ofNat 6 * J (160 + 2 * k + s) ≤
              (1 / ofNat (2 ^ qAbs)) * (ofNat (pow16Nat 2000000) / ofNat (pow16Nat (2000000 - 87 * r))) * ofNat 6 * (ofNat k_hi_n / ofNat 1000) := by
            have h1 := mul_le_mul_of_nonneg_right hexp_ub (ofNat_le_ofNat (Nat.zero_le 6))
            have hbase_nn : (0 : R) ≤ (1 / ofNat (2 ^ qAbs)) * (ofNat (pow16Nat 2000000) / ofNat (pow16Nat (2000000 - 87 * r))) * ofNat 6 :=
              mul_nonneg _ _ (mul_nonneg _ _ (le_of_lt (inv_pos h2q_pos)) (le_of_lt (div_pos hD2_16_pos hdr_pos))) (ofNat_le_ofNat (Nat.zero_le _))
            exact mul_le_mul h1 hJ_ub hJ_nn hbase_nn
          have hden_pos : (0 : R) < ofNat 1000 * ofNat (2 ^ qAbs) * ofNat (pow16Nat (2000000 - 87 * r)) :=
            mul_pos (mul_pos h1000_pos h2q_pos) hdr_pos
          have hm := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (R := R) hnat_a) (le_of_lt (inv_pos hden_pos))
          have hinv : (1 : R) / (ofNat 1000 * ofNat (2 ^ qAbs) * ofNat (pow16Nat (2000000 - 87 * r))) =
              (1 / ofNat 1000) * (1 / ofNat (2 ^ qAbs)) * (1 / ofNat (pow16Nat (2000000 - 87 * r))) := by
            have h1 := div_mul_div_eq (1 : R) 1 (ofNat 1000) (ofNat (2 ^ qAbs)) (ne_of_lt h1000_pos).symm (ne_of_lt h2q_pos).symm
            have h2 := div_mul_div_eq (1 : R) 1 (ofNat 1000 * ofNat (2 ^ qAbs)) (ofNat (pow16Nat (2000000 - 87 * r)))
              (ne_of_lt (mul_pos h1000_pos h2q_pos)).symm (ne_of_lt hdr_pos).symm
            rw [one_mul] at h1 h2; rw [← h2, ← h1]
          have hL : (ofNat (pow16Nat 2000000 * 6 * k_hi_n) : R) * (1 / (ofNat 1000 * ofNat (2 ^ qAbs) * ofNat (pow16Nat (2000000 - 87 * r)))) =
              (1 / ofNat (2 ^ qAbs)) * (ofNat (pow16Nat 2000000) / ofNat (pow16Nat (2000000 - 87 * r))) * ofNat 6 * (ofNat k_hi_n / ofNat 1000) := by
            rw [ofNat_mul, ofNat_mul, hinv, div_eq_mul_inv (ofNat (pow16Nat 2000000)), div_eq_mul_inv (ofNat k_hi_n)]
            have hre : ∀ a b c d e f : R, (a * b * c) * (d * e * f) = e * (a * f) * b * (c * d) :=
              fun a b c d e f => by ac_rfl
            exact hre _ _ _ _ _ _
          have hR : (ofNat (af_hi * 1000 * 2 ^ qAbs * pow16Nat (2000000 - 87 * r)) : R) *
              (1 / (ofNat 1000 * ofNat (2 ^ qAbs) * ofNat (pow16Nat (2000000 - 87 * r)))) = ofNat af_hi := by
            rw [ofNat_mul, ofNat_mul, ofNat_mul, mul_assoc (ofNat af_hi), mul_assoc (ofNat af_hi),
                mul_assoc (ofNat af_hi), mul_inv_cancel _ (ne_of_lt hden_pos).symm, mul_one]
          rw [hL, hR] at hm
          exact le_trans _ _ _ hprod_ub hm
      have hband_sumB : ∀ (b_lo_1e5 k_lo_n : Nat) (J : Nat → R),
          (∀ s, s < 2 → ofNat k_lo_n / ofNat 1000 ≤ J (160 + 2 * k + s)) →
          b_lo_1e5 * (462 + 2 * k) ≤ k_lo_n * 200 →
          ofNat b_lo_1e5 / ofNat 100000 ≤ sumB (rangeBins (v86_EI_bin O ln2 lnF J) (160 + 2 * k) 2) := by
        intro b_lo_1e5 k_lo_n J hJ_lb hnat_b
        have hterm_lb : ∀ s, s < 2 → (ofNat k_lo_n / ofNat 1000 : R) * (1 / ofNat (462 + 2 * k)) ≤
            (v86_EI_bin O ln2 lnF J (160 + 2 * k + s)).b := by
          intro s hs
          simp only [v86_EI_bin]
          have hln_ge : (1 : R) / ofNat (462 + 2 * k) ≤ lnF (160 + 2 * k + s) :=
            le_trans _ _ _ (inv_le_inv (ofNat_pos (by omega)) (ofNat_le_ofNat (by omega)))
              (hlnF_bounds (160 + 2 * k + s) (by omega)).1
          have hkl_nn : (0 : R) ≤ ofNat k_lo_n / ofNat 1000 := by
            rw [div_eq_mul_inv]; exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos (ofNat_pos (by decide))))
          exact mul_le_mul (hJ_lb s hs) hln_ge (le_of_lt (inv_pos (ofNat_pos (by omega))))
            (le_trans _ _ _ hkl_nn (hJ_lb s hs))
        have hsum2 : ofNat 2 * ((ofNat k_lo_n / ofNat 1000 : R) * (1 / ofNat (462 + 2 * k))) ≤
            sumB (rangeBins (v86_EI_bin O ln2 lnF J) (160 + 2 * k) 2) := by
          simp only [rangeBins, sumB, List.foldr_cons, List.foldr_nil]
          have h2eq : ∀ x : R, ofNat 2 * x = x + (x + 0) := fun x => by
            simp only [ofNat, right_distrib, one_mul, zero_add, add_zero]
          rw [h2eq]
          have hadd := add_le_add (hterm_lb 0 (by decide)) (add_le_add (hterm_lb 1 (by decide)) (le_refl 0))
          simpa [Nat.add_assoc] using hadd
        have hden_pos : (0 : R) < ofNat 100000 * ofNat (462 + 2 * k) :=
          mul_pos (ofNat_pos (by decide)) (ofNat_pos (by omega))
        have hm := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (R := R) hnat_b) (le_of_lt (inv_pos hden_pos))
        have h1e5_ne : (ofNat 100000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
        have hRk_ne : (ofNat (462 + 2 * k) : R) ≠ 0 := (ne_of_lt (ofNat_pos (by omega))).symm
        have h100_ne : (ofNat 100 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
        have h1k_ne : (ofNat 1000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
        have hinv : (1 : R) / (ofNat 100000 * ofNat (462 + 2 * k)) =
            (1 / ofNat 100000) * (1 / ofNat (462 + 2 * k)) := by
          have := div_mul_div_eq (1 : R) 1 (ofNat 100000) (ofNat (462 + 2 * k)) h1e5_ne hRk_ne
          simpa [one_mul] using this.symm
        have hL : (ofNat (b_lo_1e5 * (462 + 2 * k)) : R) * (1 / (ofNat 100000 * ofNat (462 + 2 * k))) =
            ofNat b_lo_1e5 / ofNat 100000 := by
          rw [ofNat_mul, hinv, div_eq_mul_inv (ofNat b_lo_1e5)]
          have hre : (ofNat b_lo_1e5 : R) * ofNat (462 + 2 * k) * ((1 / ofNat 100000) * (1 / ofNat (462 + 2 * k))) =
              (ofNat (462 + 2 * k) * (1 / ofNat (462 + 2 * k))) * (ofNat b_lo_1e5 * (1 / ofNat 100000)) := by ac_rfl
          rw [hre, mul_inv_cancel _ hRk_ne, one_mul]
        have hR : (ofNat (k_lo_n * 200) : R) * (1 / (ofNat 100000 * ofNat (462 + 2 * k))) =
            ofNat 2 * ((ofNat k_lo_n / ofNat 1000 : R) * (1 / ofNat (462 + 2 * k))) := by
          rw [ofNat_mul, hinv, show (ofNat 200 : R) = ofNat 2 * ofNat 100 by rw [← ofNat_mul],
              show (ofNat 100000 : R) = ofNat 1000 * ofNat 100 by rw [← ofNat_mul]]
          have hinv2 : (1 : R) / (ofNat 1000 * ofNat 100) = (1 / ofNat 1000) * (1 / ofNat 100) := by
            have := div_mul_div_eq (1 : R) 1 (ofNat 1000) (ofNat 100) h1k_ne h100_ne
            simpa [one_mul] using this.symm
          rw [hinv2, div_eq_mul_inv (ofNat k_lo_n)]
          have hre : (ofNat k_lo_n : R) * (ofNat 2 * ofNat 100) * ((1 / ofNat 1000 * (1 / ofNat 100)) * (1 / ofNat (462 + 2 * k))) =
              (ofNat 100 * (1 / ofNat 100)) * (ofNat 2 * (ofNat k_lo_n * (1 / ofNat 1000) * (1 / ofNat (462 + 2 * k)))) := by ac_rfl
          rw [hre, mul_inv_cancel _ h100_ne, one_mul]
        rw [hL, hR] at hm
        exact le_trans _ _ _ hm hsum2
      have hside_dom : ∀ (a_hi b_lo : Nat) (J : Nat → R) (tab : List Nat),
          (∀ S, (1 : R) ≤ J S) → (∀ S1 S2, S1 ≤ S2 → J S1 ≤ J S2) →
          ofNat (tab.getD k 0) / ofNat 1000 ≤ J (160 + 2 * k) →
          J (161 + 2 * k) ≤ ofNat (tab.getD (k + 1) 0 + 1) / ofNat 1000 →
          b_lo * (462 + 2 * k) ≤ tab.getD k 0 * 200 →
          (if 200 * k ≤ 12832 then
            let num := 12832 - 200 * k; let q := num / 1000; let r := num % 1000
            2 ^ q * pow16Nat 2000000 * 6 * (tab.getD (k + 1) 0 + 1) ≤ a_hi * 1000 * pow16Nat (2000000 - 87 * r)
          else
            let negNum := 200 * k - 12832; let qAbs := (negNum + 999) / 1000; let r := 1000 * qAbs - negNum
            pow16Nat 2000000 * 6 * (tab.getD (k + 1) 0 + 1) ≤ a_hi * 1000 * 2 ^ qAbs * pow16Nat (2000000 - 87 * r)) →
          (ofNat b_lo / ofNat 100000) * ExpField.exp (-(ofNat a_hi * exc * (1 - h))) ≤
            B_op (rangeBins (v86_EI_bin O ln2 lnF J) (160 + 2 * k) 2) exc h := by
        intro a_hi b_lo J tab hJ1 hJmo hlo hhi hnb hna
        apply coarse_bin_le_group _ (ofNat a_hi) (ofNat b_lo / ofNat 100000) exc h hexc_nn hh
        · intro x hx
          rcases (mem_rangeBins_iff _ (160 + 2 * k) 2 x).mp hx with ⟨s, hs, rfl⟩
          exact hexp_band_ub s hs a_hi (tab.getD (k + 1) 0 + 1) J
            (le_trans _ _ _ (le_of_lt zero_lt_one) (hJ1 _))
            (le_trans _ _ _ (hJmo _ _ (by omega)) hhi) hna
        · intro x hx
          rcases (mem_rangeBins_iff _ (160 + 2 * k) 2 x).mp hx with ⟨s, hs, rfl⟩
          have hJpos : (0 : R) < J (160 + 2 * k + s) := lt_of_lt_of_le zero_lt_one (hJ1 _)
          have hln_nn : (0 : R) ≤ lnF (160 + 2 * k + s) :=
            le_trans _ _ _ (le_of_lt (inv_pos (ofNat_pos (by omega)))) (hlnF_bounds (160 + 2 * k + s) (by omega)).1
          exact mul_nonneg _ _ (le_of_lt hJpos) hln_nn
        · exact hband_sumB b_lo (tab.getD k 0) J
            (fun s _ => le_trans _ _ _ hlo (hJmo _ _ (by omega))) hnb
      by_cases hpos : 200 * k ≤ 12832
      · simp only [hpos, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
        exact ⟨hside_dom _ _ kf kfLoTab_v112 hkf_ge1 hkf_mono (hkf_lo_grid k hk) (hkf_hi_grid k hk)
                 hchk.1.1.1 (by simp only [hpos, ↓reduceIte]; exact hchk.1.2),
               hside_dom _ _ kg kgLoTab_v112 hkg_ge1 hkg_mono (hkg_lo_grid k hk) (hkg_hi_grid k hk)
                 hchk.1.1.2 (by simp only [hpos, ↓reduceIte]; exact hchk.2)⟩
      · simp only [hpos, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
        exact ⟨hside_dom _ _ kf kfLoTab_v112 hkf_ge1 hkf_mono (hkf_lo_grid k hk) (hkf_hi_grid k hk)
                 hchk.1.1.1 (by simp only [hpos, ↓reduceIte]; exact hchk.1.2),
               hside_dom _ _ kg kgLoTab_v112 hkg_ge1 hkg_mono (hkg_lo_grid k hk) (hkg_hi_grid k hk)
                 hchk.1.1.2 (by simp only [hpos, ↓reduceIte]; exact hchk.2)⟩
    have h100 : ∀ n : Nat, n ≤ 100 →
        B_op (((epBandsNat_v112.take n).flatMap fun (af, bf, ag, bg) => [(af, bf), (ag, bg)]).map natPairToBin) exc h ≤
        B_op (rangeBins (v86_EI_bin O ln2 lnF kf) 160 (2 * n)) exc h +
        B_op (rangeBins (v86_EI_bin O ln2 lnF kg) 160 (2 * n)) exc h := by
      intro n
      induction n with
      | zero =>
        intro _; show (0 : R) ≤ 0 + 0; rw [add_zero]; exact le_refl 0
      | succ n ih =>
        intro hn
        have htake : epBandsNat_v112.take (n + 1) =
            epBandsNat_v112.take n ++ [epBandsNat_v112.getD n (0, 0, 0, 0)] := by
          have hlen : n < epBandsNat_v112.length := by
            have : epBandsNat_v112.length = 100 := by decide
            omega
          rw [List.take_add_one, List.getElem?_eq_getElem hlen]
          have hgetD : epBandsNat_v112.getD n (0, 0, 0, 0) = epBandsNat_v112[n] := by
            simp [List.getD, List.getElem?_eq_getElem hlen]
          rw [hgetD]; rfl
        rw [htake, List.flatMap_append, List.map_append, B_op_append]
        have hcur := hband_dom n (by omega)
        have hprev := ih (by omega)
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, rangeBins_split, rangeBins_split, B_op_append, B_op_append]
        have hlast : B_op (([epBandsNat_v112.getD n (0, 0, 0, 0)].flatMap fun (af, bf, ag, bg) =>
            [(af, bf), (ag, bg)]).map natPairToBin) exc h =
            (ofNat (epBandsNat_v112.getD n (0, 0, 0, 0)).2.1 / ofNat 100000) *
              ExpField.exp (-(ofNat (epBandsNat_v112.getD n (0, 0, 0, 0)).1 * exc * (1 - h))) +
            (ofNat (epBandsNat_v112.getD n (0, 0, 0, 0)).2.2.2 / ofNat 100000) *
              ExpField.exp (-(ofNat (epBandsNat_v112.getD n (0, 0, 0, 0)).2.2.1 * exc * (1 - h))) := by
          rcases epBandsNat_v112.getD n (0, 0, 0, 0) with ⟨af, bf, ag, bg⟩
          simp [List.flatMap, B_op, natPairToBin, add_zero]
        rw [hlast]
        have hsum_step := add_le_add hprev (add_le_add hcur.1 hcur.2)
        have hre : B_op (rangeBins (v86_EI_bin O ln2 lnF kf) 160 (2 * n)) exc h +
            B_op (rangeBins (v86_EI_bin O ln2 lnF kg) 160 (2 * n)) exc h +
            (B_op (rangeBins (v86_EI_bin O ln2 lnF kf) (160 + 2 * n) 2) exc h +
             B_op (rangeBins (v86_EI_bin O ln2 lnF kg) (160 + 2 * n) 2) exc h) =
            (B_op (rangeBins (v86_EI_bin O ln2 lnF kf) 160 (2 * n)) exc h +
             B_op (rangeBins (v86_EI_bin O ln2 lnF kf) (160 + 2 * n) 2) exc h) +
            (B_op (rangeBins (v86_EI_bin O ln2 lnF kg) 160 (2 * n)) exc h +
             B_op (rangeBins (v86_EI_bin O ln2 lnF kg) (160 + 2 * n) 2) exc h) := by ac_rfl
        rwa [hre] at hsum_step
    have h100_full := h100 100 (Nat.le_refl 100)
    have htake100 : epBandsNat_v112.take 100 = epBandsNat_v112 := List.take_of_length_le (by decide)
    rw [htake100] at h100_full
    have hE_split : B_op E_exact exc h =
        (B_op (rangeBins (v86_EI_bin O ln2 lnF kf) 0 160) exc h +
         B_op (rangeBins (v86_EI_bin O ln2 lnF kg) 0 160) exc h) +
        (B_op (rangeBins (v86_EI_bin O ln2 lnF kf) 160 200) exc h +
         B_op (rangeBins (v86_EI_bin O ln2 lnF kg) 160 200) exc h) := by
      dsimp only [E_exact, v112_EI_bins_exact]
      rw [show (360 : Nat) = 160 + 200 by decide, rangeBins_split, rangeBins_split]
      simp only [Nat.zero_add, B_op_append]; ac_rfl
    have hextra_nn : (0 : R) ≤
        B_op (rangeBins (v86_EI_bin O ln2 lnF kf) 0 160) exc h +
        B_op (rangeBins (v86_EI_bin O ln2 lnF kg) 0 160) exc h := by
      have hf_nn : BinsNonneg (rangeBins (v86_EI_bin O ln2 lnF kf) 0 160) := fun x hx =>
        hE_nn x (List.mem_append_left _ (by
          rcases (mem_rangeBins_iff _ 0 160 x).mp hx with ⟨i, hi, rfl⟩
          exact (mem_rangeBins_iff _ 0 360 _).mpr ⟨i, by omega, rfl⟩))
      have hg_nn : BinsNonneg (rangeBins (v86_EI_bin O ln2 lnF kg) 0 160) := fun x hx =>
        hE_nn x (List.mem_append_right _ (by
          rcases (mem_rangeBins_iff _ 0 160 x).mp hx with ⟨i, hi, rfl⟩
          exact (mem_rangeBins_iff _ 0 360 _).mpr ⟨i, by omega, rfl⟩))
      simpa [zero_add] using add_le_add (B_op_nonneg hf_nn exc h) (B_op_nonneg hg_nn exc h)
    show B_op ((epBandsNat_v112.flatMap (fun (af, bf, ag, bg) => [(af, bf), (ag, bg)])).map natPairToBin) exc h ≤ _
    rw [hE_split]
    simpa [zero_add] using add_le_add hextra_nn h100_full
  -- Part B: Certify the 9-step staircase reaching `d = 2000` (`1999/2000`)
  have hstep_ep200 : ∀ (d1 d2 B1000 : Nat), 0 < d1 → 0 < d2 →
      (d1, d2, B1000) ∈ ep200StaircaseNat_v112 →
      (1 : R) - 1 / ofNat d2 ≤ G_op E_exact exc (1 - 1 / ofNat d1) := by
    intro d1 d2 B1000 hd1 hd2 hm
    have hchk := List.all_eq_true.mp ep200_staircase_v112_cert (d1, d2, B1000) hm
    unfold checkEp200StepNat_v112 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hsum_nat, hexp_nat⟩
    let D : Nat := 16000 * d1
    have hD_pos : 0 < D := by dsimp only [D]; omega
    have h1e5_pos : (0 : R) < ofNat 100000 := ofNat_pos (by decide)
    have hD16_pos : (0 : R) < ofNat (pow16Nat D) := by
      rw [pow16Nat_eq, ofNat_pow]; exact powR_pos (ofNat_pos hD_pos) 16
    have hden_pos : (0 : R) < ofNat 100000 * ofNat (pow16Nat D) := mul_pos h1e5_pos hD16_pos
    have hB_lb : (ofNat B1000 : R) / ofNat 1000 ≤ B_op (ep200BinsNat_v112.map natPairToBin) exc (1 - 1 / ofNat d1) := by
      have hnatR : (ofNat (B1000 * 100 * pow16Nat D) : R) ≤ ofNat (sumCertNum_v112 d1 ep200BinsNat_v112) :=
        ofNat_le_ofNat hsum_nat
      have h1 : (ofNat B1000 : R) / ofNat 1000 ≤
          ofNat (sumCertNum_v112 d1 ep200BinsNat_v112) / (ofNat 100000 * ofNat (pow16Nat D)) := by
        have hm1 := mul_le_mul_of_nonneg_right hnatR (le_of_lt (inv_pos hden_pos))
        have h100k : (ofNat 100000 : R) = ofNat 1000 * ofNat 100 := by rw [← ofNat_mul]
        have h1000_ne : (ofNat 1000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
        have hmul_eq : (ofNat B1000 / ofNat 1000 : R) * (ofNat 100000 * ofNat (pow16Nat D)) =
            ofNat (B1000 * 100 * pow16Nat D) := by
          rw [h100k, div_eq_mul_inv, ofNat_mul, ofNat_mul]
          have hre : (ofNat B1000 : R) * (1 / ofNat 1000) * (ofNat 1000 * ofNat 100 * ofNat (pow16Nat D)) =
              (ofNat 1000 * (1 / ofNat 1000)) * (ofNat B1000 * ofNat 100 * ofNat (pow16Nat D)) := by ac_rfl
          rw [hre, mul_inv_cancel _ h1000_ne, one_mul]
        have hs := congrArg (fun t => t * (1 / (ofNat 100000 * ofNat (pow16Nat D)))) hmul_eq
        rw [mul_assoc, mul_inv_cancel _ (ne_of_lt hden_pos).symm, mul_one] at hs
        rw [hs.symm, ← div_eq_mul_inv] at hm1; exact hm1
      exact le_trans _ _ _ h1 (sumCertNum_v112_sound d1 hd1 ep200BinsNat_v112)
    have hB0_nn : (0 : R) ≤ ofNat B1000 / ofNat 1000 := by
      rw [div_eq_mul_inv]; exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos (ofNat_pos (by decide))))
    have hexp_ub : ExpField.exp (-(ofNat B1000 / ofNat 1000)) ≤ (1 : R) / ofNat d2 := by
      have hinv := ExpField.exp_neg_le_inv_pow (by decide : 0 < 256) hB0_nn
      have h1000_ne : (ofNat 1000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h256_ne : (ofNat 256 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h256k_ne : (ofNat 256000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have hbase : (1 : R) + (ofNat B1000 / ofNat 1000) / ofNat 256 = ofNat (256000 + B1000) / ofNat 256000 := by
        rw [ofNat_add, div_eq_mul_inv _ (ofNat 256000), right_distrib, mul_inv_cancel _ h256k_ne]
        congr 1
        rw [div_eq_mul_inv (ofNat B1000), div_eq_mul_inv _ (ofNat 256), mul_assoc,
            show (ofNat 256000 : R) = ofNat 1000 * ofNat 256 by rw [← ofNat_mul]]
        congr 1
        have := div_mul_div_eq (1 : R) 1 (ofNat 1000) (ofNat 256) h1000_ne h256_ne
        simpa [one_mul] using this
      have hpow_ge : (ofNat d2 : R) ≤ powR ((1 : R) + (ofNat B1000 / ofNat 1000) / ofNat 256) 256 := by
        rw [hbase, div_powR_eq _ _ h256k_ne 256, ← ofNat_pow, ← ofNat_pow, ← pow256Nat_eq, ← pow256Nat_eq]
        have hden256_pos : (0 : R) < ofNat (pow256Nat 256000) := by
          rw [pow256Nat_eq, ofNat_pow]; exact powR_pos (ofNat_pos (by decide)) 256
        have hm1 := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (R := R) hexp_nat) (le_of_lt (inv_pos hden256_pos))
        rw [ofNat_mul, mul_assoc, mul_inv_cancel _ (ne_of_lt hden256_pos).symm, mul_one, ← div_eq_mul_inv] at hm1
        exact hm1
      exact le_trans _ _ _ hinv (inv_le_inv (ofNat_pos hd2) hpow_ge)
    have hle1 : (1 : R) - 1 / ofNat d1 ≤ 1 := le_of_lt (sub_lt_self_of_pos (inv_pos (ofNat_pos hd1)))
    exact le_trans _ _ _ (sub_le_sub_left 1 hexp_ub) (one_sub_exp_neg_mono (le_trans _ _ _ hB_lb (hdom_ep200 _ hle1)))
  -- Deduce `h_true ≥ 1999/2000` and `surplus_u < 10 * texc_rel` (`1.5e-5`)
  have h1999_eq : (ofNat 1999 : R) / ofNat 2000 = 1 - 1 / ofNat 2000 := by
    have h2000_ne : (ofNat 2000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
    have h1eq : (ofNat 1 : R) = 1 := by simp only [ofNat, zero_add]
    have hsub : (ofNat 1999 : R) = ofNat 2000 - 1 := by
      have := ofNat_sub_eq (R := R) (show 1 ≤ 2000 by decide); rwa [h1eq] at this
    rw [hsub, div_eq_mul_inv (ofNat 2000 - 1), sub_mul, mul_inv_cancel _ h2000_ne, one_mul]
  have hsurp_of_ge : ∀ h : R, ofNat 1999 / ofNat 2000 ≤ h → h ≤ 1 → surplus_u E_exact exc h < ofNat 10 * texc_rel := by
    intro h hge hle1
    have hs1 : surplus_u E_exact exc h ≤ exc * (1 - h) := surplus_u_le_g hE_pos hexc_nn hle1
    rw [h1999_eq] at hge
    have h1mh : 1 - h ≤ 1 / ofNat 2000 := by have := sub_le_sub_left 1 hge; rwa [sub_sub_self_eq] at this
    have hs2 := mul_le_mul_of_nonneg_left h1mh hexc_nn
    have hs3 : exc * (1 / ofNat 2000) < ofNat 10 * texc_rel := by
      dsimp only [exc, texc_rel]
      have h1k_ne : (ofNat 1000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h2k_ne : (ofNat 2000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h2m_pos : (0 : R) < ofNat 2000000 := ofNat_pos (by decide)
      have hLHS : (ofNat 23 / ofNat 1000 : R) * (1 / ofNat 2000) = ofNat 23 / ofNat 2000000 := by
        rw [div_mul_div_eq _ _ _ _ h1k_ne h2k_ne, mul_one, ← ofNat_mul]
      have hRHS : (ofNat 10 : R) * (ofNat 3 / ofNat 2000000) = ofNat 30 / ofNat 2000000 := by
        rw [div_eq_mul_inv (ofNat 3), ← mul_assoc, ← ofNat_mul, ← div_eq_mul_inv]
      rw [hLHS, hRHS, div_eq_mul_inv (ofNat 23), div_eq_mul_inv (ofNat 30)]
      exact mul_lt_mul_of_pos_right (ofNat_lt_ofNat (by decide : 23 < 30)) (inv_pos h2m_pos)
    exact lt_of_le_of_lt (le_trans _ _ _ hs1 hs2) hs3
  have hbar : ofNat 1999 / ofNat 2000 ≤ G_op E_exact exc (ofNat 1999 / ofNat 2000) := by
    rw [h1999_eq]
    have h1957 := hstep_ep200 1957 2000 7740 (by decide) (by decide) (by simp [ep200StaircaseNat_v112])
    have hmono := sub_le_sub_left 1 (inv_le_inv (ofNat_pos (R := R) (by decide : 0 < 1957)) (ofNat_le_ofNat (by decide : 1957 ≤ 2000)))
    exact le_trans _ _ _ h1957 (G_op_mono hE_nn hexc_nn hmono)
  have htrue_iter : ∀ n : Nat, ofNat 1999 / ofNat 2000 ≤ peelIter E_exact exc n ∧
      surplus_u E_exact exc (peelIter E_exact exc n) < ofNat 10 * texc_rel := by
    intro n
    have hle1 : (ofNat 1999 : R) / ofNat 2000 ≤ 1 := by
      rw [h1999_eq]; exact le_of_lt (sub_lt_self_of_pos (inv_pos (ofNat_pos (by decide : 0 < 2000))))
    have hge := barrier_iter_lb hE_nn hexc_nn hle1 hbar n
    exact ⟨hge, hsurp_of_ge _ hge (peelIter_le_one hE_nn hexc_nn n)⟩
  have htrue_fix : ∀ h_true : R, 0 ≤ h_true → h_true ≤ 1 → G_op E_exact exc h_true = h_true →
      ofNat 1999 / ofNat 2000 ≤ h_true ∧ surplus_u E_exact exc h_true < ofNat 10 * texc_rel := by
    intro h_true h0 hle1 hfix
    have hfix_le : G_op E_exact exc h_true ≤ h_true := by rw [hfix]; exact le_refl _
    have hc : ∀ (d1 d2 B1000 : Nat), 0 < d1 → 0 < d2 → (d1, d2, B1000) ∈ ep200StaircaseNat_v112 →
        (1 : R) - 1 / ofNat d1 ≤ h_true → (1 : R) - 1 / ofNat d2 ≤ h_true := fun d1 d2 B1000 hd1 hd2 hm hcur =>
      le_trans _ _ _ (hstep_ep200 d1 d2 B1000 hd1 hd2 hm) (le_trans _ _ _ (G_op_mono hE_nn hexc_nn hcur) hfix_le)
    have hd1 : (1 : R) - 1 / ofNat 1 ≤ h_true := by
      have h1eq : (ofNat 1 : R) = 1 := by simp only [ofNat, zero_add]
      have hi1 : (1 : R) / 1 = 1 := by
        rw [div_eq_mul_inv, one_mul]; have := mul_inv_cancel (1 : R) (ne_of_lt zero_lt_one).symm; rwa [one_mul] at this
      rw [h1eq, hi1, sub_self]; exact h0
    have hd14 := hc 1 14 2681 (by decide) (by decide) (by simp [ep200StaircaseNat_v112]) hd1
    have hd97 := hc 14 97 4624 (by decide) (by decide) (by simp [ep200StaircaseNat_v112]) hd14
    have hd347 := hc 97 347 5917 (by decide) (by decide) (by simp [ep200StaircaseNat_v112]) hd97
    have hd757 := hc 347 757 6716 (by decide) (by decide) (by simp [ep200StaircaseNat_v112]) hd347
    have hd1196 := hc 757 1196 7186 (by decide) (by decide) (by simp [ep200StaircaseNat_v112]) hd757
    have hd1555 := hc 1196 1555 7456 (by decide) (by decide) (by simp [ep200StaircaseNat_v112]) hd1196
    have hd1802 := hc 1555 1802 7608 (by decide) (by decide) (by simp [ep200StaircaseNat_v112]) hd1555
    have hd1957 := hc 1802 1957 7693 (by decide) (by decide) (by simp [ep200StaircaseNat_v112]) hd1802
    have hd2000 := hc 1957 2000 7740 (by decide) (by decide) (by simp [ep200StaircaseNat_v112]) hd1957
    rw [← h1999_eq] at hd2000
    exact ⟨hd2000, hsurp_of_ge h_true hd2000 hle1⟩
  -- Part C: Certify `keep bin = false` on `S < 226` (`f`) and `S < 228` (`g`), and `sumB E_bug ≤ 655/100`
  have hdrop_of_ge100 : ∀ bin : Bin R, ofNat 100 ≤ bin.a * exc → keep bin = false := by
    intro bin hge
    cases hk : keep bin with
    | false => rfl
    | true =>
      have hlt := hkeep bin hk
      exact absurd hge ((lt_iff_le_not_le _ _).mp hlt).2
  have hdrop_pow8 : ∀ (F10 k_lo_n : Nat) (J : Nat → R) (S : Nat),
      301 + S ≤ F10 → 1000 * F10 ≤ 589319 →
      ofNat k_lo_n / ofNat 1000 ≤ J S →
      let d10k := 589319 - 1000 * F10
      let q := d10k / 10000; let r := d10k % 10000
      100000000 * pow8Nat 80000000 ≤ 2 ^ q * pow8Nat (80000000 + 691 * r) * 6 * k_lo_n * 23 →
      keep (v86_EI_bin O ln2 lnF J S) = false := by
    intro F10 k_lo_n J S hSF hF_ub hJ_lb d10k q r hnat_d
    have h10k_pos : (0 : R) < ofNat 10000 := ofNat_pos (by decide)
    have h1k_pos : (0 : R) < ofNat 1000 := ofNat_pos (by decide)
    have h10_pos : (0 : R) < ofNat 10 := ofNat_pos (by decide)
    have hkl_nn : (0 : R) ≤ ofNat k_lo_n / ofNat 1000 := by
      rw [div_eq_mul_inv]; exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos h1k_pos))
    apply hdrop_of_ge100
    simp only [v86_EI_bin]
    have hD8_pos : (0 : R) < ofNat 80000000 := ofNat_pos (by decide)
    have hD8_8_pos : (0 : R) < ofNat (pow8Nat 80000000) := by
      rw [pow8Nat_eq, ofNat_pow]; exact powR_pos hD8_pos 8
    have hF_le : (ofNat (301 + S) : R) / ofNat 10 ≤ ofNat F10 / ofNat 10 := by
      rw [div_eq_mul_inv (ofNat (301 + S)), div_eq_mul_inv (ofNat F10)]
      exact mul_le_mul_of_nonneg_right (ofNat_le_ofNat hSF) (le_of_lt (inv_pos h10_pos))
    have hdiff_ge : ofNat 589319 / ofNat 10000 - ofNat F10 / ofNat 10 ≤ O - ofNat (301 + S) / ofNat 10 :=
      sub_le_sub hO_lo hF_le
    have hF10k : (ofNat F10 : R) / ofNat 10 = ofNat (1000 * F10) / ofNat 10000 := by
      rw [ofNat_mul, show (ofNat 10000 : R) = ofNat 1000 * ofNat 10 by rw [← ofNat_mul],
          ← div_mul_div_eq _ _ _ _ (ne_of_lt h1k_pos).symm (ne_of_lt h10_pos).symm,
          div_eq_mul_inv (ofNat 1000), mul_inv_cancel _ (ne_of_lt h1k_pos).symm, one_mul]
    have hd10k_eq : 1000 * F10 + d10k = 589319 := by dsimp only [d10k]; omega
    have hqr_eq : d10k = 10000 * q + r := (Nat.div_add_mod d10k 10000).symm
    have hdiff_split : (ofNat 589319 : R) / ofNat 10000 - ofNat F10 / ofNat 10 = ofNat q + ofNat r / ofNat 10000 := by
      rw [hF10k, ← hd10k_eq, ofNat_add, div_eq_mul_inv _ (ofNat 10000), right_distrib,
          ← div_eq_mul_inv (ofNat (1000 * F10)), ← div_eq_mul_inv (ofNat d10k)]
      have hcan : (ofNat (1000 * F10) / ofNat 10000 : R) + ofNat d10k / ofNat 10000 -
          ofNat (1000 * F10) / ofNat 10000 = ofNat d10k / ofNat 10000 := by
        rw [sub_eq_add_neg, add_comm (ofNat (1000 * F10) / ofNat 10000), add_assoc, add_neg_cancel, add_zero]
      rw [hcan, hqr_eq, ofNat_add, ofNat_mul, div_eq_mul_inv _ (ofNat 10000), right_distrib,
          mul_comm (ofNat 10000), mul_assoc, mul_inv_cancel _ (ne_of_lt h10k_pos).symm, mul_one, ← div_eq_mul_inv]
    have hr_nn : (0 : R) ≤ ofNat r / ofNat 10000 := by
      rw [div_eq_mul_inv]; exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos h10k_pos))
    have hexp_r_lb : ofNat (pow8Nat (80000000 + 691 * r)) / ofNat (pow8Nat 80000000) ≤
        ExpField.exp ((ofNat r / ofNat 10000 : R) * ln2) := by
      have harg_ge := mul_le_mul_of_nonneg_left (le_of_lt hln2_lo) hr_nn
      have hx_nn : (0 : R) ≤ (ofNat r / ofNat 10000 : R) * (ofNat 691 / ofNat 1000) :=
        mul_nonneg _ _ hr_nn (by rw [div_eq_mul_inv]; exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos h1k_pos)))
      have hp8 := ExpField.exp_pos_ge_pow (by decide : 0 < 8) hx_nn
      have hbase : (1 : R) + (ofNat r / ofNat 10000 : R) * (ofNat 691 / ofNat 1000) / ofNat 8 =
          ofNat (80000000 + 691 * r) / ofNat 80000000 := by
        have h8_ne : (ofNat 8 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
        rw [ofNat_add, div_eq_mul_inv _ (ofNat 80000000), right_distrib, mul_inv_cancel _ (ne_of_lt hD8_pos).symm]
        congr 1
        rw [div_mul_div_eq _ _ _ _ (ne_of_lt h10k_pos).symm (ne_of_lt h1k_pos).symm,
            div_eq_mul_inv _ (ofNat 8), div_eq_mul_inv (ofNat r * ofNat 691), mul_assoc, ofNat_mul, mul_comm (ofNat 691)]
        congr 1
        have h1 := div_mul_div_eq (1 : R) 1 (ofNat 10000 * ofNat 1000) (ofNat 8)
          (ne_of_lt (mul_pos h10k_pos h1k_pos)).symm h8_ne
        rw [one_mul] at h1; rw [h1, ← ofNat_mul, ← ofNat_mul]
      rw [hbase, div_powR_eq _ _ (ne_of_lt hD8_pos).symm 8,
          ← ofNat_pow, ← ofNat_pow, ← pow8Nat_eq, ← pow8Nat_eq] at hp8
      exact le_trans _ _ _ hp8 (ExpField.exp_mono harg_ge)
    have hexp_lb : ofNat (2 ^ q) * (ofNat (pow8Nat (80000000 + 691 * r)) / ofNat (pow8Nat 80000000)) ≤
        ExpField.exp ((O - ofNat (301 + S) / ofNat 10) * ln2) := by
      have h1 := ExpField.exp_mono (mul_le_mul_of_nonneg_right hdiff_ge (le_of_lt hln2_pos))
      rw [hdiff_split, right_distrib, ExpField.exp_add, exp_nat_mul_ln2 hln2 q] at h1
      exact le_trans _ _ _ (mul_le_mul_of_nonneg_left hexp_r_lb (ofNat_le_ofNat (Nat.zero_le _))) h1
    have hprod_lb : ofNat (2 ^ q) * (ofNat (pow8Nat (80000000 + 691 * r)) / ofNat (pow8Nat 80000000)) *
        ofNat 6 * (ofNat k_lo_n / ofNat 1000) * exc ≤
        ExpField.exp ((O - ofNat (301 + S) / ofNat 10) * ln2) * ofNat 6 * J S * exc := by
      have h1 := mul_le_mul_of_nonneg_right hexp_lb (ofNat_le_ofNat (Nat.zero_le 6))
      have h2 := mul_le_mul h1 hJ_lb hkl_nn (mul_nonneg _ _ (ExpField.exp_nonneg _) (ofNat_le_ofNat (Nat.zero_le 6)))
      exact mul_le_mul_of_nonneg_right h2 hexc_nn
    have hden_pos : (0 : R) < ofNat 1000000 * ofNat (pow8Nat 80000000) :=
      mul_pos (ofNat_pos (by decide)) hD8_8_pos
    have hm := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (R := R) hnat_d) (le_of_lt (inv_pos hden_pos))
    have hL : (ofNat (100000000 * pow8Nat 80000000) : R) * (1 / (ofNat 1000000 * ofNat (pow8Nat 80000000))) =
        ofNat 100 := by
      rw [show (100000000 : Nat) = 100 * 1000000 by decide, ofNat_mul, ofNat_mul,
          mul_assoc (ofNat 100), mul_assoc (ofNat 100), mul_inv_cancel _ (ne_of_lt hden_pos).symm, mul_one]
    have hR : (ofNat (2 ^ q * pow8Nat (80000000 + 691 * r) * 6 * k_lo_n * 23) : R) *
        (1 / (ofNat 1000000 * ofNat (pow8Nat 80000000))) =
        ofNat (2 ^ q) * (ofNat (pow8Nat (80000000 + 691 * r)) / ofNat (pow8Nat 80000000)) *
        ofNat 6 * (ofNat k_lo_n / ofNat 1000) * exc := by
      dsimp only [exc]
      have hinv : (1 : R) / (ofNat 1000000 * ofNat (pow8Nat 80000000)) =
          (1 / ofNat 1000) * (1 / ofNat 1000) * (1 / ofNat (pow8Nat 80000000)) := by
        have h1 := div_mul_div_eq (1 : R) 1 (ofNat 1000) (ofNat 1000) (ne_of_lt h1k_pos).symm (ne_of_lt h1k_pos).symm
        have h2 := div_mul_div_eq (1 : R) 1 (ofNat 1000 * ofNat 1000) (ofNat (pow8Nat 80000000))
          (ne_of_lt (mul_pos h1k_pos h1k_pos)).symm (ne_of_lt hD8_8_pos).symm
        rw [one_mul] at h1 h2
        rw [show (ofNat 1000000 : R) = ofNat 1000 * ofNat 1000 by rw [← ofNat_mul], ← h2, ← h1]
      rw [ofNat_mul, ofNat_mul, ofNat_mul, ofNat_mul, hinv,
          div_eq_mul_inv (ofNat (pow8Nat (80000000 + 691 * r))),
          div_eq_mul_inv (ofNat k_lo_n), div_eq_mul_inv (ofNat 23)]
      have hre : ∀ a b c d e f g h : R,
          (a * b * c * d * e) * (f * g * h) = a * (b * h) * c * (d * f) * (e * g) :=
        fun a b c d e f g h => by ac_rfl
      exact hre _ _ _ _ _ _ _ _
    rw [hL, hR] at hm
    exact le_trans _ _ _ hm hprod_lb
  have hdrop_small : ∀ (J : Nat → R), (∀ S, (1 : R) ≤ J S) →
      ∀ S : Nat, S < 160 → keep (v86_EI_bin O ln2 lnF J S) = false := by
    intro J hJ S hS
    apply hdrop_of_ge100
    simp only [v86_EI_bin]
    have hdiff_ge12 : (ofNat 12 : R) ≤ O - ofNat (301 + S) / ofNat 10 := by
      have h10_pos : (0 : R) < ofNat 10 := ofNat_pos (by decide)
      have h10k_pos : (0 : R) < ofNat 10000 := ofNat_pos (by decide)
      have hF_le : (ofNat (301 + S) : R) / ofNat 10 ≤ ofNat 460 / ofNat 10 := by
        rw [div_eq_mul_inv (ofNat (301 + S)), div_eq_mul_inv (ofNat 460)]
        exact mul_le_mul_of_nonneg_right (ofNat_le_ofNat (by omega)) (le_of_lt (inv_pos h10_pos))
      have hsub := sub_le_sub hO_lo hF_le
      have h12 : (ofNat 12 : R) ≤ ofNat 589319 / ofNat 10000 - ofNat 460 / ofNat 10 := by
        have h460 : (ofNat 460 : R) / ofNat 10 = ofNat 460000 / ofNat 10000 := by
          rw [show (ofNat 460000 : R) = ofNat 1000 * ofNat 460 by rw [← ofNat_mul],
              show (ofNat 10000 : R) = ofNat 1000 * ofNat 10 by rw [← ofNat_mul],
              ← div_mul_div_eq _ _ _ _ (ne_of_lt (ofNat_pos (by decide))).symm (ne_of_lt h10_pos).symm,
              div_eq_mul_inv (ofNat 1000), mul_inv_cancel _ (ne_of_lt (ofNat_pos (by decide))).symm, one_mul]
        rw [h460, div_eq_mul_inv (ofNat 589319), div_eq_mul_inv (ofNat 460000), ← sub_mul,
            ← ofNat_sub_eq (by decide : 460000 ≤ 589319)]
        have hm := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (R := R) (show 12 * 10000 ≤ 589319 - 460000 by decide))
          (le_of_lt (inv_pos h10k_pos))
        rwa [ofNat_mul, mul_assoc, mul_inv_cancel _ (ne_of_lt h10k_pos).symm, mul_one] at hm
      exact le_trans _ _ _ h12 hsub
    have hexp_ge : (ofNat (2 ^ 12) : R) ≤ ExpField.exp ((O - ofNat (301 + S) / ofNat 10) * ln2) := by
      rw [← exp_nat_mul_ln2 hln2 12]
      exact ExpField.exp_mono (mul_le_mul_of_nonneg_right hdiff_ge12 (le_of_lt hln2_pos))
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hexp_ge (ofNat_le_ofNat (Nat.zero_le 6)))
      (hJ S) (le_of_lt zero_lt_one) (mul_nonneg _ _ (ExpField.exp_nonneg _) (ofNat_le_ofNat (Nat.zero_le 6)))) hexc_nn
    rw [mul_one] at h1
    have h100_le : (ofNat 100 : R) ≤ ofNat (2 ^ 12) * ofNat 6 * exc := by
      dsimp only [exc]
      have h1k_pos : (0 : R) < ofNat 1000 := ofNat_pos (by decide)
      have hm := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (R := R) dropped_bins_v112_cert.2.2) (le_of_lt (inv_pos h1k_pos))
      rw [ofNat_mul 100 1000, mul_assoc (ofNat 100), mul_inv_cancel _ (ne_of_lt h1k_pos).symm, mul_one,
          ofNat_mul, ofNat_mul] at hm
      rw [div_eq_mul_inv (ofNat 23)]
      have hre : ∀ a b c d : R, a * b * c * d = a * b * (c * d) := fun a b c d => by ac_rfl
      rwa [hre] at hm
    exact le_trans _ _ _ h100_le h1
  have hdrop_f226 : (rangeBins (v86_EI_bin O ln2 lnF kf) 0 226).filter keep = [] := by
    apply filter_nil_of_all_false
    intro x hx
    rcases (mem_rangeBins_iff _ 0 226 x).mp hx with ⟨S, hS, rfl⟩
    simp only [Nat.zero_add]
    by_cases h160 : S < 160
    · exact hdrop_small kf hkf_ge1 S h160
    · let k := (S - 160) / 2
      have hk33 : k < 33 := by dsimp only [k]; omega
      have hchk := List.all_eq_true.mp dropped_bins_v112_cert.1 k (List.mem_range.mpr hk33)
      unfold checkDroppedBandF_v112 at hchk
      simp only [decide_eq_true_eq] at hchk
      have hdk : 589319 - 1000 * (462 + 2 * k) = 127319 - 2000 * k := by omega
      apply hdrop_pow8 (462 + 2 * k) (kfLoTab_v112.getD k 0) kf S (by dsimp only [k]; omega) (by omega)
        (le_trans _ _ _ (hkf_lo_grid k (by omega)) (hkf_mono _ _ (by dsimp only [k]; omega)))
      simpa only [hdk] using hchk
  have hdrop_g228 : (rangeBins (v86_EI_bin O ln2 lnF kg) 0 228).filter keep = [] := by
    apply filter_nil_of_all_false
    intro x hx
    rcases (mem_rangeBins_iff _ 0 228 x).mp hx with ⟨S, hS, rfl⟩
    simp only [Nat.zero_add]
    by_cases h160 : S < 160
    · exact hdrop_small kg hkg_ge1 S h160
    · let k := (S - 160) / 2
      have hk34 : k < 34 := by dsimp only [k]; omega
      have hchk := List.all_eq_true.mp dropped_bins_v112_cert.2.1 k (List.mem_range.mpr hk34)
      unfold checkDroppedBandG_v112 at hchk
      simp only [decide_eq_true_eq] at hchk
      have hdk : 589319 - 1000 * (462 + 2 * k) = 127319 - 2000 * k := by omega
      apply hdrop_pow8 (462 + 2 * k) (kgLoTab_v112.getD k 0) kg S (by dsimp only [k]; omega) (by omega)
        (le_trans _ _ _ (hkg_lo_grid k (by omega)) (hkg_mono _ _ (by dsimp only [k]; omega)))
      simpa only [hdk] using hchk
  -- Upper bound `sumB E_bug ≤ 655 / 100`
  have hsumB_bug : sumB E_bug ≤ ofNat 655 / ofNat 100 := by
    have hband_ub : ∀ (J : Nat → R) (tab : List Nat) (k : Nat), k < 100 →
        J (161 + 2 * k) ≤ ofNat (tab.getD (k + 1) 0 + 1) / ofNat 1000 →
        (∀ S1 S2, S1 ≤ S2 → J S1 ≤ J S2) →
        sumB (rangeBins (v86_EI_bin O ln2 lnF J) (160 + 2 * k) 2) ≤
          ofNat (((tab.getD (k + 1) 0 + 1) * 2000 + (460 + 2 * k) - 1) / (460 + 2 * k)) / ofNat 1000000 := by
      intro J tab k hk hhi hmo
      have hterm_le : ∀ s, s < 2 →
          (v86_EI_bin O ln2 lnF J (160 + 2 * k + s)).b ≤
            (ofNat (tab.getD (k + 1) 0 + 1) / ofNat 1000 : R) * (1 / ofNat (460 + 2 * k)) := by
        intro s hs
        simp only [v86_EI_bin]
        have hJ_le : J (160 + 2 * k + s) ≤ ofNat (tab.getD (k + 1) 0 + 1) / ofNat 1000 :=
          le_trans _ _ _ (hmo _ _ (by omega)) hhi
        have hln_le : lnF (160 + 2 * k + s) ≤ (1 : R) / ofNat (460 + 2 * k) :=
          le_trans _ _ _ (hlnF_bounds (160 + 2 * k + s) (by omega)).2
            (inv_le_inv (ofNat_pos (by omega)) (ofNat_le_ofNat (by omega)))
        have hln_nn : (0 : R) ≤ lnF (160 + 2 * k + s) :=
          le_trans _ _ _ (le_of_lt (inv_pos (ofNat_pos (by omega)))) (hlnF_bounds (160 + 2 * k + s) (by omega)).1
        have hkh_nn : (0 : R) ≤ ofNat (tab.getD (k + 1) 0 + 1) / ofNat 1000 := by
          rw [div_eq_mul_inv]; exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos (ofNat_pos (by decide))))
        exact mul_le_mul hJ_le hln_le hln_nn hkh_nn
      have hsum2 : sumB (rangeBins (v86_EI_bin O ln2 lnF J) (160 + 2 * k) 2) ≤
          ofNat 2 * ((ofNat (tab.getD (k + 1) 0 + 1) / ofNat 1000 : R) * (1 / ofNat (460 + 2 * k))) := by
        simp only [rangeBins, sumB, List.foldr_cons, List.foldr_nil]
        have h2eq : ∀ x : R, ofNat 2 * x = x + (x + 0) := fun x => by
          simp only [ofNat, right_distrib, one_mul, zero_add, add_zero]
        rw [h2eq]
        have hadd := add_le_add (hterm_le 0 (by decide)) (add_le_add (hterm_le 1 (by decide)) (le_refl 0))
        simpa [Nat.add_assoc] using hadd
      have hceil_nat : (tab.getD (k + 1) 0 + 1) * 2000 ≤
          (((tab.getD (k + 1) 0 + 1) * 2000 + (460 + 2 * k) - 1) / (460 + 2 * k)) * (460 + 2 * k) := by
        have hd_pos : 0 < 460 + 2 * k := by omega
        have hmod := Nat.div_add_mod ((tab.getD (k + 1) 0 + 1) * 2000 + (460 + 2 * k) - 1) (460 + 2 * k)
        have hlt := Nat.mod_lt ((tab.getD (k + 1) 0 + 1) * 2000 + (460 + 2 * k) - 1) hd_pos
        rw [Nat.mul_comm] at hmod; omega
      have hden_pos : (0 : R) < ofNat 1000000 * ofNat (460 + 2 * k) :=
        mul_pos (ofNat_pos (by decide)) (ofNat_pos (by omega))
      have hm := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (R := R) hceil_nat) (le_of_lt (inv_pos hden_pos))
      have h1e6_ne : (ofNat 1000000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h1k_ne : (ofNat 1000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have hLk_ne : (ofNat (460 + 2 * k) : R) ≠ 0 := (ne_of_lt (ofNat_pos (by omega))).symm
      have hinv : (1 : R) / (ofNat 1000000 * ofNat (460 + 2 * k)) =
          (1 / ofNat 1000000) * (1 / ofNat (460 + 2 * k)) := by
        have := div_mul_div_eq (1 : R) 1 (ofNat 1000000) (ofNat (460 + 2 * k)) h1e6_ne hLk_ne
        simpa [one_mul] using this.symm
      have hL : (ofNat ((tab.getD (k + 1) 0 + 1) * 2000) : R) * (1 / (ofNat 1000000 * ofNat (460 + 2 * k))) =
          ofNat 2 * ((ofNat (tab.getD (k + 1) 0 + 1) / ofNat 1000 : R) * (1 / ofNat (460 + 2 * k))) := by
        rw [ofNat_mul, hinv, show (ofNat 2000 : R) = ofNat 2 * ofNat 1000 by rw [← ofNat_mul],
            show (ofNat 1000000 : R) = ofNat 1000 * ofNat 1000 by rw [← ofNat_mul]]
        have hinv2 : (1 : R) / (ofNat 1000 * ofNat 1000) = (1 / ofNat 1000) * (1 / ofNat 1000) := by
          have := div_mul_div_eq (1 : R) 1 (ofNat 1000) (ofNat 1000) h1k_ne h1k_ne
          simpa [one_mul] using this.symm
        rw [hinv2, div_eq_mul_inv (ofNat (tab.getD (k + 1) 0 + 1))]
        have hre : (ofNat (tab.getD (k + 1) 0 + 1) : R) * (ofNat 2 * ofNat 1000) *
            ((1 / ofNat 1000 * (1 / ofNat 1000)) * (1 / ofNat (460 + 2 * k))) =
            (ofNat 1000 * (1 / ofNat 1000)) *
            (ofNat 2 * (ofNat (tab.getD (k + 1) 0 + 1) * (1 / ofNat 1000) * (1 / ofNat (460 + 2 * k)))) := by ac_rfl
        rw [hre, mul_inv_cancel _ h1k_ne, one_mul]
      have hR : (ofNat ((((tab.getD (k + 1) 0 + 1) * 2000 + (460 + 2 * k) - 1) / (460 + 2 * k)) * (460 + 2 * k)) : R) *
          (1 / (ofNat 1000000 * ofNat (460 + 2 * k))) =
          ofNat (((tab.getD (k + 1) 0 + 1) * 2000 + (460 + 2 * k) - 1) / (460 + 2 * k)) / ofNat 1000000 := by
        rw [ofNat_mul, hinv, div_eq_mul_inv (ofNat (((tab.getD (k + 1) 0 + 1) * 2000 + (460 + 2 * k) - 1) / (460 + 2 * k)))]
        have hre : (ofNat (((tab.getD (k + 1) 0 + 1) * 2000 + (460 + 2 * k) - 1) / (460 + 2 * k)) : R) *
            ofNat (460 + 2 * k) * ((1 / ofNat 1000000) * (1 / ofNat (460 + 2 * k))) =
            (ofNat (460 + 2 * k) * (1 / ofNat (460 + 2 * k))) *
            (ofNat (((tab.getD (k + 1) 0 + 1) * 2000 + (460 + 2 * k) - 1) / (460 + 2 * k)) * (1 / ofNat 1000000)) := by ac_rfl
        rw [hre, mul_inv_cancel _ hLk_ne, one_mul]
      rw [hL, hR] at hm
      exact le_trans _ _ _ hsum2 hm
    have hfold_ub : ∀ (J : Nat → R) (tab : List Nat) (k0 n : Nat), k0 + n ≤ 100 →
        (∀ k, k < 100 → J (161 + 2 * k) ≤ ofNat (tab.getD (k + 1) 0 + 1) / ofNat 1000) →
        (∀ S1 S2, S1 ≤ S2 → J S1 ≤ J S2) →
        sumB (rangeBins (v86_EI_bin O ln2 lnF J) (160 + 2 * k0) (2 * n)) ≤
          ofNat ((List.range n).foldl (fun acc j =>
            let k := k0 + j
            let num := (tab.getD (k + 1) 0 + 1) * 2000
            let den := 460 + 2 * k
            acc + (num + den - 1) / den) 0) / ofNat 1000000 := by
      intro J tab k0 n
      induction n with
      | zero =>
        intro _ _ _
        show (0 : R) ≤ ofNat 0 / ofNat 1000000
        rw [ofNat, div_eq_mul_inv, zero_mul]; exact le_refl 0
      | succ n ih =>
        intro hn hhi hmo
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, rangeBins_split, sumB_append,
            List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            ofNat_add, div_eq_mul_inv _ (ofNat 1000000), right_distrib, ← div_eq_mul_inv, ← div_eq_mul_inv]
        have h1 := ih (by omega) hhi hmo
        have h2 := hband_ub J tab (k0 + n) (by omega) (hhi (k0 + n) (by omega)) hmo
        rw [show 160 + 2 * k0 + 2 * n = 160 + 2 * (k0 + n) by omega]
        exact add_le_add h1 h2
    have hbug_split : E_bug =
        (rangeBins (v86_EI_bin O ln2 lnF kf) 226 134).filter keep ++
        (rangeBins (v86_EI_bin O ln2 lnF kg) 228 132).filter keep := by
      dsimp only [E_bug, E_exact, v112_EI_bins_exact]
      rw [List.filter_append]
      have hf_eq : (rangeBins (v86_EI_bin O ln2 lnF kf) 0 360).filter keep =
          (rangeBins (v86_EI_bin O ln2 lnF kf) 226 134).filter keep := by
        rw [show (360 : Nat) = 226 + 134 by decide, rangeBins_split, Nat.zero_add,
            List.filter_append, hdrop_f226, List.nil_append]
      have hg_eq : (rangeBins (v86_EI_bin O ln2 lnF kg) 0 360).filter keep =
          (rangeBins (v86_EI_bin O ln2 lnF kg) 228 132).filter keep := by
        rw [show (360 : Nat) = 228 + 132 by decide, rangeBins_split, Nat.zero_add,
            List.filter_append, hdrop_g228, List.nil_append]
      rw [hf_eq, hg_eq]
    have hkf_nn : BinsNonneg (rangeBins (v86_EI_bin O ln2 lnF kf) 226 134) := fun x hx =>
      hE_nn x (List.mem_append_left _ (by
        rcases (mem_rangeBins_iff _ 226 134 x).mp hx with ⟨i, hi, rfl⟩
        exact (mem_rangeBins_iff _ 0 360 _).mpr ⟨226 + i, by omega, by simp⟩))
    have hkg_nn : BinsNonneg (rangeBins (v86_EI_bin O ln2 lnF kg) 228 132) := fun x hx =>
      hE_nn x (List.mem_append_right _ (by
        rcases (mem_rangeBins_iff _ 228 132 x).mp hx with ⟨i, hi, rfl⟩
        exact (mem_rangeBins_iff _ 0 360 _).mpr ⟨228 + i, by omega, by simp⟩))
    rw [hbug_split, sumB_append]
    have hstep1 := add_le_add (sumB_filter_le _ keep hkf_nn) (sumB_filter_le _ keep hkg_nn)
    have hf_ub := hfold_ub kf kfLoTab_v112 33 67 (by decide) hkf_hi_grid hkf_mono
    have hg_ub := hfold_ub kg kgLoTab_v112 34 66 (by decide) hkg_hi_grid hkg_mono
    have hsum_all : sumB (rangeBins (v86_EI_bin O ln2 lnF kf) 226 134) +
        sumB (rangeBins (v86_EI_bin O ln2 lnF kg) 228 132) ≤
        ofNat keptBugCeil1e6_v112 / ofNat 1000000 := by
      unfold keptBugCeil1e6_v112
      dsimp only
      rw [ofNat_add, div_eq_mul_inv (_ + _), right_distrib, ← div_eq_mul_inv, ← div_eq_mul_inv]
      exact add_le_add hf_ub hg_ub
    have h655 : (ofNat keptBugCeil1e6_v112 : R) / ofNat 1000000 ≤ ofNat 655 / ofNat 100 := by
      have h10k_ne : (ofNat 10000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h100_ne : (ofNat 100 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h655_eq : (ofNat 655 : R) / ofNat 100 = ofNat 6550000 / ofNat 1000000 := by
        rw [show (ofNat 6550000 : R) = ofNat 655 * ofNat 10000 by rw [← ofNat_mul],
            show (ofNat 1000000 : R) = ofNat 100 * ofNat 10000 by rw [← ofNat_mul],
            ← div_mul_div_eq _ _ _ _ h100_ne h10k_ne,
            div_eq_mul_inv (ofNat 10000), mul_inv_cancel _ h10k_ne, mul_one]
      rw [h655_eq, div_eq_mul_inv (ofNat keptBugCeil1e6_v112), div_eq_mul_inv (ofNat 6550000)]
      exact mul_le_mul_of_nonneg_right (ofNat_le_ofNat kept_bins_sumB_v112_cert) (le_of_lt (inv_pos (ofNat_pos (by decide))))
    exact le_trans _ _ _ hstep1 (le_trans _ _ _ hsum_all h655)
  have hE_bug_nn : BinsNonneg E_bug := fun bin hm => hE_nn bin (List.mem_filter.mp hm).1
  have hG1_bug_lt : G_op E_bug exc 1 < ofNat 999 / ofNat 1000 := by
    have h100_pos : (0 : R) < ofNat 100 := ofNat_pos (by decide)
    have h128_pos : (0 : R) < ofNat 128 := ofNat_pos (by decide)
    have h12800_pos : (0 : R) < ofNat 12800 := ofNat_pos (by decide)
    have h655_le_128 : (ofNat 655 : R) / ofNat 100 ≤ ofNat 128 := by
      have hm := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (R := R) (show 655 ≤ 128 * 100 by decide)) (le_of_lt (inv_pos h100_pos))
      rwa [ofNat_mul, mul_assoc, mul_inv_cancel _ (ne_of_lt h100_pos).symm, mul_one, ← div_eq_mul_inv] at hm
    have hexp_ge := ExpField.exp_neg_ge_pow (by decide : 0 < 128) h655_le_128
    have hpow_gt : (1 : R) / ofNat 1000 < powR ((1 : R) - (ofNat 655 / ofNat 100) / ofNat 128) 128 := by
      have hbase : (1 : R) - (ofNat 655 / ofNat 100) / ofNat 128 = ofNat (12800 - 655) / ofNat 12800 := by
        rw [ofNat_sub_eq (by decide : 655 ≤ 12800), div_eq_mul_inv _ (ofNat 12800), sub_mul,
            mul_inv_cancel _ (ne_of_lt h12800_pos).symm]
        congr 1
        rw [div_eq_mul_inv (ofNat 655), div_eq_mul_inv _ (ofNat 128), mul_assoc,
            show (ofNat 12800 : R) = ofNat 100 * ofNat 128 by rw [← ofNat_mul]]
        congr 1
        have := div_mul_div_eq (1 : R) 1 (ofNat 100) (ofNat 128) (ne_of_lt h100_pos).symm (ne_of_lt h128_pos).symm
        simpa [one_mul] using this
      rw [hbase, div_powR_eq _ _ (ne_of_lt h12800_pos).symm 128,
          ← ofNat_pow, ← ofNat_pow, ← pow128Nat_eq, ← pow128Nat_eq]
      have h128p_pos : (0 : R) < ofNat (pow128Nat 12800) := by
        rw [pow128Nat_eq, ofNat_pow]; exact powR_pos h12800_pos 128
      have h1000_pos : (0 : R) < ofNat 1000 := ofNat_pos (by decide)
      have hm := mul_lt_mul_of_pos_right (ofNat_lt_ofNat (R := R) buggy_655_cert) (inv_pos (mul_pos h1000_pos h128p_pos))
      have hinv : (1 : R) / (ofNat 1000 * ofNat (pow128Nat 12800)) =
          (1 / ofNat 1000) * (1 / ofNat (pow128Nat 12800)) := by
        have := div_mul_div_eq (1 : R) 1 (ofNat 1000) (ofNat (pow128Nat 12800))
          (ne_of_lt h1000_pos).symm (ne_of_lt h128p_pos).symm
        simpa [one_mul] using this.symm
      rw [hinv, ofNat_mul] at hm
      have hL : (ofNat (pow128Nat 12800) : R) * ((1 / ofNat 1000) * (1 / ofNat (pow128Nat 12800))) = 1 / ofNat 1000 := by
        have hre : (ofNat (pow128Nat 12800) : R) * ((1 / ofNat 1000) * (1 / ofNat (pow128Nat 12800))) =
            (ofNat (pow128Nat 12800) * (1 / ofNat (pow128Nat 12800))) * (1 / ofNat 1000) := by ac_rfl
        rw [hre, mul_inv_cancel _ (ne_of_lt h128p_pos).symm, one_mul]
      have hR : (ofNat 1000 * ofNat (pow128Nat (12800 - 655)) : R) *
          ((1 / ofNat 1000) * (1 / ofNat (pow128Nat 12800))) =
          ofNat (pow128Nat (12800 - 655)) / ofNat (pow128Nat 12800) := by
        have hre : (ofNat 1000 * ofNat (pow128Nat (12800 - 655)) : R) *
            ((1 / ofNat 1000) * (1 / ofNat (pow128Nat 12800))) =
            (ofNat 1000 * (1 / ofNat 1000)) *
            (ofNat (pow128Nat (12800 - 655)) * (1 / ofNat (pow128Nat 12800))) := by ac_rfl
        rw [hre, mul_inv_cancel _ (ne_of_lt h1000_pos).symm, one_mul, ← div_eq_mul_inv]
      rwa [hL, hR] at hm
    have h999 : (ofNat 999 : R) / ofNat 1000 = 1 - 1 / ofNat 1000 := by
      have h1000_ne : (ofNat 1000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h1eq : (ofNat 1 : R) = 1 := by simp only [ofNat, zero_add]
      have hsub : (ofNat 999 : R) = ofNat 1000 - 1 := by
        have := ofNat_sub_eq (R := R) (show 1 ≤ 1000 by decide); rwa [h1eq] at this
      rw [hsub, div_eq_mul_inv (ofNat 1000 - 1), sub_mul, mul_inv_cancel _ h1000_ne, one_mul]
    rw [h999]
    have hB1 := le_trans _ _ _ (B_op_le_sumB hE_bug_nn hexc_nn (le_refl 1)) hsumB_bug
    exact lt_of_le_of_lt (one_sub_exp_neg_mono hB1) (sub_lt_sub_left 1 (lt_of_lt_of_le hpow_gt hexp_ge))
  have hgap2 : ∀ h_t h_b : R, ofNat 1999 / ofNat 2000 ≤ h_t → h_b < ofNat 999 / ofNat 1000 →
      ofNat 2 * (1 - h_t) < 1 - h_b := by
    intro h_t h_b ht hb
    have h1eq : (ofNat 1 : R) = 1 := by simp only [ofNat, zero_add]
    have h1000_ne : (ofNat 1000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
    have h2_ne : (ofNat 2 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
    have hb_eq : (ofNat 999 : R) / ofNat 1000 = 1 - 1 / ofNat 1000 := by
      have hsub : (ofNat 999 : R) = ofNat 1000 - 1 := by
        have := ofNat_sub_eq (R := R) (show 1 ≤ 1000 by decide); rwa [h1eq] at this
      rw [hsub, div_eq_mul_inv (ofNat 1000 - 1), sub_mul, mul_inv_cancel _ h1000_ne, one_mul]
    rw [h1999_eq] at ht; rw [hb_eq] at hb
    have h1mt : 1 - h_t ≤ 1 / ofNat 2000 := by have := sub_le_sub_left 1 ht; rwa [sub_sub_self_eq] at this
    have h1mb : 1 / ofNat 1000 < 1 - h_b := by have := sub_lt_sub_left 1 hb; rwa [sub_sub_self_eq] at this
    have hprod : (ofNat 2 : R) * (1 / ofNat 2000) = 1 / ofNat 1000 := by
      rw [show (ofNat 2000 : R) = ofNat 2 * ofNat 1000 by rw [← ofNat_mul]]
      have hinv : (1 : R) / (ofNat 2 * ofNat 1000) = (1 / ofNat 2) * (1 / ofNat 1000) := by
        have := div_mul_div_eq (1 : R) 1 (ofNat 2) (ofNat 1000) h2_ne h1000_ne
        simpa [one_mul] using this.symm
      rw [hinv, ← mul_assoc, mul_inv_cancel _ h2_ne, one_mul]
    have hle := mul_le_mul_of_nonneg_left h1mt (ofNat_le_ofNat (Nat.zero_le 2))
    rw [hprod] at hle
    exact lt_of_le_of_lt hle h1mb
  refine ⟨htrue_iter, htrue_fix, ?_, ?_⟩
  · intro n hn
    have hblt := lt_of_le_of_lt (peelIter_le_step1 hE_bug_nn hexc_nn n hn) hG1_bug_lt
    exact ⟨hblt, hgap2 _ _ (htrue_iter n).1 hblt⟩
  · intro h_true h_bug h0 hle1 hfix_t hble1 hfix_b
    have hblt : h_bug < ofNat 999 / ofNat 1000 := by
      rw [← hfix_b]; exact lt_of_le_of_lt (G_op_mono hE_bug_nn hexc_nn hble1) hG1_bug_lt
    exact ⟨hblt, hgap2 h_true h_bug (htrue_fix h_true h0 hle1 hfix_t).1 hblt⟩

/-! ## Section 3: Tight Unit-Bridge & Stratified Reconciliation Certificates -/

/-- Structurally recursive binary exponentiation (`k` bit-fuel steps, zero well-founded
    recursion overhead) for fast zero-axiom kernel evaluation of large exact powers. -/
def fastPowAux (b : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | k + 1, e =>
    let half := fastPowAux b k (e / 2)
    if e % 2 = 0 then half * half else b * (half * half)

theorem fastPowAux_eq (b : Nat) : ∀ (k e : Nat), e < 2 ^ k → fastPowAux b k e = b ^ e := by
  intro k
  induction k with
  | zero =>
    intro e he
    have he0 : e = 0 := by simp at he; omega
    subst he0; rfl
  | succ k ih =>
    intro e he
    cases e with
    | zero => rfl
    | succ m =>
      simp only [fastPowAux]
      have hhalf : (m + 1) / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at he; omega
      rw [ih ((m + 1) / 2) hhalf]
      by_cases heven : (m + 1) % 2 = 0
      · simp only [heven, ↓reduceIte, ← Nat.pow_add]
        congr 1; omega
      · simp only [heven, ↓reduceIte, ← Nat.pow_add]
        rw [Nat.mul_comm b, ← Nat.pow_succ]
        congr 1; omega

/-- Exact `1/1000`-bit CurveSmash-to-complete-scalar-`Ir` unit bridge:
    `15.646 < log2(20,000 / 0.39) < 15.647`, tightening Sullivan's `FourGateTheorems.lean`
    `1/16`-bit bracket `[15.625, 15.6875]` by `62.5x`. -/
theorem curvesmash_unit_bridge_tight :
    (2 ^ 15646) * (39 ^ 1000) < (2000000 ^ 1000) ∧
    (2000000 ^ 1000) < (2 ^ 15647) * (39 ^ 1000) := by
  rw [← fastPowAux_eq 2 14 15646 (by decide),
      ← fastPowAux_eq 2 14 15647 (by decide),
      ← fastPowAux_eq 39 10 1000 (by decide),
      ← fastPowAux_eq 2000000 10 1000 (by decide)]
  decide

/-- Exact arithmetic certificates for the Stage-3 -> Stage-4 interface gap on our `EI`-only
    `v112` repair `D1` (`lf = lg = 66.25`, `exc = 0.047633`, `1 - h = 7.55780619e-4`,
    `log2 U'(54.4) - log2 R_core(D1) = 47.618007 - 44.414734 = 3.203273 > 3.203`):
      1. Legacy hardcoded `1 - 0.4 = 0.60` still inflates `D1`'s survival by `> 793x` (exact `793.88x`).
      2. Even with `EI` fixed, `D1` still exhibits a `> 9.2x` 2-core coverage deficit
         `U'(54.4) / R_core(D1) > 9.2` (since `(92/10)^1000 < 2^3203`). -/
theorem d1_vs_hardcoded_0p4_gap_cert :
    793 * 755780619 < 600000000000 ∧
    (92 ^ 1000) < (10 ^ 1000) * (2 ^ 3203) := by
  rw [← fastPowAux_eq 92 10 1000 (by decide),
      ← fastPowAux_eq 10 10 1000 (by decide),
      ← fastPowAux_eq 2 12 3203 (by decide)]
  decide

/-- Outward-rounded complete-scalar-`Ir` micro-bit ordering across all four reconciliation
    layers (`10^4` = 1 bit; `bridge_lo = 156460`, `bridge_hi = 156470` backed by
    `curvesmash_unit_bridge_tight`):
      - Layer 0 (buggy `75.x` frontier): `v112` `75.4613 < v85-6g 75.8756`
      - Layer 1 (our Stage-3 `EI`-only model-internal lower bounds): `v112 D1 76.7039 < v112 B1 76.7778 < v109 77.6379`
      - Layer 2 (Sullivan zero-`0.4` supercritical models): `v115 79.7990 < diag 79.9055 < v109 80.8090`
      - Layer 3 (external `1 EB` physical-memory quote): Paper I `97.8700` complete `Ir`. -/
theorem stratified_bn254_ledger_ordering :
    let bridgeLo := 156460
    let bridgeHi := 156470
    let v112_bug := 754613
    let v85_bug  := 758756
    let v112_D1  := 767039
    let v112_B1  := 767778
    let v109_ei  := 776379
    let sul_v115 := 797990
    let sul_diag := 799055
    let sul_v109 := 808090
    let ext_1eb  := 978700
    v112_bug < v85_bug ∧
    v85_bug < v112_D1 ∧
    v112_D1 < v112_B1 ∧
    v112_B1 < v109_ei ∧
    v109_ei < sul_v115 ∧
    sul_v115 < sul_diag ∧
    sul_diag < sul_v109 ∧
    v112_D1 + bridgeHi < sul_v115 + bridgeLo ∧
    sul_v115 + bridgeHi < sul_v109 + bridgeLo ∧
    sul_v109 + bridgeHi < ext_1eb := by
  decide

end H3Lean.V112AuditAndBridges
