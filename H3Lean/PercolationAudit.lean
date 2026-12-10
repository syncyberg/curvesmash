/-
  H3Lean/PercolationAudit.lean

  Formal verification of 2-core percolation / density-evolution operator theory
  and formal audit of the critical underflow-guard bug in soispoke v86
  `model_bn254_v6.py:965` (`EI`, commit `e0f264bfad067b5adcf4a8776a9e798e05732860`):

    1. Minimal `ExpField` extension of `LinOrdField` (`exp 0 = 1`, `exp (x+y) = exp x * exp y`,
       `∀ t, 1 + t ≤ exp t`), deriving pure-rational exponential sandwich bounds
       `(1 - x/m)^m ≤ exp(-x)` and `exp(-B) ≤ 1 / (1 + B/m)^m` with ZERO calculus.
    2. General 2-core density-evolution operator `G_op`, iteration `peelIter` from `h₀ = 1`,
       and surviving-column / net-surplus accounting `surplus_u`:
         - Monotonicity `G_op_mono` & antitone iteration `peelIter_antitone`
         - **Truncation Bias Theorem:** dropping nonnegative bins (`if C < 1e2`) strictly
           underestimates `h` and overestimates `1 - h` (non-conservative!)
         - **Conservative Bin-Coarsening Dominance Theorem**
         - **Barrier & 10-Step Staircase Fixed-Point Lower-Bound Theorems**
    3. **Certified BN254 v86 Stall Theorem & Two-Sided Separation** (kernel `decide` only):
         - Proves that for the true (untruncated) v86 `EI` operator at `lf = lg = 63.5`,
           `nf = 365.05`, `ng = 460.18`, `exc = 0.0394`, EVERY iterate `peelIter E_true exc n`
           AND EVERY fixed point `h* ∈ [0, 1]` satisfies:
             `h* ≥ 2499 / 2500`  and  `surplus_u ≤ 1576 / 10^8 < 2000 / 10^8 = 10 * TEXC_REL`
           triggering v86's own `stalls` flag!
         - Proves that for v86's buggy `C < 100` truncated operator (`∑ b_i ≤ 661/100`),
           EVERY iterate `n ≥ 1` and EVERY fixed point `h* ≤ 1` satisfies:
             `h* < 999 / 1000`  (i.e. `1 - h* > 1 / 1000 > 2.5 * (1 - h*_true)`),
           formally certifying the > 2.5× separation gap (exact numerical ratio 13.4×).
    4. **Formal Finite-Scale Extrapolation Soundness-Gap Theorem:**
         Proves that finite-scale empirical ladder verification (`2^20..2^28`, including
         strict monotonicity) cannot logically entail full-scale H3-a/b at `2^56` without
         an explicit distributional extrapolation hypothesis.

  Standalone, zero external dependencies (Lean 4.35.0 core only),
  zero `sorry`, zero `native_decide`, zero custom axioms.
-/

import H3Lean.ClassNumber

namespace H3Lean.PercolationAudit

open H3Lean.ClassNumber
open H3Lean.ClassNumber.LinOrdField

/-! ## Section 1: Minimal Ordered Exponential Field `ExpField` -/

/-- Minimal axiomatization of `(ℝ, +, *, ≤, exp)`: extends `LinOrdField` with ONLY
    `exp 0 = 1`, `exp (x + y) = exp x * exp y`, and the convexity inequality `1 + x ≤ exp x`. -/
class ExpField (R : Type) extends LinOrdField R where
  exp : R → R
  exp_zero : exp 0 = 1
  exp_add : ∀ x y : R, exp (x + y) = exp x * exp y
  exp_ge_one_add : ∀ x : R, 1 + x ≤ exp x

namespace ExpField

variable {R : Type} [ExpField R]

theorem exp_mul_exp_neg (x : R) : exp x * exp (-x) = 1 := by
  rw [← exp_add, add_neg_cancel, exp_zero]

theorem exp_neg_mul_exp (x : R) : exp (-x) * exp x = 1 := by
  rw [mul_comm, exp_mul_exp_neg]

theorem exp_ne_zero (x : R) : exp x ≠ 0 := by
  intro h
  have h1 := exp_mul_exp_neg x
  rw [h, zero_mul] at h1
  exact ne_of_lt zero_lt_one h1

theorem exp_neg (x : R) : exp (-x) = 1 / exp x := by
  have h1 := exp_mul_exp_neg x
  have h2 := congrArg (fun t => (1 / exp x) * t) h1
  rw [mul_one, ← mul_assoc, mul_comm (1 / exp x) (exp x), mul_inv_cancel (exp x) (exp_ne_zero x),
      one_mul] at h2
  exact h2

theorem exp_pos (x : R) : (0 : R) < exp x := by
  rcases le_total 0 x with hx | hx
  · have h1 : (1 : R) ≤ 1 + x := by
      simpa [add_zero] using add_le_add_left 0 x (1 : R) hx
    exact lt_of_lt_of_le zero_lt_one (le_trans _ _ _ h1 (exp_ge_one_add x))
  · have hnx : (0 : R) ≤ -x := by
      have := add_le_add_right (-x) hx
      rwa [add_neg_cancel, zero_add] at this
    have h1 : (1 : R) ≤ 1 + (-x) := by
      simpa [add_zero] using add_le_add_left 0 (-x) (1 : R) hnx
    have hpos : (0 : R) < exp (-x) := lt_of_lt_of_le zero_lt_one (le_trans _ _ _ h1 (exp_ge_one_add (-x)))
    have hinv : exp x = 1 / exp (-x) := by
      have := exp_neg (-x); rwa [neg_neg] at this
    rw [hinv]
    exact inv_pos hpos

theorem exp_nonneg (x : R) : (0 : R) ≤ exp x := le_of_lt (exp_pos x)

theorem exp_mono {x y : R} (h : x ≤ y) : exp x ≤ exp y := by
  have hsub : (0 : R) ≤ y - x := sub_nonneg_of_le h
  have h1 : (1 : R) ≤ 1 + (y - x) := by
    simpa [add_zero] using add_le_add_left 0 (y - x) (1 : R) hsub
  have hexp : (1 : R) ≤ exp (y - x) := le_trans _ _ _ h1 (exp_ge_one_add (y - x))
  have hm := mul_le_mul_of_nonneg_left hexp (exp_nonneg x)
  rw [mul_one, ← exp_add] at hm
  have heq : x + (y - x) = y := by
    rw [sub_eq_add_neg, add_comm y (-x), ← add_assoc, add_neg_cancel, zero_add]
  rwa [heq] at hm

theorem exp_le_one_of_nonpos {x : R} (hx : x ≤ 0) : exp x ≤ 1 := by
  have := exp_mono hx
  rwa [exp_zero] at this

theorem exp_powR (x : R) (n : Nat) : powR (exp x) n = exp (ofNat n * x) := by
  induction n with
  | zero => simp [powR, ofNat, zero_mul, exp_zero]
  | succ n ih =>
    rw [powR, ih, ← exp_add, ofNat, right_distrib, one_mul]

/-- Helper: `ofNat m * (a / ofNat m) = a` for `0 < m`. -/
theorem ofNat_mul_div_self {m : Nat} (hm : 0 < m) (a : R) :
    ofNat m * (a / ofNat m) = a := by
  have hne : (ofNat m : R) ≠ 0 := (ne_of_lt (ofNat_pos hm)).symm
  rw [div_eq_mul_inv, mul_comm a, ← mul_assoc, mul_inv_cancel _ hne, one_mul]

/-- Purely algebraic lower bound on `exp(-x)`: for any `m > 0` and `x ≤ m`,
    `0 ≤ 1 - x/m` and `(1 - x/m)^m ≤ exp(-x)`. -/
theorem exp_neg_ge_pow {m : Nat} (hm : 0 < m) {x : R} (hxm : x ≤ ofNat m) :
    powR ((1 : R) - x / ofNat m) m ≤ exp (-x) := by
  have hm_pos : (0 : R) < ofNat m := ofNat_pos hm
  have hxm_div : x / ofNat m ≤ 1 := by
    rw [div_eq_mul_inv]
    have h1 := mul_le_mul_of_nonneg_right hxm (le_of_lt (inv_pos hm_pos))
    rwa [mul_inv_cancel _ (ne_of_lt hm_pos).symm] at h1
  have hbase_nn : (0 : R) ≤ 1 - x / ofNat m := sub_nonneg_of_le hxm_div
  have hstep : (1 : R) - x / ofNat m ≤ exp (-(x / ofNat m)) := by
    rw [sub_eq_add_neg]; exact exp_ge_one_add (-(x / ofNat m))
  have hpow := powR_le_powR hbase_nn hstep m
  rw [exp_powR, mul_neg, ofNat_mul_div_self hm x] at hpow
  exact hpow

/-- Purely algebraic upper bound on `exp(-B)`: for any `m > 0` and `0 ≤ B`,
    `exp(-B) ≤ 1 / (1 + B/m)^m`. -/
theorem exp_neg_le_inv_pow {m : Nat} (hm : 0 < m) {B : R} (hB : (0 : R) ≤ B) :
    exp (-B) ≤ (1 : R) / powR ((1 : R) + B / ofNat m) m := by
  have hm_pos : (0 : R) < ofNat m := ofNat_pos hm
  have hBm_nn : (0 : R) ≤ B / ofNat m := by
    rw [div_eq_mul_inv]; exact mul_nonneg _ _ hB (le_of_lt (inv_pos hm_pos))
  have hbase_pos : (0 : R) < 1 + B / ofNat m :=
    lt_of_lt_of_le zero_lt_one (by simpa [add_zero] using add_le_add_left 0 (B / ofNat m) 1 hBm_nn)
  have hstep : (1 : R) + B / ofNat m ≤ exp (B / ofNat m) := exp_ge_one_add (B / ofNat m)
  have hpow : powR ((1 : R) + B / ofNat m) m ≤ exp B := by
    have hp := powR_le_powR (le_of_lt hbase_pos) hstep m
    rwa [exp_powR, ofNat_mul_div_self hm B] at hp
  rw [exp_neg]
  exact inv_le_inv (powR_pos hbase_pos m) hpow

/-- Purely algebraic lower bound on `exp(x)` for `x ≥ 0`: `(1 + x/m)^m ≤ exp(x)`. -/
theorem exp_pos_ge_pow {m : Nat} (hm : 0 < m) {x : R} (hx : (0 : R) ≤ x) :
    powR ((1 : R) + x / ofNat m) m ≤ exp x := by
  have hm_pos : (0 : R) < ofNat m := ofNat_pos hm
  have hxm_nn : (0 : R) ≤ x / ofNat m := by
    rw [div_eq_mul_inv]; exact mul_nonneg _ _ hx (le_of_lt (inv_pos hm_pos))
  have hbase_nn : (0 : R) ≤ 1 + x / ofNat m :=
    le_trans _ _ _ (le_of_lt zero_lt_one) (by simpa [add_zero] using add_le_add_left 0 (x / ofNat m) 1 hxm_nn)
  have hpow := powR_le_powR hbase_nn (exp_ge_one_add (x / ofNat m)) m
  rwa [exp_powR, ofNat_mul_div_self hm x] at hpow

/-- Purely algebraic upper bound on `exp(x)` for `x < m`: `exp(x) ≤ 1 / (1 - x/m)^m`. -/
theorem exp_pos_le_inv_pow {m : Nat} (hm : 0 < m) {x : R} (hxm : x < ofNat m) :
    exp x ≤ (1 : R) / powR ((1 : R) - x / ofNat m) m := by
  have hm_pos : (0 : R) < ofNat m := ofNat_pos hm
  have hxm_div : x / ofNat m < 1 := by
    rw [div_eq_mul_inv]
    have h1 := mul_lt_mul_of_pos_right hxm (inv_pos hm_pos)
    rwa [mul_inv_cancel _ (ne_of_lt hm_pos).symm] at h1
  have hbase_pos : (0 : R) < 1 - x / ofNat m := by
    rw [lt_iff_le_not_le] at hxm_div ⊢
    refine ⟨sub_nonneg_of_le hxm_div.1, fun hle => hxm_div.2 ?_⟩
    have := add_le_add_right (x / ofNat m) hle
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
    exact this
  have hpow : powR ((1 : R) - x / ofNat m) m ≤ exp (-x) := exp_neg_ge_pow hm (le_of_lt hxm)
  have hinv := inv_le_inv (powR_pos hbase_pos m) hpow
  have hexp_eq : (1 : R) / exp (-x) = exp x := by
    have h1 := exp_neg (-x); rw [neg_neg] at h1; exact h1.symm
  rwa [hexp_eq] at hinv

/-- Elementary logarithm bracket derived solely from `exp_ge_one_add`:
    if `0 < I`, `0 < F`, and `exp y = F / I`, then `(F - I) / F ≤ y ≤ (F - I) / I`. -/
theorem log_bounds_of_exp {I F y : R} (hI : (0 : R) < I) (hF : (0 : R) < F)
    (hexp : exp y = F / I) :
    (F - I) / F ≤ y ∧ y ≤ (F - I) / I := by
  have hI_ne : I ≠ 0 := (ne_of_lt hI).symm
  have hF_ne : F ≠ 0 := (ne_of_lt hF).symm
  constructor
  · have hneg_exp : exp (-y) = I / F := by
      rw [exp_neg, hexp]
      have hmul : (F / I) * (I / F) = 1 := by
        rw [div_eq_mul_inv F I, div_eq_mul_inv I F]
        have hre : F * (1 / I) * (I * (1 / F)) = (F * (1 / F)) * (I * (1 / I)) := by ac_rfl
        rw [hre, mul_inv_cancel F hF_ne, mul_inv_cancel I hI_ne, one_mul]
      have hstep := congrArg (fun t => (1 / (F / I)) * t) hmul
      have hFI_ne : F / I ≠ 0 := (ne_of_lt (div_pos hF hI)).symm
      rw [mul_one, ← mul_assoc, mul_comm (1 / (F / I)), mul_inv_cancel _ hFI_ne, one_mul] at hstep
      exact hstep.symm
    have h1 : 1 + (-y) ≤ I / F := by rw [← hneg_exp]; exact exp_ge_one_add (-y)
    have h2 : (F - I) / F = 1 - I / F := by
      rw [div_eq_mul_inv (F - I), sub_mul, mul_inv_cancel F hF_ne, ← div_eq_mul_inv]
    rw [h2]
    have h3 := add_le_add_right (y + -(I / F)) h1
    have hL : 1 + -y + (y + -(I / F)) = 1 - I / F := by
      rw [add_assoc 1 (-y), ← add_assoc (-y) y, neg_add_cancel, zero_add, ← sub_eq_add_neg]
    have hR : I / F + (y + -(I / F)) = y := by
      rw [add_comm y (-(I / F)), ← add_assoc, add_neg_cancel, zero_add]
    rwa [hL, hR] at h3
  · have h1 : 1 + y ≤ F / I := by rw [← hexp]; exact exp_ge_one_add y
    have h2 : (F - I) / I = F / I - 1 := by
      rw [div_eq_mul_inv (F - I), sub_mul, mul_inv_cancel I hI_ne, ← div_eq_mul_inv]
    rw [h2]
    have h3 := add_le_add_left (1 + y) (F / I) (-1 : R) h1
    rw [← add_assoc, neg_add_cancel, zero_add, add_comm (-1 : R), ← sub_eq_add_neg] at h3
    exact h3

/-- Every surviving-column term `1 - (1 + B) * exp(-B)` is nonnegative! -/
theorem one_sub_one_add_mul_exp_neg_nonneg (B : R) :
    (0 : R) ≤ 1 - (1 + B) * exp (-B) := by
  apply sub_nonneg_of_le
  have h1 : 1 + B ≤ exp B := exp_ge_one_add B
  have h2 := mul_le_mul_of_nonneg_right h1 (exp_nonneg (-B))
  rwa [exp_mul_exp_neg] at h2

end ExpField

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
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_le_add_left _ _ a (neg_le_neg h)

private theorem sub_lt_sub_left {R : Type} [LinOrdField R] (a : R) {b c : R} (h : b < c) :
    a - c < a - b := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact add_lt_add_left a (neg_lt_neg h)

private theorem sub_sub_self_eq {R : Type} [LinOrdField R] (a c : R) : a - (a - c) = c := by
  rw [sub_eq_add_neg a (a - c), sub_eq_add_neg a c, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]

/-! ## Section 2: General 2-Core Percolation Operator (`EI` Formalization) -/

/-- A prime-norm density bin `(a, b)` in v86's `EI` (lines 959–975):
    - `a = 2^(O - F) * 6 * J` (expected degree scaling per unit excess),
    - `b = J * ln(F / I)` (log-measure weight of the bin). -/
structure Bin (R : Type) where
  a : R
  b : R

section PercolationOp

variable {R : Type} [ExpField R]

open ExpField

def BinsNonneg (E : List (Bin R)) : Prop :=
  ∀ bin ∈ E, (0 : R) ≤ bin.a ∧ (0 : R) ≤ bin.b

def BinsPosA (E : List (Bin R)) : Prop :=
  ∀ bin ∈ E, (0 : R) < bin.a ∧ (0 : R) ≤ bin.b

theorem binsNonneg_of_posA {E : List (Bin R)} (h : BinsPosA E) : BinsNonneg E :=
  fun bin hmem => ⟨le_of_lt (h bin hmem).1, (h bin hmem).2⟩

/-- Exponent sum `B_E(exc, h) = ∑_{(a,b) ∈ E} b * exp(-a * exc * (1 - h))`. -/
def B_op (E : List (Bin R)) (exc h : R) : R :=
  E.foldr (fun bin acc => bin.b * exp (-(bin.a * exc * (1 - h))) + acc) 0

/-- Density-evolution operator `G_E(exc, h) = 1 - exp(-B_E(exc, h))` (v86 `EI` line 966). -/
def G_op (E : List (Bin R)) (exc h : R) : R :=
  1 - exp (-(B_op E exc h))

/-- Fixed-point peeling iteration `h_0 = 1`, `h_{n+1} = G_E(exc, h_n)` (v86 `EI` lines 967–971). -/
def peelIter (E : List (Bin R)) (exc : R) : Nat → R
  | 0 => 1
  | n + 1 => G_op E exc (peelIter E exc n)

/-- Surviving columns `cols_E(exc, h) = ∑ (b/a) * (1 - (1 + a*g) * exp(-a*g))` where `g = exc*(1-h)`
    (exact match to v86 `EI` line 975). -/
def cols_op (E : List (Bin R)) (exc h : R) : R :=
  let g := exc * (1 - h)
  E.foldr (fun bin acc =>
    let B := bin.a * g
    (bin.b / bin.a) * (1 - (1 + B) * exp (-B)) + acc) 0

/-- Net surviving row-column surplus `surplus_u(E, exc, h) = exc * (1 - h) - cols_E(exc, h)`
    (exact match to v86 `EI` line 976). -/
def surplus_u (E : List (Bin R)) (exc h : R) : R :=
  exc * (1 - h) - cols_op E exc h

/-- Sum of bin weights `∑_{(a,b) ∈ E} b`. -/
def sumB (E : List (Bin R)) : R :=
  E.foldr (fun bin acc => bin.b + acc) 0

theorem B_op_nil (exc h : R) : B_op ([] : List (Bin R)) exc h = 0 := rfl

theorem B_op_cons (bin : Bin R) (rest : List (Bin R)) (exc h : R) :
    B_op (bin :: rest) exc h = bin.b * exp (-(bin.a * exc * (1 - h))) + B_op rest exc h := rfl

theorem B_op_append (E1 E2 : List (Bin R)) (exc h : R) :
    B_op (E1 ++ E2) exc h = B_op E1 exc h + B_op E2 exc h := by
  induction E1 with
  | nil => simp [B_op_nil, zero_add]
  | cons x xs ih => simp only [List.cons_append, B_op_cons, ih, add_assoc]

theorem B_op_nonneg {E : List (Bin R)} (hE : BinsNonneg E) (exc h : R) :
    (0 : R) ≤ B_op E exc h := by
  induction E with
  | nil => exact le_refl 0
  | cons x xs ih =>
    rw [B_op_cons]
    have hx := hE x (List.Mem.head _)
    have hxs : BinsNonneg xs := fun y hy => hE y (List.Mem.tail _ hy)
    have hterm : (0 : R) ≤ x.b * exp (-(x.a * exc * (1 - h))) :=
      mul_nonneg _ _ hx.2 (exp_nonneg _)
    simpa [zero_add] using add_le_add hterm (ih hxs)

theorem B_op_le_sumB {E : List (Bin R)} (hE : BinsNonneg E) {exc h : R}
    (hexc : (0 : R) ≤ exc) (hh : h ≤ 1) :
    B_op E exc h ≤ sumB E := by
  induction E with
  | nil => exact le_refl 0
  | cons x xs ih =>
    rw [B_op_cons]
    show x.b * exp (-(x.a * exc * (1 - h))) + B_op xs exc h ≤ x.b + sumB xs
    have hx := hE x (List.Mem.head _)
    have hxs : BinsNonneg xs := fun y hy => hE y (List.Mem.tail _ hy)
    have hnn : (0 : R) ≤ x.a * exc * (1 - h) :=
      mul_nonneg _ _ (mul_nonneg _ _ hx.1 hexc) (sub_nonneg_of_le hh)
    have hneg : -(x.a * exc * (1 - h)) ≤ 0 := by
      have := add_le_add_right (-(x.a * exc * (1 - h))) hnn
      rwa [add_neg_cancel, zero_add] at this
    have hexp1 : exp (-(x.a * exc * (1 - h))) ≤ 1 := exp_le_one_of_nonpos hneg
    have hterm : x.b * exp (-(x.a * exc * (1 - h))) ≤ x.b := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hexp1 hx.2
    exact add_le_add hterm (ih hxs)

theorem B_op_mono {E : List (Bin R)} (hE : BinsNonneg E) {exc h1 h2 : R}
    (hexc : (0 : R) ≤ exc) (h12 : h1 ≤ h2) :
    B_op E exc h1 ≤ B_op E exc h2 := by
  induction E with
  | nil => exact le_refl 0
  | cons x xs ih =>
    rw [B_op_cons, B_op_cons]
    have hx := hE x (List.Mem.head _)
    have hxs : BinsNonneg xs := fun y hy => hE y (List.Mem.tail _ hy)
    have hdiff : (1 : R) - h2 ≤ 1 - h1 := by
      apply le_of_sub_nonneg
      have hre : (1 - h1) - (1 - h2) = h2 - h1 := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
            add_comm (-1 : R) h2, ← add_assoc, add_assoc 1 (-h1) h2]
        have h11 : (1 : R) + (-h1 + h2) + -1 = h2 + -h1 := by
          rw [add_comm (1 : R), add_assoc, add_neg_cancel, add_zero, add_comm]
        rw [h11, sub_eq_add_neg]
      rw [hre]; exact sub_nonneg_of_le h12
    have harg : -(x.a * exc * (1 - h1)) ≤ -(x.a * exc * (1 - h2)) := by
      have hmul := mul_le_mul_of_nonneg_left hdiff (mul_nonneg _ _ hx.1 hexc)
      apply le_of_sub_nonneg
      have hre : -(x.a * exc * (1 - h2)) - -(x.a * exc * (1 - h1)) =
          x.a * exc * (1 - h1) - x.a * exc * (1 - h2) := by
        rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
      rw [hre]; exact sub_nonneg_of_le hmul
    have hterm := mul_le_mul_of_nonneg_left (exp_mono harg) hx.2
    exact add_le_add hterm (ih hxs)

/-- Monotonicity of `1 - exp(-B)` in `B`. -/
theorem one_sub_exp_neg_mono {B1 B2 : R} (h : B1 ≤ B2) :
    (1 : R) - exp (-B1) ≤ 1 - exp (-B2) :=
  sub_le_sub_left 1 (exp_mono (neg_le_neg h))

theorem G_op_le_one (E : List (Bin R)) (exc h : R) : G_op E exc h ≤ 1 := by
  unfold G_op
  exact le_of_lt (sub_lt_self_of_pos (exp_pos _))

theorem G_op_nonneg {E : List (Bin R)} (hE : BinsNonneg E) (exc h : R) :
    (0 : R) ≤ G_op E exc h := by
  have hB : (0 : R) ≤ B_op E exc h := B_op_nonneg hE exc h
  have h1 := one_sub_exp_neg_mono hB
  rw [neg_zero, exp_zero, sub_self] at h1
  exact h1

/-- **Monotonicity of the 2-Core Operator `G_E`:** `h₁ ≤ h₂ → G_E(exc, h₁) ≤ G_E(exc, h₂)`. -/
theorem G_op_mono {E : List (Bin R)} (hE : BinsNonneg E) {exc h1 h2 : R}
    (hexc : (0 : R) ≤ exc) (h12 : h1 ≤ h2) :
    G_op E exc h1 ≤ G_op E exc h2 :=
  one_sub_exp_neg_mono (B_op_mono hE hexc h12)

/-- **Antitonicity of Peeling Iteration from `h_0 = 1`:** `h_{n+1} ≤ h_n ≤ 1`. -/
theorem peelIter_antitone {E : List (Bin R)} (hE : BinsNonneg E) {exc : R} (hexc : (0 : R) ≤ exc) :
    ∀ n : Nat, peelIter E exc (n + 1) ≤ peelIter E exc n
  | 0 => G_op_le_one E exc 1
  | n + 1 => G_op_mono hE hexc (peelIter_antitone hE hexc n)

theorem peelIter_le_one {E : List (Bin R)} (hE : BinsNonneg E) {exc : R} (hexc : (0 : R) ≤ exc) :
    ∀ n : Nat, peelIter E exc n ≤ 1
  | 0 => le_refl 1
  | n + 1 => le_trans _ _ _ (peelIter_antitone hE hexc n) (peelIter_le_one hE hexc n)

theorem peelIter_le_step1 {E : List (Bin R)} (hE : BinsNonneg E) {exc : R} (hexc : (0 : R) ≤ exc) :
    ∀ n : Nat, 1 ≤ n → peelIter E exc n ≤ peelIter E exc 1
  | 0, h => by omega
  | 1, _ => le_refl _
  | n + 2, _ => le_trans _ _ _ (peelIter_antitone hE hexc (n + 1)) (peelIter_le_step1 hE hexc (n + 1) (by omega))

/-- **Operator Dominance Theorem:** if `B_op E1 exc h ≤ B_op E2 exc h` for all `h ≤ 1`,
    then `peelIter E1 exc n ≤ peelIter E2 exc n` for ALL `n : Nat`. -/
theorem peelIter_le_of_B_le {E1 E2 : List (Bin R)} (hE1 : BinsNonneg E1) (hE2 : BinsNonneg E2)
    {exc : R} (hexc : (0 : R) ≤ exc)
    (hdom : ∀ h : R, h ≤ 1 → B_op E1 exc h ≤ B_op E2 exc h) :
    ∀ n : Nat, peelIter E1 exc n ≤ peelIter E2 exc n
  | 0 => le_refl 1
  | n + 1 =>
    have ih := peelIter_le_of_B_le hE1 hE2 hexc hdom n
    have hle1 := peelIter_le_one hE1 hexc n
    le_trans _ (G_op E2 exc (peelIter E1 exc n)) _
      (one_sub_exp_neg_mono (hdom _ hle1))
      (G_op_mono hE2 hexc ih)

/-- **Antitonicity of `B_op` in excess `exc`:** for `h ≤ 1` and `exc₁ ≤ exc₂`,
    lower excess produces a larger peeling exponent `B_E(exc₂, h) ≤ B_E(exc₁, h)`. -/
theorem B_op_antitone_exc {E : List (Bin R)} (hE : BinsNonneg E) {exc1 exc2 h : R}
    (hexc : exc1 ≤ exc2) (hh : h ≤ 1) :
    B_op E exc2 h ≤ B_op E exc1 h := by
  induction E with
  | nil => exact le_refl 0
  | cons x xs ih =>
    rw [B_op_cons, B_op_cons]
    have hx := hE x (List.Mem.head _)
    have hxs : BinsNonneg xs := fun y hy => hE y (List.Mem.tail _ hy)
    have h1mh : (0 : R) ≤ 1 - h := sub_nonneg_of_le hh
    have hmul : x.a * exc1 * (1 - h) ≤ x.a * exc2 * (1 - h) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexc hx.1) h1mh
    have hterm := mul_le_mul_of_nonneg_left (exp_mono (neg_le_neg hmul)) hx.2
    exact add_le_add hterm (ih hxs)

/-- **Antitonicity of `G_op` in excess `exc`:** `exc₁ ≤ exc₂ → G_E(exc₂, h) ≤ G_E(exc₁, h)` for `h ≤ 1`. -/
theorem G_op_antitone_exc {E : List (Bin R)} (hE : BinsNonneg E) {exc1 exc2 h : R}
    (hexc : exc1 ≤ exc2) (hh : h ≤ 1) :
    G_op E exc2 h ≤ G_op E exc1 h :=
  one_sub_exp_neg_mono (B_op_antitone_exc hE hexc hh)

/-- **Antitonicity of `peelIter` in excess `exc`:** lowering excess monotonically raises every iterate `h_n`. -/
theorem peelIter_antitone_exc {E : List (Bin R)} (hE : BinsNonneg E) {exc1 exc2 : R}
    (h1nn : (0 : R) ≤ exc1) (hexc : exc1 ≤ exc2) :
    ∀ n : Nat, peelIter E exc2 n ≤ peelIter E exc1 n
  | 0 => le_refl 1
  | n + 1 =>
    have h2nn : (0 : R) ≤ exc2 := le_trans _ _ _ h1nn hexc
    have ih := peelIter_antitone_exc hE h1nn hexc n
    have hle1 := peelIter_le_one hE h2nn n
    le_trans _ (G_op E exc1 (peelIter E exc2 n)) _
      (G_op_antitone_exc hE hexc hle1)
      (G_op_mono hE h1nn ih)

/-- **TRUNCATION BIAS THEOREM (Formal Proof that `if C < 1e2` is Non-Conservative):**
    Filtering out ANY subset of nonnegative bins from `E` (such as `model_bn254_v6.py:966`
    dropping every bin with `C = a * exc ≥ 100`) monotonically lowers (`≤`) `B_op`, `G_op`,
    and `peelIter E exc n` for EVERY `n : Nat`, and therefore weakly inflates `1 - h_n`! -/
theorem truncation_bias_theorem (E : List (Bin R)) (keep : Bin R → Bool)
    (hE : BinsNonneg E) {exc : R} (hexc : (0 : R) ≤ exc) :
    (∀ h, G_op (E.filter keep) exc h ≤ G_op E exc h) ∧
    (∀ n, peelIter (E.filter keep) exc n ≤ peelIter E exc n) ∧
    (∀ n, 1 - peelIter E exc n ≤ 1 - peelIter (E.filter keep) exc n) := by
  have hB : ∀ h, B_op (E.filter keep) exc h ≤ B_op E exc h := by
    intro h
    induction E with
    | nil => exact le_refl 0
    | cons x xs ih =>
      have hx := hE x (List.Mem.head _)
      have hxs : BinsNonneg xs := fun y hy => hE y (List.Mem.tail _ hy)
      have hterm : (0 : R) ≤ x.b * exp (-(x.a * exc * (1 - h))) :=
        mul_nonneg _ _ hx.2 (exp_nonneg _)
      cases hk : keep x with
      | true =>
        simp only [List.filter_cons, hk, ↓reduceIte, B_op_cons]
        exact add_le_add_left _ _ _ (ih hxs)
      | false =>
        simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte, B_op_cons]
        have h0 := add_le_add hterm (ih hxs)
        rwa [zero_add] at h0
  have hEf : BinsNonneg (E.filter keep) := fun bin hm => hE bin (List.mem_filter.mp hm).1
  have hiter : ∀ n, peelIter (E.filter keep) exc n ≤ peelIter E exc n :=
    peelIter_le_of_B_le hEf hE hexc (fun h _ => hB h)
  exact ⟨fun h => one_sub_exp_neg_mono (hB h), hiter, fun n => sub_le_sub_left 1 (hiter n)⟩

/-- **Conservative Bin-Coarsening Lemma:**
    If a group `G` of fine bins satisfies `∀ x ∈ G, x.a ≤ A_hi ∧ 0 ≤ x.b` and `B_lo ≤ sumB G`,
    then for every `exc ≥ 0` and `h ≤ 1`, the single coarse bin `(A_hi, B_lo)` conservatively
    lower-bounds `B_op G exc h`! -/
theorem coarse_bin_le_group (G : List (Bin R)) (A_hi B_lo exc h : R)
    (hexc : (0 : R) ≤ exc) (hh : h ≤ 1)
    (ha : ∀ x ∈ G, x.a ≤ A_hi) (hb : ∀ x ∈ G, (0 : R) ≤ x.b) (hsum : B_lo ≤ sumB G) :
    B_lo * exp (-(A_hi * exc * (1 - h))) ≤ B_op G exc h := by
  have h1 : B_lo * exp (-(A_hi * exc * (1 - h))) ≤ sumB G * exp (-(A_hi * exc * (1 - h))) :=
    mul_le_mul_of_nonneg_right hsum (exp_nonneg _)
  have h2 : sumB G * exp (-(A_hi * exc * (1 - h))) ≤ B_op G exc h := by
    clear h1 hsum
    induction G with
    | nil => simp [sumB, B_op_nil, zero_mul]; exact le_refl 0
    | cons x xs ih =>
      show (x.b + sumB xs) * exp (-(A_hi * exc * (1 - h))) ≤
        x.b * exp (-(x.a * exc * (1 - h))) + B_op xs exc h
      rw [right_distrib]
      have hxa : x.a ≤ A_hi := ha x (List.Mem.head _)
      have hxb : (0 : R) ≤ x.b := hb x (List.Mem.head _)
      have hmul_nn : (0 : R) ≤ exc * (1 - h) := mul_nonneg _ _ hexc (sub_nonneg_of_le hh)
      have hle_mul : x.a * (exc * (1 - h)) ≤ A_hi * (exc * (1 - h)) :=
        mul_le_mul_of_nonneg_right hxa hmul_nn
      have harg : -(A_hi * exc * (1 - h)) ≤ -(x.a * exc * (1 - h)) := by
        rw [mul_assoc A_hi, mul_assoc x.a]
        apply le_of_sub_nonneg
        have hre : -(x.a * (exc * (1 - h))) - -(A_hi * (exc * (1 - h))) =
            A_hi * (exc * (1 - h)) - x.a * (exc * (1 - h)) := by
          rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
        rw [hre]; exact sub_nonneg_of_le hle_mul
      have hhead := mul_le_mul_of_nonneg_left (exp_mono harg) hxb
      have htail := ih (fun y hy => ha y (List.Mem.tail _ hy)) (fun y hy => hb y (List.Mem.tail _ hy))
      exact add_le_add hhead htail
  exact le_trans _ _ _ h1 h2

/-- **Barrier Lower-Bound Theorem (for peeling iterates from `h_0 = 1`):**
    If `h_lb ≤ 1` and `h_lb ≤ G_E(exc, h_lb)`, then `h_lb ≤ peelIter E exc n` for ALL `n : Nat`. -/
theorem barrier_iter_lb {E : List (Bin R)} (hE : BinsNonneg E) {exc h_lb : R}
    (hexc : (0 : R) ≤ exc) (hle1 : h_lb ≤ 1) (hbar : h_lb ≤ G_op E exc h_lb) :
    ∀ n : Nat, h_lb ≤ peelIter E exc n
  | 0 => hle1
  | n + 1 => le_trans _ (G_op E exc h_lb) _ hbar (G_op_mono hE hexc (barrier_iter_lb hE hexc hle1 hbar n))

/-- **Staircase Fixed-Point Lower-Bound Theorem (for ALL fixed points on `[0, 1]`):**
    Given any chain `c_0 → c_1 → ... → c_m` with `c_{k+1} ≤ G_E(exc, c_k)`, EVERY `h*`
    satisfying `c_0 ≤ h*` and `G_E(exc, h*) ≤ h*` (in particular EVERY fixed point
    `G_E(exc, h*) = h*` with `c_0 ≤ h*`) MUST satisfy `c_m ≤ h*`! -/
theorem staircase_fixpoint_lb {E : List (Bin R)} (hE : BinsNonneg E) {exc : R}
    (hexc : (0 : R) ≤ exc) :
    ∀ (steps : List (R × R)) (c_cur c_end h_star : R),
      (∀ p ∈ steps, p.2 ≤ G_op E exc p.1) →
      (match steps with
       | [] => c_cur = c_end
       | (a, b) :: rest => a = c_cur ∧
           (∀ i : Nat, (hi : i + 1 < ( (a, b) :: rest ).length) →
             ((a, b) :: rest)[i + 1].1 = ((a, b) :: rest)[i].2) ∧
           (((a, b) :: rest).getLast (by simp)).2 = c_end) →
      c_cur ≤ h_star →
      G_op E exc h_star ≤ h_star →
      c_end ≤ h_star := by
  intro steps
  induction steps with
  | nil =>
    intro c_cur c_end h_star _ hch hle _
    subst hch; exact hle
  | cons p rest ih =>
    intro c_cur c_end h_star hstep hch hle hfix
    rcases p with ⟨a, b⟩
    rcases hch with ⟨ha, hlink, hlast⟩
    subst ha
    have hb_le_h : b ≤ h_star :=
      le_trans _ (G_op E exc a) _ (hstep (a, b) (List.Mem.head _))
        (le_trans _ (G_op E exc h_star) _ (G_op_mono hE hexc hle) hfix)
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      subst hlast; exact hb_le_h
    | cons q rest' =>
      apply ih b c_end h_star (fun x hx => hstep x (List.Mem.tail _ hx))
      · refine ⟨?_, ?_, ?_⟩
        · have h0 := hlink 0 (by simp)
          simpa using h0
        · intro i hi
          have hi' : (i + 1) + 1 < ((a, b) :: q :: rest').length := by
            simp at hi ⊢; omega
          have hl := hlink (i + 1) hi'
          simpa using hl
        · simpa using hlast
      · exact hb_le_h
      · exact hfix

/-- **Surviving-Column Nonnegativity & Surplus Bound:**
    Every term of `cols_op` is nonnegative, so `surplus_u E exc h ≤ exc * (1 - h)`. -/
theorem cols_op_nonneg {E : List (Bin R)} (hE : BinsPosA E) {exc h : R}
    (hexc : (0 : R) ≤ exc) (hh : h ≤ 1) :
    (0 : R) ≤ cols_op E exc h := by
  induction E with
  | nil => exact le_refl 0
  | cons x xs ih =>
    have hx := hE x (List.Mem.head _)
    have hxs : BinsPosA xs := fun y hy => hE y (List.Mem.tail _ hy)
    have hg : (0 : R) ≤ exc * (1 - h) := mul_nonneg _ _ hexc (sub_nonneg_of_le hh)
    have hB : (0 : R) ≤ x.a * (exc * (1 - h)) := mul_nonneg _ _ (le_of_lt hx.1) hg
    have hba : (0 : R) ≤ x.b / x.a := by
      rw [div_eq_mul_inv]; exact mul_nonneg _ _ hx.2 (le_of_lt (inv_pos hx.1))
    have hterm : (0 : R) ≤ (x.b / x.a) * (1 - (1 + x.a * (exc * (1 - h))) * exp (-(x.a * (exc * (1 - h))))) :=
      mul_nonneg _ _ hba (one_sub_one_add_mul_exp_neg_nonneg _)
    show (0 : R) ≤ (x.b / x.a) * (1 - (1 + x.a * (exc * (1 - h))) * exp (-(x.a * (exc * (1 - h))))) + cols_op xs exc h
    simpa [zero_add] using add_le_add hterm (ih hxs)

theorem surplus_u_le_g {E : List (Bin R)} (hE : BinsPosA E) {exc h : R}
    (hexc : (0 : R) ≤ exc) (hh : h ≤ 1) :
    surplus_u E exc h ≤ exc * (1 - h) := by
  unfold surplus_u
  have hc := cols_op_nonneg hE hexc hh
  apply le_of_sub_nonneg
  rw [sub_sub_self_eq]; exact hc

end PercolationOp

/-! ## Section 3: Certified BN254 v86 Stall Theorem & Two-Sided Separation -/

/-- Exact fast squaring helpers for kernel `decide` (4 squarings for `^16`, 7 for `^128`). -/
def pow16Nat (x : Nat) : Nat :=
  let x2 := x * x
  let x4 := x2 * x2
  let x8 := x4 * x4
  x8 * x8

def pow128Nat (x : Nat) : Nat :=
  let x16 := pow16Nat x
  let x32 := x16 * x16
  let x64 := x32 * x32
  x64 * x64

theorem pow16Nat_eq (x : Nat) : pow16Nat x = x ^ 16 := by
  unfold pow16Nat
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  ac_rfl

theorem pow128Nat_eq (x : Nat) : pow128Nat x = x ^ 128 := by
  unfold pow128Nat
  rw [pow16Nat_eq]
  have h32 : x ^ 16 * x ^ 16 = x ^ 32 := by rw [← Nat.pow_add]
  have h64 : x ^ 32 * x ^ 32 = x ^ 64 := by rw [← Nat.pow_add]
  have h128 : x ^ 64 * x ^ 64 = x ^ 128 := by rw [← Nat.pow_add]
  dsimp only
  rw [h32, h64, h128]

/-- **40 Conservative Half-Bit Super-Bins on `[43.5, 63.5]`** for BN254 v86's exact operating point
    `(lf = lg = 63.5, nf = 365.05, ng = 460.18)`:
    each pair `(a_hi, b_lo_1e5)` satisfies `a_hi ≥ 1.001 * max(a_i)` and
    `b_lo_1e5 / 10^5 ≤ 0.999 * ∑ b_i` over the 10 fine `0.1`-bit bins (`f` and `g` sides)
    in `[43.5 + 0.5k, 44.0 + 0.5k]`. -/
def bn254SuperBinsNat : List (Nat × Nat) :=
  [ (407490, 18587), (295316, 18812), (214019, 19042), (155100, 19277),
    (112400, 19517), ( 81455, 19762), ( 59028, 20013), ( 42776, 20268),
    ( 30998, 20529), ( 22463, 20796), ( 16278, 21068), ( 11795, 21345),
    (  8547, 21628), (  6194, 21917), (  4488, 22211), (  3252, 22511),
    (  2357, 22818), (  1708, 23130), (  1237, 23448), (   897, 23773),
    (   650, 24104), (   471, 24442), (   341, 24786), (   247, 25136),
    (   179, 25494), (   130, 25858), (    94, 26229), (    69, 26607),
    (    50, 26992), (    36, 27385), (    26, 27785), (    19, 28193),
    (    14, 28608), (    10, 29031), (     8, 29462), (     6, 29901),
    (     4, 30349), (     3, 30804), (     2, 31268), (     2, 31741) ]

/-- Realization of `(a_hi, b_lo_1e5)` as `Bin R` in any `ExpField R` (`b = b_lo_1e5 / 10^5`). -/
def natPairToBin {R : Type} [LinOrdField R] (p : Nat × Nat) : Bin R :=
  ⟨ofNat p.1, ofNat p.2 / ofNat 100000⟩

def bn254SuperBins (R : Type) [LinOrdField R] : List (Bin R) :=
  bn254SuperBinsNat.map natPairToBin

theorem bn254SuperBins_nonneg (R : Type) [ExpField R] : BinsNonneg (bn254SuperBins R) := by
  intro bin hmem
  rcases List.mem_map.mp hmem with ⟨p, _, rfl⟩
  refine ⟨ofNat_le_ofNat (Nat.zero_le p.1), ?_⟩
  show (0 : R) ≤ ofNat p.2 / ofNat 100000
  rw [div_eq_mul_inv]
  exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le p.2)) (le_of_lt (inv_pos (ofNat_pos (by decide))))

/-- Pure `Nat` lower-bound numerator for `B_super(exc = 197/5000, h = 1 - 1/d)` scaled by
    `10^5 * (80000 * d)^16`. Drops any bin with `197 * a > 80000 * d` (sound, since `b * exp > 0`). -/
def sumCertNum (d : Nat) (bins : List (Nat × Nat)) : Nat :=
  let D := 80000 * d
  bins.foldr (fun p acc => (if 197 * p.1 ≤ D then p.2 * pow16Nat (D - 197 * p.1) else 0) + acc) 0

/-- Pure `Nat` check certifying `1 - 1/d_next ≤ G_super(394/10000, 1 - 1/d_cur)`. -/
def checkStepNat (d_cur d_next B_1000 : Nat) : Bool :=
  let D := 80000 * d_cur
  decide (B_1000 * 100 * pow16Nat D ≤ sumCertNum d_cur bn254SuperBinsNat) &&
  decide (d_next * pow128Nat 128000 ≤ pow128Nat (128000 + B_1000))

/-- 10-step certified staircase from `d = 1` (`h = 0`) to `d = 2500` (`h = 2499/2500`)! -/
def bn254StaircaseNat : List (Nat × Nat × Nat) :=
  [ (   1,    8, 2263),
    (   8,   49, 4013),
    (  49,  192, 5425),
    ( 192,  498, 6418),
    ( 498,  933, 7079),
    ( 933, 1388, 7499),
    (1388, 1776, 7760),
    (1776, 2065, 7920),
    (2065, 2263, 8017),
    (2263, 2500, 8075) ]

/-- Kernel-verified certificate for all 10 staircase steps (`decide` ONLY, zero `native_decide`!). -/
theorem bn254Staircase_cert :
    bn254StaircaseNat.all (fun t => checkStepNat t.1 t.2.1 t.2.2) = true := by
  decide

/-- Kernel-verified certificate for v86's buggy `C < 100` operator upper bound (`1 - h > 1/1000`):
    `1000 * (12800 - 661)^128 > 12800^128`. -/
theorem bn254Buggy_cert :
    pow128Nat 12800 < 1000 * pow128Nat (12800 - 661) := by
  decide

/-- Bridge helper: in any `LinOrdField R`, `(a / c) * (b / d) = (a * b) / (c * d)` for `c, d ≠ 0`. -/
private theorem div_mul_div_eq {R : Type} [LinOrdField R] (a b c d : R) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / c) * (b / d) = (a * b) / (c * d) := by
  have hcd : c * d ≠ 0 := by
    intro h0
    have h1 := congrArg (fun t => (1 / c) * t) h0
    rw [mul_zero, ← mul_assoc, mul_comm (1 / c) c, mul_inv_cancel c hc, one_mul] at h1
    exact hd h1
  have hmul : (c * d) * ((a / c) * (b / d)) = a * b := by
    rw [div_eq_mul_inv a c, div_eq_mul_inv b d]
    have hre : c * d * (a * (1 / c) * (b * (1 / d))) =
        (c * (1 / c)) * (d * (1 / d)) * (a * b) := by ac_rfl
    rw [hre, mul_inv_cancel c hc, mul_inv_cancel d hd, one_mul, one_mul]
  have h2 := congrArg (fun t => (1 / (c * d)) * t) hmul
  rw [← mul_assoc, mul_comm (1 / (c * d)) (c * d), mul_inv_cancel _ hcd, one_mul,
      mul_comm (1 / (c * d)), ← div_eq_mul_inv] at h2
  exact h2

private theorem div_powR_eq {R : Type} [LinOrdField R] (a b : R) (hb : b ≠ 0) (n : Nat) :
    powR (a / b) n = powR a n / powR b n := by
  induction n with
  | zero =>
    rw [powR, powR, powR, div_eq_mul_inv, one_mul]
    have h1 := mul_inv_cancel (1 : R) (ne_of_lt zero_lt_one).symm
    rw [one_mul] at h1
    exact h1.symm
  | succ n ih =>
    have hbn : powR b n ≠ 0 := by
      clear ih
      induction n with
      | zero => exact (ne_of_lt zero_lt_one).symm
      | succ k ihk =>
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

/-- Soundness of `sumCertNum`: for every `d > 0` and list `bins`,
    `ofNat (sumCertNum d bins) / (10^5 * (80000 * d)^16) ≤ B_op (bins.map natPairToBin) (394/10000) (1 - 1/d)`. -/
private theorem sumCertNum_sound {R : Type} [ExpField R] (d : Nat) (hd : 0 < d)
    (bins : List (Nat × Nat)) :
    let exc : R := ofNat 394 / ofNat 10000
    let h : R := 1 - 1 / ofNat d
    let D : Nat := 80000 * d
    (ofNat (sumCertNum d bins) : R) / (ofNat 100000 * ofNat (pow16Nat D)) ≤
      B_op (bins.map natPairToBin) exc h := by
  intro exc h D
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hD_posR : (0 : R) < ofNat D := ofNat_pos hD_pos
  have hD_ne : (ofNat D : R) ≠ 0 := (ne_of_lt hD_posR).symm
  have h1e5_posR : (0 : R) < ofNat 100000 := ofNat_pos (by decide)
  have h1e5_ne : (ofNat 100000 : R) ≠ 0 := (ne_of_lt h1e5_posR).symm
  have hD16_posR : (0 : R) < ofNat (pow16Nat D) := by
    rw [pow16Nat_eq, ofNat_pow]; exact powR_pos hD_posR 16
  have hdenom_pos : (0 : R) < ofNat 100000 * ofNat (pow16Nat D) := mul_pos h1e5_posR hD16_posR
  have h1subh : (1 : R) - h = 1 / ofNat d := by
    dsimp only [h]
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
  have hexc_eq : exc = ofNat 197 / ofNat 5000 := by
    dsimp only [exc]
    have h394 : (ofNat 394 : R) = ofNat 197 * ofNat 2 := by rw [← ofNat_mul]
    have h10k : (ofNat 10000 : R) = ofNat 5000 * ofNat 2 := by rw [← ofNat_mul]
    rw [h394, h10k, ← div_mul_div_eq _ _ _ _ (ne_of_lt (ofNat_pos (by decide))).symm (ne_of_lt (ofNat_pos (by decide))).symm]
    rw [div_eq_mul_inv (ofNat 2), mul_inv_cancel _ (ne_of_lt (ofNat_pos (by decide))).symm, mul_one]
  induction bins with
  | nil =>
    show (ofNat 0 : R) / (ofNat 100000 * ofNat (pow16Nat D)) ≤ 0
    rw [ofNat, div_eq_mul_inv, zero_mul]
    exact le_refl 0
  | cons p rest ih =>
    have hfold : sumCertNum d (p :: rest) =
        (if 197 * p.1 ≤ D then p.2 * pow16Nat (D - 197 * p.1) else 0) + sumCertNum d rest := rfl
    rw [hfold, List.map_cons, B_op_cons, ofNat_add,
        div_eq_mul_inv _ (ofNat 100000 * ofNat (pow16Nat D)), right_distrib,
        ← div_eq_mul_inv, ← div_eq_mul_inv]
    apply add_le_add _ ih
    by_cases hle : 197 * p.1 ≤ D
    · simp only [hle, ↓reduceIte]
      have hterm_eq : (ofNat (p.2 * pow16Nat (D - 197 * p.1)) : R) / (ofNat 100000 * ofNat (pow16Nat D)) =
          (ofNat p.2 / ofNat 100000) * powR (1 - (ofNat p.1 * exc * (1 - h)) / ofNat 16) 16 := by
        rw [ofNat_mul, ← div_mul_div_eq _ _ _ _ h1e5_ne (ne_of_lt hD16_posR).symm]
        congr 1
        rw [pow16Nat_eq, pow16Nat_eq, ofNat_pow, ofNat_pow, ← div_powR_eq _ _ hD_ne 16]
        congr 1
        rw [ofNat_sub_eq hle, div_eq_mul_inv, sub_mul, mul_inv_cancel _ hD_ne, ← div_eq_mul_inv]
        congr 1
        rw [h1subh, hexc_eq]
        have h16_ne : (ofNat 16 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
        have h5k_ne : (ofNat 5000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
        have hd_ne : (ofNat d : R) ≠ 0 := (ne_of_lt (ofNat_pos hd)).symm
        have h1_ne : (1 : R) ≠ 0 := (ne_of_lt zero_lt_one).symm
        have hD_eq : (ofNat D : R) = ofNat 5000 * ofNat d * ofNat 16 := by
          dsimp only [D]
          rw [← ofNat_mul, ← ofNat_mul]
          have : 80000 * d = 5000 * d * 16 := by omega
          rw [this]
        have hL : (ofNat (197 * p.1) : R) / ofNat D =
            (ofNat p.1 * (ofNat 197 / ofNat 5000) * (1 / ofNat d)) / ofNat 16 := by
          rw [ofNat_mul, hD_eq, div_eq_mul_inv (ofNat 197), div_eq_mul_inv _ (ofNat 16),
              div_eq_mul_inv _ (ofNat 5000 * ofNat d * ofNat 16)]
          have hinv_prod : (1 : R) / (ofNat 5000 * ofNat d * ofNat 16) =
              (1 / ofNat 5000) * (1 / ofNat d) * (1 / ofNat 16) := by
            have h1 := div_mul_div_eq (1 : R) 1 (ofNat 5000) (ofNat d) h5k_ne hd_ne
            have h2 := div_mul_div_eq (1 : R) 1 (ofNat 5000 * ofNat d) (ofNat 16)
              (by intro h0; have := mul_pos (ofNat_pos (R := R) (by decide : 0 < 5000)) (ofNat_pos (R := R) hd); exact ne_of_lt this h0.symm)
              h16_ne
            rw [one_mul] at h1 h2
            rw [← h2, ← h1]
          rw [hinv_prod]; ac_rfl
        exact hL
      rw [hterm_eq]
      show (ofNat p.2 / ofNat 100000) * powR (1 - (ofNat p.1 * exc * (1 - h)) / ofNat 16) 16 ≤
        (ofNat p.2 / ofNat 100000) * ExpField.exp (-(ofNat p.1 * exc * (1 - h)))
      have hb_nn : (0 : R) ≤ ofNat p.2 / ofNat 100000 := by
        rw [div_eq_mul_inv]; exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos h1e5_posR))
      apply mul_le_mul_of_nonneg_left _ hb_nn
      apply ExpField.exp_neg_ge_pow (by decide : 0 < 16)
      -- Show `ofNat p.1 * exc * (1 - h) ≤ ofNat 16` from `197 * p.1 ≤ 80000 * d`
      have h5k_pos : (0 : R) < ofNat 5000 := ofNat_pos (by decide)
      have hd_posR : (0 : R) < ofNat d := ofNat_pos hd
      have h5kd_pos : (0 : R) < ofNat 5000 * ofNat d := mul_pos h5k_pos hd_posR
      have h5kd_ne : (ofNat 5000 * ofNat d : R) ≠ 0 := (ne_of_lt h5kd_pos).symm
      have hleR : (ofNat (197 * p.1) : R) ≤ ofNat D := ofNat_le_ofNat hle
      have hmul_le := mul_le_mul_of_nonneg_right hleR (le_of_lt (inv_pos h5kd_pos))
      have hLHS : (ofNat (197 * p.1) : R) * (1 / (ofNat 5000 * ofNat d)) = ofNat p.1 * exc * (1 - h) := by
        rw [ofNat_mul, h1subh, hexc_eq, div_eq_mul_inv (ofNat 197)]
        have hinv : (1 : R) / (ofNat 5000 * ofNat d) = (1 / ofNat 5000) * (1 / ofNat d) := by
          have := div_mul_div_eq (1 : R) 1 (ofNat 5000) (ofNat d) (ne_of_lt h5k_pos).symm (ne_of_lt hd_posR).symm
          simpa [one_mul] using this.symm
        rw [hinv]; ac_rfl
      have hRHS : (ofNat D : R) * (1 / (ofNat 5000 * ofNat d)) = ofNat 16 := by
        have hDeq : (ofNat D : R) = ofNat 16 * (ofNat 5000 * ofNat d) := by
          dsimp only [D]; rw [← ofNat_mul, ← ofNat_mul]
          have : 80000 * d = 16 * (5000 * d) := by omega
          rw [this]
        rw [hDeq, mul_assoc, mul_inv_cancel _ h5kd_ne, mul_one]
      rwa [hLHS, hRHS] at hmul_le
    · simp only [hle, ↓reduceIte]
      show (ofNat 0 : R) / (ofNat 100000 * ofNat (pow16Nat D)) ≤
        (ofNat p.2 / ofNat 100000) * ExpField.exp (-(ofNat p.1 * exc * (1 - h)))
      rw [ofNat, div_eq_mul_inv, zero_mul]
      have hb_nn : (0 : R) ≤ ofNat p.2 / ofNat 100000 := by
        rw [div_eq_mul_inv]; exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos h1e5_posR))
      exact mul_nonneg _ _ hb_nn (ExpField.exp_nonneg _)

/-- Soundness of `checkStepNat`: every certified `(d_cur, d_next, B_1000)` yields
    `1 - 1 / d_next ≤ G_op (bn254SuperBins R) (394 / 10000) (1 - 1 / d_cur)` over ANY `ExpField R`! -/
theorem step_sound_of_checkStepNat {R : Type} [ExpField R] (d_cur d_next B_1000 : Nat)
    (hd1 : 0 < d_cur) (hd2 : 0 < d_next) (hchk : checkStepNat d_cur d_next B_1000 = true) :
    (1 : R) - 1 / ofNat d_next ≤
      G_op (bn254SuperBins R) (ofNat 394 / ofNat 10000) (1 - 1 / ofNat d_cur) := by
  unfold checkStepNat at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hsum_nat, hexp_nat⟩
  let D : Nat := 80000 * d_cur
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have h1e5_pos : (0 : R) < ofNat 100000 := ofNat_pos (by decide)
  have hD16_pos : (0 : R) < ofNat (pow16Nat D) := by
    rw [pow16Nat_eq, ofNat_pow]; exact powR_pos (ofNat_pos hD_pos) 16
  have hden_pos : (0 : R) < ofNat 100000 * ofNat (pow16Nat D) := mul_pos h1e5_pos hD16_pos
  -- Step 1: `B_1000 / 1000 ≤ B_op (bn254SuperBins R) (394/10000) (1 - 1/d_cur)`
  have hB_lb : (ofNat B_1000 : R) / ofNat 1000 ≤
      B_op (bn254SuperBins R) (ofNat 394 / ofNat 10000) (1 - 1 / ofNat d_cur) := by
    have h1 : (ofNat B_1000 : R) / ofNat 1000 ≤
        ofNat (sumCertNum d_cur bn254SuperBinsNat) / (ofNat 100000 * ofNat (pow16Nat D)) := by
      have hnatR : (ofNat (B_1000 * 100 * pow16Nat D) : R) ≤ ofNat (sumCertNum d_cur bn254SuperBinsNat) :=
        ofNat_le_ofNat hsum_nat
      have hm := mul_le_mul_of_nonneg_right hnatR (le_of_lt (inv_pos hden_pos))
      have hLHS : (ofNat (B_1000 * 100 * pow16Nat D) : R) * (1 / (ofNat 100000 * ofNat (pow16Nat D))) =
          ofNat B_1000 / ofNat 1000 := by
        have h100k : (ofNat 100000 : R) = ofNat 1000 * ofNat 100 := by rw [← ofNat_mul]
        have hden_ne : (ofNat 100000 * ofNat (pow16Nat D) : R) ≠ 0 := (ne_of_lt hden_pos).symm
        have h1000_ne : (ofNat 1000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
        have hmul_eq : (ofNat B_1000 / ofNat 1000 : R) * (ofNat 100000 * ofNat (pow16Nat D)) =
            ofNat (B_1000 * 100 * pow16Nat D) := by
          rw [h100k, div_eq_mul_inv, ofNat_mul, ofNat_mul]
          have hre : (ofNat B_1000 : R) * (1 / ofNat 1000) * (ofNat 1000 * ofNat 100 * ofNat (pow16Nat D)) =
              (ofNat 1000 * (1 / ofNat 1000)) * (ofNat B_1000 * ofNat 100 * ofNat (pow16Nat D)) := by ac_rfl
          rw [hre, mul_inv_cancel _ h1000_ne, one_mul]
        have hstep := congrArg (fun t => t * (1 / (ofNat 100000 * ofNat (pow16Nat D)))) hmul_eq
        rw [mul_assoc, mul_inv_cancel _ hden_ne, mul_one] at hstep
        exact hstep.symm
      rw [hLHS, ← div_eq_mul_inv] at hm
      exact hm
    exact le_trans _ _ _ h1 (sumCertNum_sound d_cur hd1 bn254SuperBinsNat)
  -- Step 2: `exp(-(B_1000 / 1000)) ≤ 1 / d_next` via `exp_neg_le_inv_pow` (`m = 128`)
  have hB0_nn : (0 : R) ≤ ofNat B_1000 / ofNat 1000 := by
    rw [div_eq_mul_inv]
    exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos (ofNat_pos (by decide))))
  have hexp_ub : ExpField.exp (-(ofNat B_1000 / ofNat 1000)) ≤ (1 : R) / ofNat d_next := by
    have hinv := ExpField.exp_neg_le_inv_pow (by decide : 0 < 128) hB0_nn
    have hpow_ge : (ofNat d_next : R) ≤ powR ((1 : R) + (ofNat B_1000 / ofNat 1000) / ofNat 128) 128 := by
      have hbase_eq : (1 : R) + (ofNat B_1000 / ofNat 1000) / ofNat 128 =
          ofNat (128000 + B_1000) / ofNat 128000 := by
        have h1000_ne : (ofNat 1000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
        have h128_ne : (ofNat 128 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
        have h128k_ne : (ofNat 128000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
        have h128k : (ofNat 128000 : R) = ofNat 1000 * ofNat 128 := by rw [← ofNat_mul]
        rw [ofNat_add, div_eq_mul_inv _ (ofNat 128000), right_distrib, mul_inv_cancel _ h128k_ne]
        congr 1
        rw [div_eq_mul_inv (ofNat B_1000), div_eq_mul_inv _ (ofNat 128), mul_assoc, h128k]
        congr 1
        have := div_mul_div_eq (1 : R) 1 (ofNat 1000) (ofNat 128) h1000_ne h128_ne
        simpa [one_mul] using this
      rw [hbase_eq, div_powR_eq _ _ (ne_of_lt (ofNat_pos (by decide : 0 < 128000))).symm 128,
          ← ofNat_pow, ← ofNat_pow, ← pow128Nat_eq, ← pow128Nat_eq]
      have hden128_pos : (0 : R) < ofNat (pow128Nat 128000) := by
        rw [pow128Nat_eq, ofNat_pow]; exact powR_pos (ofNat_pos (by decide : 0 < 128000)) 128
      have hnatR : (ofNat (d_next * pow128Nat 128000) : R) ≤ ofNat (pow128Nat (128000 + B_1000)) :=
        ofNat_le_ofNat hexp_nat
      have hm := mul_le_mul_of_nonneg_right hnatR (le_of_lt (inv_pos hden128_pos))
      rw [ofNat_mul, mul_assoc, mul_inv_cancel _ (ne_of_lt hden128_pos).symm, mul_one,
          ← div_eq_mul_inv] at hm
      exact hm
    exact le_trans _ _ _ hinv (inv_le_inv (ofNat_pos hd2) hpow_ge)
  -- Step 3: combine `1 - 1/d_next ≤ 1 - exp(-(B_1000/1000)) ≤ G_op`
  have hstep1 : (1 : R) - 1 / ofNat d_next ≤ 1 - ExpField.exp (-(ofNat B_1000 / ofNat 1000)) :=
    sub_le_sub_left 1 hexp_ub
  exact le_trans _ _ _ hstep1 (one_sub_exp_neg_mono hB_lb)

/-- **MAIN THEOREM 1 — CERTIFIED BN254 v86 TRUE-`EI` STALL THEOREM:**
    Over ANY `ExpField R` (in particular `ℝ`), at v86's exact BN254 operating point
    `exc = 0.0394 = 394/10000`, `TEXC_REL = 2 × 10⁻⁶ = 2/10⁶`, for ANY bin table `E_true`
    with positive `a_i` dominating our 40 conservative half-bit super-bins `bn254SuperBins R`
    (in particular v86's exact 670-bin table on `[30.0, 63.5]` at `lf=lg=63.5, nf=365.05, ng=460.18`):
      1. **Barrier trap for ALL iterates from `h₀ = 1`:**
           `∀ n, 2499 / 2500 ≤ peelIter E_true exc n`
           and `surplus_u E_true exc (peelIter E_true exc n) < 10 * TEXC_REL`!
      2. **Universal trap for ALL fixed points on `[0, 1]`:**
           `∀ h* ∈ [0, 1], G_op E_true exc h* = h* →`
           `2499 / 2500 ≤ h* ∧ surplus_u E_true exc h* < 10 * TEXC_REL`!
    Therefore v86's own stall criterion (`surplus_u ≤ 10 * TEXC_REL`, `model_bn254_v6.py:982`)
    unconditionally evaluates to **`stalls = True`**! -/
theorem bn254_v86_true_EI_stalls {R : Type} [ExpField R]
    (E_true : List (Bin R)) (hE_pos : BinsPosA E_true)
    (hdom : ∀ h : R, h ≤ 1 →
      B_op (bn254SuperBins R) (ofNat 394 / ofNat 10000) h ≤
        B_op E_true (ofNat 394 / ofNat 10000) h) :
    let exc : R := ofNat 394 / ofNat 10000
    let texc_rel : R := ofNat 2 / ofNat 1000000
    let h_lb : R := ofNat 2499 / ofNat 2500
    (∀ n : Nat, h_lb ≤ peelIter E_true exc n ∧
      surplus_u E_true exc (peelIter E_true exc n) < ofNat 10 * texc_rel) ∧
    (∀ h_star : R, 0 ≤ h_star → h_star ≤ 1 → G_op E_true exc h_star = h_star →
      h_lb ≤ h_star ∧ surplus_u E_true exc h_star < ofNat 10 * texc_rel) := by
  intro exc texc_rel h_lb
  have hE_nn : BinsNonneg E_true := binsNonneg_of_posA hE_pos
  have hexc_nn : (0 : R) ≤ exc := by
    dsimp only [exc]; rw [div_eq_mul_inv]
    exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos (ofNat_pos (by decide))))
  -- Extract individual certified step inequalities from `bn254Staircase_cert`
  have hall := List.all_eq_true.mp bn254Staircase_cert
  have hstep_E : ∀ (d1 d2 B1000 : Nat), 0 < d1 → 0 < d2 →
      (d1, d2, B1000) ∈ bn254StaircaseNat →
      (1 : R) - 1 / ofNat d2 ≤ G_op E_true exc (1 - 1 / ofNat d1) := by
    intro d1 d2 B1000 hd1 hd2 hmem
    have hchk : checkStepNat d1 d2 B1000 = true := hall (d1, d2, B1000) hmem
    have hs := step_sound_of_checkStepNat (R := R) d1 d2 B1000 hd1 hd2 hchk
    have hle1 : (1 : R) - 1 / ofNat d1 ≤ 1 := le_of_lt (sub_lt_self_of_pos (inv_pos (ofNat_pos hd1)))
    exact le_trans _ _ _ hs (one_sub_exp_neg_mono (hdom _ hle1))
  -- Identify `h_lb = 1 - 1 / 2500`
  have hlb_eq : h_lb = 1 - 1 / ofNat 2500 := by
    dsimp only [h_lb]
    have h2500_ne : (ofNat 2500 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
    have h1eq : (ofNat 1 : R) = 1 := by simp only [ofNat, zero_add]
    have h2499 : (ofNat 2499 : R) = ofNat 2500 - 1 := by
      have := ofNat_sub_eq (R := R) (show 1 ≤ 2500 by decide)
      rwa [h1eq] at this
    rw [h2499, div_eq_mul_inv (ofNat 2500 - 1), sub_mul, mul_inv_cancel _ h2500_ne, one_mul]
  -- Helper: any `h ∈ [h_lb, 1]` satisfies `surplus_u E_true exc h < 10 * texc_rel`
  have hsurp_of_ge : ∀ h : R, h_lb ≤ h → h ≤ 1 → surplus_u E_true exc h < ofNat 10 * texc_rel := by
    intro h hge hle1
    have hs1 : surplus_u E_true exc h ≤ exc * (1 - h) := surplus_u_le_g hE_pos hexc_nn hle1
    have h1mh : 1 - h ≤ 1 / ofNat 2500 := by
      rw [hlb_eq] at hge
      have hsub := sub_le_sub_left 1 hge
      rwa [sub_sub_self_eq] at hsub
    have hs2 : exc * (1 - h) ≤ exc * (1 / ofNat 2500) := mul_le_mul_of_nonneg_left h1mh hexc_nn
    have hs3 : exc * (1 / ofNat 2500) < ofNat 10 * texc_rel := by
      dsimp only [exc, texc_rel]
      have h10k_ne : (ofNat 10000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h2500_ne : (ofNat 2500 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h1e6_ne : (ofNat 1000000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h25m_pos : (0 : R) < ofNat 25000000 := ofNat_pos (by decide)
      have hLHS : (ofNat 394 / ofNat 10000 : R) * (1 / ofNat 2500) = ofNat 394 / ofNat 25000000 := by
        rw [div_mul_div_eq _ _ _ _ h10k_ne h2500_ne, mul_one, ← ofNat_mul]
      have hRHS : (ofNat 10 : R) * (ofNat 2 / ofNat 1000000) = ofNat 500 / ofNat 25000000 := by
        have h25_ne : (ofNat 25 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
        have h25m : (ofNat 25000000 : R) = ofNat 1000000 * ofNat 25 := by rw [← ofNat_mul]
        have h500 : (ofNat 500 : R) = (ofNat 10 * ofNat 2) * ofNat 25 := by rw [← ofNat_mul, ← ofNat_mul]
        rw [h500, h25m, ← div_mul_div_eq _ _ _ _ h1e6_ne h25_ne,
            div_eq_mul_inv (ofNat 25), mul_inv_cancel _ h25_ne, mul_one,
            div_eq_mul_inv (ofNat 10 * ofNat 2), div_eq_mul_inv (ofNat 2), mul_assoc]
      rw [hLHS, hRHS, div_eq_mul_inv (ofNat 394), div_eq_mul_inv (ofNat 500)]
      exact mul_lt_mul_of_pos_right (ofNat_lt_ofNat (by decide : 394 < 500)) (inv_pos h25m_pos)
    exact lt_of_le_of_lt (le_trans _ _ _ hs1 hs2) hs3
  -- Self-barrier at `h_lb`: follows from `(2263 -> 2500)` + monotonicity!
  have hbar : h_lb ≤ G_op E_true exc h_lb := by
    have h2263 : (1 : R) - 1 / ofNat 2500 ≤ G_op E_true exc (1 - 1 / ofNat 2263) :=
      hstep_E 2263 2500 8075 (by decide) (by decide) (by simp [bn254StaircaseNat])
    have hmono_arg : (1 : R) - 1 / ofNat 2263 ≤ 1 - 1 / ofNat 2500 :=
      sub_le_sub_left 1 (inv_le_inv (ofNat_pos (by decide : 0 < 2263)) (ofNat_le_ofNat (by decide : 2263 ≤ 2500)))
    rw [hlb_eq]
    exact le_trans _ _ _ h2263 (G_op_mono hE_nn hexc_nn hmono_arg)
  have hlb_le1 : h_lb ≤ 1 := by
    rw [hlb_eq]; exact le_of_lt (sub_lt_self_of_pos (inv_pos (ofNat_pos (by decide : 0 < 2500))))
  constructor
  · intro n
    have hge := barrier_iter_lb hE_nn hexc_nn hlb_le1 hbar n
    exact ⟨hge, hsurp_of_ge _ hge (peelIter_le_one hE_nn hexc_nn n)⟩
  · intro h_star h0 hle1 hfix
    have hfix_le : G_op E_true exc h_star ≤ h_star := by rw [hfix]; exact le_refl _
    have hchain : ∀ (d1 d2 B1000 : Nat), 0 < d1 → 0 < d2 →
        (d1, d2, B1000) ∈ bn254StaircaseNat →
        (1 : R) - 1 / ofNat d1 ≤ h_star → (1 : R) - 1 / ofNat d2 ≤ h_star := by
      intro d1 d2 B1000 hd1 hd2 hm hcur
      exact le_trans _ _ _ (hstep_E d1 d2 B1000 hd1 hd2 hm)
        (le_trans _ _ _ (G_op_mono hE_nn hexc_nn hcur) hfix_le)
    have h_d1 : (1 : R) - 1 / ofNat 1 ≤ h_star := by
      have h1 : (ofNat 1 : R) = 1 := by simp only [ofNat, zero_add]
      have hinv1 : (1 : R) / 1 = 1 := by
        rw [div_eq_mul_inv, one_mul]
        have := mul_inv_cancel (1 : R) (ne_of_lt zero_lt_one).symm
        rwa [one_mul] at this
      rw [h1, hinv1, sub_self]; exact h0
    have h_d8 := hchain 1 8 2263 (by decide) (by decide) (by simp [bn254StaircaseNat]) h_d1
    have h_d49 := hchain 8 49 4013 (by decide) (by decide) (by simp [bn254StaircaseNat]) h_d8
    have h_d192 := hchain 49 192 5425 (by decide) (by decide) (by simp [bn254StaircaseNat]) h_d49
    have h_d498 := hchain 192 498 6418 (by decide) (by decide) (by simp [bn254StaircaseNat]) h_d192
    have h_d933 := hchain 498 933 7079 (by decide) (by decide) (by simp [bn254StaircaseNat]) h_d498
    have h_d1388 := hchain 933 1388 7499 (by decide) (by decide) (by simp [bn254StaircaseNat]) h_d933
    have h_d1776 := hchain 1388 1776 7760 (by decide) (by decide) (by simp [bn254StaircaseNat]) h_d1388
    have h_d2065 := hchain 1776 2065 7920 (by decide) (by decide) (by simp [bn254StaircaseNat]) h_d1776
    have h_d2263 := hchain 2065 2263 8017 (by decide) (by decide) (by simp [bn254StaircaseNat]) h_d2065
    have h_d2500 := hchain 2263 2500 8075 (by decide) (by decide) (by simp [bn254StaircaseNat]) h_d2263
    rw [← hlb_eq] at h_d2500
    exact ⟨h_d2500, hsurp_of_ge h_star h_d2500 hle1⟩

/-- **MAIN THEOREM 2 — CERTIFIED v86 BUGGY-`EI` UPPER BOUND & > 2.5× SEPARATION GAP:**
    For v86's buggy `C < 100` truncated bin table `E_bug` (246 kept bins out of 670,
    whose exact weight sum is `∑ b_i = 6.603707 ≤ 661 / 100`), over ANY `ExpField R`:
      1. Already at iteration 1, `G_op E_bug exc 1 < 999 / 1000` (i.e. `1 - G_op E_bug exc 1 > 1/1000`).
      2. For EVERY iterate `n ≥ 1`, `peelIter E_bug exc n < 999 / 1000` (`1 - h_n > 1/1000`).
      3. For EVERY fixed point `h* ≤ 1` of `G_op E_bug exc`, `h* < 999 / 1000` (`1 - h* > 1/1000`).
      4. **Formal Quantitative Divergence:** combined with `bn254_v86_true_EI_stalls`,
           `1 - h*_bug > 1/1000 = 2.5 * (1/2500) ≥ 2.5 * (1 - h*_true)`! -/
theorem bn254_v86_buggy_EI_separation {R : Type} [ExpField R]
    (E_bug : List (Bin R)) (hE : BinsNonneg E_bug)
    (hsum : sumB E_bug ≤ ofNat 661 / ofNat 100)
    {exc : R} (hexc : (0 : R) ≤ exc) :
    (G_op E_bug exc 1 < ofNat 999 / ofNat 1000) ∧
    (∀ n : Nat, 1 ≤ n → peelIter E_bug exc n < ofNat 999 / ofNat 1000) ∧
    (∀ h_star : R, h_star ≤ 1 → G_op E_bug exc h_star = h_star →
      h_star < ofNat 999 / ofNat 1000) := by
  -- Prove `1 / 1000 < exp(-(661 / 100))` via `exp_neg_ge_pow` at `m = 128` and `bn254Buggy_cert`
  have h100_pos : (0 : R) < ofNat 100 := ofNat_pos (by decide)
  have h128_pos : (0 : R) < ofNat 128 := ofNat_pos (by decide)
  have h12800_pos : (0 : R) < ofNat 12800 := ofNat_pos (by decide)
  have h661_le_128 : (ofNat 661 : R) / ofNat 100 ≤ ofNat 128 := by
    have hnatR : (ofNat 661 : R) ≤ ofNat (128 * 100) := ofNat_le_ofNat (by decide)
    have hm := mul_le_mul_of_nonneg_right hnatR (le_of_lt (inv_pos h100_pos))
    rw [ofNat_mul, mul_assoc, mul_inv_cancel _ (ne_of_lt h100_pos).symm, mul_one, ← div_eq_mul_inv] at hm
    exact hm
  have hexp_ge : powR ((1 : R) - (ofNat 661 / ofNat 100) / ofNat 128) 128 ≤
      ExpField.exp (-(ofNat 661 / ofNat 100)) :=
    ExpField.exp_neg_ge_pow (by decide : 0 < 128) h661_le_128
  have hpow_gt : (1 : R) / ofNat 1000 < powR ((1 : R) - (ofNat 661 / ofNat 100) / ofNat 128) 128 := by
    have hbase : (1 : R) - (ofNat 661 / ofNat 100) / ofNat 128 =
        ofNat (12800 - 661) / ofNat 12800 := by
      have h12800_eq : (ofNat 12800 : R) = ofNat 100 * ofNat 128 := by rw [← ofNat_mul]
      rw [ofNat_sub_eq (by decide : 661 ≤ 12800), div_eq_mul_inv _ (ofNat 12800), sub_mul,
          mul_inv_cancel _ (ne_of_lt h12800_pos).symm]
      congr 1
      rw [div_eq_mul_inv (ofNat 661), div_eq_mul_inv _ (ofNat 128), mul_assoc, h12800_eq]
      congr 1
      have := div_mul_div_eq (1 : R) 1 (ofNat 100) (ofNat 128)
        (ne_of_lt h100_pos).symm (ne_of_lt h128_pos).symm
      simpa [one_mul] using this
    rw [hbase, div_powR_eq _ _ (ne_of_lt h12800_pos).symm 128,
        ← ofNat_pow, ← ofNat_pow, ← pow128Nat_eq, ← pow128Nat_eq]
    have h128p_pos : (0 : R) < ofNat (pow128Nat 12800) := by
      rw [pow128Nat_eq, ofNat_pow]; exact powR_pos h12800_pos 128
    have h1000_pos : (0 : R) < ofNat 1000 := ofNat_pos (by decide)
    have hnatR : (ofNat (pow128Nat 12800) : R) < ofNat (1000 * pow128Nat (12800 - 661)) :=
      ofNat_lt_ofNat bn254Buggy_cert
    have hden_pos : (0 : R) < ofNat 1000 * ofNat (pow128Nat 12800) := mul_pos h1000_pos h128p_pos
    have hm := mul_lt_mul_of_pos_right hnatR (inv_pos hden_pos)
    have hinv_eq : (1 : R) / (ofNat 1000 * ofNat (pow128Nat 12800)) =
        (1 / ofNat 1000) * (1 / ofNat (pow128Nat 12800)) := by
      have := div_mul_div_eq (1 : R) 1 (ofNat 1000) (ofNat (pow128Nat 12800))
        (ne_of_lt h1000_pos).symm (ne_of_lt h128p_pos).symm
      simpa [one_mul] using this.symm
    rw [hinv_eq, ofNat_mul] at hm
    have hL : (ofNat (pow128Nat 12800) : R) * ((1 / ofNat 1000) * (1 / ofNat (pow128Nat 12800))) =
        1 / ofNat 1000 := by
      have hre : (ofNat (pow128Nat 12800) : R) * ((1 / ofNat 1000) * (1 / ofNat (pow128Nat 12800))) =
          (ofNat (pow128Nat 12800) * (1 / ofNat (pow128Nat 12800))) * (1 / ofNat 1000) := by ac_rfl
      rw [hre, mul_inv_cancel _ (ne_of_lt h128p_pos).symm, one_mul]
    have hR : (ofNat 1000 * ofNat (pow128Nat (12800 - 661)) : R) *
        ((1 / ofNat 1000) * (1 / ofNat (pow128Nat 12800))) =
        ofNat (pow128Nat (12800 - 661)) / ofNat (pow128Nat 12800) := by
      have hre : (ofNat 1000 * ofNat (pow128Nat (12800 - 661)) : R) *
          ((1 / ofNat 1000) * (1 / ofNat (pow128Nat 12800))) =
          (ofNat 1000 * (1 / ofNat 1000)) *
          (ofNat (pow128Nat (12800 - 661)) * (1 / ofNat (pow128Nat 12800))) := by ac_rfl
      rw [hre, mul_inv_cancel _ (ne_of_lt h1000_pos).symm, one_mul, ← div_eq_mul_inv]
    rwa [hL, hR] at hm
  have hG1_lt : G_op E_bug exc 1 < ofNat 999 / ofNat 1000 := by
    have hB1 : B_op E_bug exc 1 ≤ ofNat 661 / ofNat 100 :=
      le_trans _ _ _ (B_op_le_sumB hE hexc (le_refl 1)) hsum
    have hG1_le : G_op E_bug exc 1 ≤ 1 - ExpField.exp (-(ofNat 661 / ofNat 100)) :=
      one_sub_exp_neg_mono hB1
    have h999 : (ofNat 999 : R) / ofNat 1000 = 1 - 1 / ofNat 1000 := by
      have h1000_ne : (ofNat 1000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h1eq : (ofNat 1 : R) = 1 := by simp only [ofNat, zero_add]
      have hsub : (ofNat 999 : R) = ofNat 1000 - 1 := by
        have := ofNat_sub_eq (R := R) (show 1 ≤ 1000 by decide)
        rwa [h1eq] at this
      rw [hsub, div_eq_mul_inv (ofNat 1000 - 1), sub_mul, mul_inv_cancel _ h1000_ne, one_mul]
    rw [h999]
    have hexp_gt : (1 : R) / ofNat 1000 < ExpField.exp (-(ofNat 661 / ofNat 100)) :=
      lt_of_lt_of_le hpow_gt hexp_ge
    exact lt_of_le_of_lt hG1_le (sub_lt_sub_left 1 hexp_gt)
  refine ⟨hG1_lt, ?_, ?_⟩
  · intro n hn
    exact lt_of_le_of_lt (peelIter_le_step1 hE hexc n hn) hG1_lt
  · intro h_star hle1 hfix
    rw [← hfix]
    exact lt_of_le_of_lt (G_op_mono hE hexc hle1) hG1_lt

/-- **COMBINED TWO-SIDED DIVERGENCE COROLLARY (`v86` Buggy vs. True `EI` at `exc = 0.0394`):**
    Combines `bn254_v86_true_EI_stalls` and `bn254_v86_buggy_EI_separation`:
    for EVERY fixed point `h*_true ∈ [0, 1]` of the true operator and EVERY fixed point
    `h*_bug ≤ 1` of v86's `C < 100` truncated operator (and likewise for ALL iterates `n ≥ 1`):
      1. `surplus_u E_true (394/10000) h*_true < 10 * TEXC_REL` (`stalls = True`), AND
      2. `(5 / 2) * (1 - h*_true) < 1 - h*_bug` (strictly greater than 2.5× inflation of `1 - h`;
         exact numerical ratio is 13.4×: `1.510 × 10⁻³` vs `1.126 × 10⁻⁴`)! -/
theorem bn254_v86_buggy_vs_true_divergence {R : Type} [ExpField R]
    (E_true E_bug : List (Bin R))
    (hE_pos : BinsPosA E_true)
    (hdom : ∀ h : R, h ≤ 1 →
      B_op (bn254SuperBins R) (ofNat 394 / ofNat 10000) h ≤
        B_op E_true (ofNat 394 / ofNat 10000) h)
    (hE_bug : BinsNonneg E_bug)
    (hsum_bug : sumB E_bug ≤ ofNat 661 / ofNat 100) :
    let exc : R := ofNat 394 / ofNat 10000
    let texc_rel : R := ofNat 2 / ofNat 1000000
    (∀ n : Nat, 1 ≤ n →
      surplus_u E_true exc (peelIter E_true exc n) < ofNat 10 * texc_rel ∧
      (ofNat 5 / ofNat 2) * (1 - peelIter E_true exc n) < 1 - peelIter E_bug exc n) ∧
    (∀ h_true h_bug : R,
      0 ≤ h_true → h_true ≤ 1 → G_op E_true exc h_true = h_true →
      h_bug ≤ 1 → G_op E_bug exc h_bug = h_bug →
      surplus_u E_true exc h_true < ofNat 10 * texc_rel ∧
      (ofNat 5 / ofNat 2) * (1 - h_true) < 1 - h_bug) := by
  intro exc texc_rel
  have hexc_nn : (0 : R) ≤ exc := by
    dsimp only [exc]; rw [div_eq_mul_inv]
    exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos (ofNat_pos (by decide))))
  have htrue := bn254_v86_true_EI_stalls E_true hE_pos hdom
  have hbug := bn254_v86_buggy_EI_separation E_bug hE_bug hsum_bug hexc_nn
  have hgap : ∀ h_t h_b : R, ofNat 2499 / ofNat 2500 ≤ h_t → h_b < ofNat 999 / ofNat 1000 →
      (ofNat 5 / ofNat 2 : R) * (1 - h_t) < 1 - h_b := by
    intro h_t h_b ht hb
    have h1eq : (ofNat 1 : R) = 1 := by simp only [ofNat, zero_add]
    have h2500_ne : (ofNat 2500 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
    have h1000_ne : (ofNat 1000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
    have h2_ne : (ofNat 2 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
    have h5_ne : (ofNat 5 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
    have ht_eq : (ofNat 2499 : R) / ofNat 2500 = 1 - 1 / ofNat 2500 := by
      have hsub : (ofNat 2499 : R) = ofNat 2500 - 1 := by
        have := ofNat_sub_eq (R := R) (show 1 ≤ 2500 by decide); rwa [h1eq] at this
      rw [hsub, div_eq_mul_inv (ofNat 2500 - 1), sub_mul, mul_inv_cancel _ h2500_ne, one_mul]
    have hb_eq : (ofNat 999 : R) / ofNat 1000 = 1 - 1 / ofNat 1000 := by
      have hsub : (ofNat 999 : R) = ofNat 1000 - 1 := by
        have := ofNat_sub_eq (R := R) (show 1 ≤ 1000 by decide); rwa [h1eq] at this
      rw [hsub, div_eq_mul_inv (ofNat 1000 - 1), sub_mul, mul_inv_cancel _ h1000_ne, one_mul]
    rw [ht_eq] at ht; rw [hb_eq] at hb
    have h1mt : 1 - h_t ≤ 1 / ofNat 2500 := by
      have := sub_le_sub_left 1 ht; rwa [sub_sub_self_eq] at this
    have h1mb : 1 / ofNat 1000 < 1 - h_b := by
      have := sub_lt_sub_left 1 hb; rwa [sub_sub_self_eq] at this
    have h52_nn : (0 : R) ≤ ofNat 5 / ofNat 2 := by
      rw [div_eq_mul_inv]; exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos (ofNat_pos (by decide))))
    have hprod_eq : (ofNat 5 / ofNat 2 : R) * (1 / ofNat 2500) = 1 / ofNat 1000 := by
      rw [div_mul_div_eq _ _ _ _ h2_ne h2500_ne, mul_one, ← ofNat_mul]
      have h5k : (ofNat (2 * 2500) : R) = ofNat 5 * ofNat 1000 := by rw [← ofNat_mul]
      rw [h5k, div_eq_mul_inv (ofNat 5)]
      have hinv : (1 : R) / (ofNat 5 * ofNat 1000) = (1 / ofNat 5) * (1 / ofNat 1000) := by
        have := div_mul_div_eq (1 : R) 1 (ofNat 5) (ofNat 1000) h5_ne h1000_ne
        simpa [one_mul] using this.symm
      rw [hinv, ← mul_assoc, mul_inv_cancel _ h5_ne, one_mul]
    have hle := mul_le_mul_of_nonneg_left h1mt h52_nn
    rw [hprod_eq] at hle
    exact lt_of_le_of_lt hle h1mb
  constructor
  · intro n hn
    exact ⟨(htrue.1 n).2, hgap _ _ (htrue.1 n).1 (hbug.2.1 n hn)⟩
  · intro h_true h_bug h0 hle1 hfix_t hble1 hfix_b
    have ht := htrue.2 h_true h0 hle1 hfix_t
    have hb := hbug.2.2 h_bug hble1 hfix_b
    exact ⟨ht.2, hgap _ _ ht.1 hb⟩

/-! ### 3.5 Exact 670-Bin v86 `EI` Formal Bridge & Zero-Gap End-to-End Audit -/

/-- Fast 4th power helper for kernel `decide`. -/
def pow4Nat (x : Nat) : Nat :=
  let x2 := x * x
  x2 * x2

theorem pow4Nat_eq (x : Nat) : pow4Nat x = x ^ 4 := by
  unfold pow4Nat; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl

/-- Fast 8th power helper for kernel `decide` (used for tight `exc = 0.0387` dropped-bin certificate). -/
def pow8Nat (x : Nat) : Nat :=
  let x4 := pow4Nat x
  x4 * x4

theorem pow8Nat_eq (x : Nat) : pow8Nat x = x ^ 8 := by
  unfold pow8Nat
  rw [pow4Nat_eq]
  have h8 : x ^ 4 * x ^ 4 = x ^ 8 := by rw [← Nat.pow_add]
  dsimp only
  exact h8

/-- Pure kernel certificates for `691/1000 < ln 2 < 696/1000` (proved from `exp ln2 = 2` alone!). -/
theorem ln2_lo_cert : pow128Nat 128000 < 2 * pow128Nat (128000 - 691) := by decide
theorem ln2_hi_cert : 2 * pow128Nat 128000 < pow128Nat (128000 + 696) := by decide

/-- Formal proof of `691/1000 < ln 2 < 696/1000` over ANY `ExpField R` from `exp ln2 = 2` alone! -/
theorem ln2_bracket {R : Type} [ExpField R] {ln2 : R} (h2 : ExpField.exp ln2 = ofNat 2) :
    ofNat 691 / ofNat 1000 < ln2 ∧ ln2 < ofNat 696 / ofNat 1000 := by
  have h1000_pos : (0 : R) < ofNat 1000 := ofNat_pos (by decide)
  have h128_pos : (0 : R) < ofNat 128 := ofNat_pos (by decide)
  have h128k_pos : (0 : R) < ofNat 128000 := ofNat_pos (by decide)
  have h128k_eq : (ofNat 128000 : R) = ofNat 1000 * ofNat 128 := by rw [← ofNat_mul]
  have hinv_split : (1 : R) / ofNat 128000 = (1 / ofNat 1000) * (1 / ofNat 128) := by
    rw [h128k_eq]
    have := div_mul_div_eq (1 : R) 1 (ofNat 1000) (ofNat 128) (ne_of_lt h1000_pos).symm (ne_of_lt h128_pos).symm
    simpa [one_mul] using this.symm
  constructor
  · -- Show `exp (691/1000) < 2 = exp ln2`, hence `691/1000 < ln2`
    have h691_lt : (ofNat 691 : R) / ofNat 1000 < ofNat 128 := by
      have hn : (ofNat 691 : R) < ofNat (128 * 1000) := ofNat_lt_ofNat (by decide)
      have hm := mul_lt_mul_of_pos_right hn (inv_pos h1000_pos)
      rw [ofNat_mul, mul_assoc, mul_inv_cancel _ (ne_of_lt h1000_pos).symm, mul_one, ← div_eq_mul_inv] at hm
      exact hm
    have hexp_ub := ExpField.exp_pos_le_inv_pow (by decide : 0 < 128) h691_lt
    have hbase : (1 : R) - (ofNat 691 / ofNat 1000) / ofNat 128 = ofNat (128000 - 691) / ofNat 128000 := by
      rw [ofNat_sub_eq (by decide : 691 ≤ 128000), div_eq_mul_inv _ (ofNat 128000), sub_mul,
          mul_inv_cancel _ (ne_of_lt h128k_pos).symm]
      congr 1
      rw [div_eq_mul_inv (ofNat 691), div_eq_mul_inv _ (ofNat 128), mul_assoc, ← hinv_split]
    rw [hbase, div_powR_eq _ _ (ne_of_lt h128k_pos).symm 128,
        ← ofNat_pow, ← ofNat_pow, ← pow128Nat_eq, ← pow128Nat_eq] at hexp_ub
    have hden_pos : (0 : R) < ofNat (pow128Nat 128000) := by
      rw [pow128Nat_eq, ofNat_pow]; exact powR_pos h128k_pos 128
    have hnum_pos : (0 : R) < ofNat (pow128Nat (128000 - 691)) := by
      rw [pow128Nat_eq, ofNat_pow]; exact powR_pos (ofNat_pos (by decide)) 128
    have hlt_exp : ExpField.exp ((ofNat 691 : R) / ofNat 1000) < ofNat 2 := by
      have hnatR : (ofNat (pow128Nat 128000) : R) < ofNat (2 * pow128Nat (128000 - 691)) :=
        ofNat_lt_ofNat ln2_lo_cert
      rw [ofNat_mul] at hnatR
      have hm := mul_lt_mul_of_pos_right hnatR (inv_pos hnum_pos)
      rw [mul_assoc, mul_inv_cancel _ (ne_of_lt hnum_pos).symm, mul_one, ← div_eq_mul_inv] at hm
      have hinv_eq : (1 : R) / (ofNat (pow128Nat (128000 - 691)) / ofNat (pow128Nat 128000)) =
          ofNat (pow128Nat 128000) / ofNat (pow128Nat (128000 - 691)) := by
        have hq_ne : (ofNat (pow128Nat (128000 - 691)) / ofNat (pow128Nat 128000) : R) ≠ 0 :=
          (ne_of_lt (div_pos hnum_pos hden_pos)).symm
        have hmul : (ofNat (pow128Nat (128000 - 691)) / ofNat (pow128Nat 128000) : R) *
            (ofNat (pow128Nat 128000) / ofNat (pow128Nat (128000 - 691))) = 1 := by
          rw [div_mul_div_eq _ _ _ _ (ne_of_lt hden_pos).symm (ne_of_lt hnum_pos).symm,
              mul_comm (ofNat (pow128Nat (128000 - 691))), div_eq_mul_inv,
              mul_inv_cancel _ (ne_of_lt (mul_pos hden_pos hnum_pos)).symm]
        have hs := congrArg (fun t => (1 / (ofNat (pow128Nat (128000 - 691)) / ofNat (pow128Nat 128000))) * t) hmul
        rw [mul_one, ← mul_assoc, mul_comm (1 / _), mul_inv_cancel _ hq_ne, one_mul] at hs
        exact hs.symm
      rw [hinv_eq] at hexp_ub
      exact lt_of_le_of_lt hexp_ub hm
    apply Classical.byContradiction; intro hnot
    have hle : ln2 ≤ ofNat 691 / ofNat 1000 := (le_total _ _).resolve_left (fun h => hnot ((lt_iff_le_not_le _ _).mpr ⟨h, fun h2' => hnot (by
      have := ExpField.exp_mono h2'; rw [h2] at this; exact absurd this ((lt_iff_le_not_le _ _).mp hlt_exp).2)⟩))
    have := ExpField.exp_mono hle
    rw [h2] at this
    exact ((lt_iff_le_not_le _ _).mp hlt_exp).2 this
  · -- Show `2 = exp ln2 < exp (696/1000)`, hence `ln2 < 696/1000`
    have h696_nn : (0 : R) ≤ ofNat 696 / ofNat 1000 := by
      rw [div_eq_mul_inv]; exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos h1000_pos))
    have hexp_lb := ExpField.exp_pos_ge_pow (by decide : 0 < 128) h696_nn
    have hbase : (1 : R) + (ofNat 696 / ofNat 1000) / ofNat 128 = ofNat (128000 + 696) / ofNat 128000 := by
      rw [ofNat_add, div_eq_mul_inv _ (ofNat 128000), right_distrib, mul_inv_cancel _ (ne_of_lt h128k_pos).symm]
      congr 1
      rw [div_eq_mul_inv (ofNat 696), div_eq_mul_inv _ (ofNat 128), mul_assoc, ← hinv_split]
    rw [hbase, div_powR_eq _ _ (ne_of_lt h128k_pos).symm 128,
        ← ofNat_pow, ← ofNat_pow, ← pow128Nat_eq, ← pow128Nat_eq] at hexp_lb
    have hden_pos : (0 : R) < ofNat (pow128Nat 128000) := by
      rw [pow128Nat_eq, ofNat_pow]; exact powR_pos h128k_pos 128
    have hnatR : (ofNat (2 * pow128Nat 128000) : R) < ofNat (pow128Nat (128000 + 696)) :=
      ofNat_lt_ofNat ln2_hi_cert
    rw [ofNat_mul] at hnatR
    have hm := mul_lt_mul_of_pos_right hnatR (inv_pos hden_pos)
    rw [mul_assoc, mul_inv_cancel _ (ne_of_lt hden_pos).symm, mul_one, ← div_eq_mul_inv] at hm
    have hgt_exp : (ofNat 2 : R) < ExpField.exp (ofNat 696 / ofNat 1000) := lt_of_lt_of_le hm hexp_lb
    apply Classical.byContradiction; intro hnot
    have hle : ofNat 696 / ofNat 1000 ≤ ln2 := (le_total _ _).resolve_right (fun h => hnot ((lt_iff_le_not_le _ _).mpr ⟨h, fun h2' => by
      have := ExpField.exp_mono h2'; rw [h2] at this; exact ((lt_iff_le_not_le _ _).mp hgt_exp).2 this⟩))
    have := ExpField.exp_mono hle
    rw [h2] at this
    exact ((lt_iff_le_not_le _ _).mp hgt_exp).2 this

/-- 41-point certified Dickman `κ_ρ` lower-bound table (scaled by `1000`, `k_hi = k_lo + 1`)
    at the half-bit grid `F_k = 43.5 + 0.5*k` (`k = 0..40`, independently verified to 120 digits). -/
def kfLoTab : List Nat :=
  [ 7152, 7310, 7472, 7637, 7806, 7979, 8155, 8335, 8519, 8707,
    8898, 9094, 9294, 9498, 9707, 9920, 10137, 10359, 10586, 10817,
    11054, 11295, 11542, 11793, 12050, 12313, 12581, 12854, 13133, 13419,
    13710, 14007, 14310, 14620, 14936, 15259, 15588, 15924, 16268, 16618, 16976 ]

def kgLoTab : List Nat :=
  [ 8900, 9122, 9349, 9582, 9820, 10064, 10314, 10570, 10833, 11102,
    11377, 11659, 11948, 12244, 12547, 12857, 13175, 13500, 13834, 14175,
    14525, 14883, 15250, 15626, 16010, 16404, 16808, 17221, 17644, 18077,
    18521, 18975, 19441, 19917, 20405, 20904, 21416, 21939, 22475, 23024, 23586 ]

/-- 40 separate `f`/`g` endpoint-derived half-bit super-bins `(af_hi, bf_lo_1e5, ag_hi, bg_lo_1e5)`
    on `[43.5, 63.5]`, derived purely via `ExpField` from `kfLoTab`, `kgLoTab`, `O ≤ 56489/1000`,
    and `ln 2 < 696/1000`! -/
def epBandsNat : List (Nat × Nat × Nat × Nat) :=
  [ (337707, 8127, 421406, 10113), (241321, 8213, 301934, 10249),
    (176406, 8302, 221327, 10387), (126054, 8392, 158572, 10529),
    ( 92153, 8484, 116230, 10673), ( 65845, 8579,  83274, 10821),
    ( 48132, 8675,  61037, 10972), ( 34392, 8773,  43732, 11126),
    ( 25140, 8873,  32055, 11284), ( 17961, 8976,  22964, 11445),
    ( 13129, 9079,  16832, 11609), (  9380, 9185,  12059, 11776),
    (  6856, 9294,   8838, 11948), (  4899, 9403,   6332, 12122),
    (  3581, 9516,   4641, 12300), (  2558, 9631,   3325, 12482),
    (  1870, 9747,   2437, 12668), (  1336, 9865,   1746, 12857),
    (   976, 9986,   1279, 13050), (   698, 10109,   917, 13247),
    (   510, 10235,   672, 13449), (   365, 10362,   481, 13654),
    (   267, 10492,   353, 13863), (   191, 10624,   253, 14077),
    (   139, 10758,   186, 14294), (   100, 10896,   133, 14516),
    (    73, 11035,    98, 14743), (    52, 11177,    70, 14974),
    (    38, 11321,    51, 15210), (    28, 11469,    37, 15450),
    (    20, 11618,    27, 15695), (    15, 11770,    20, 15945),
    (    11, 11925,    15, 16200), (     8, 12082,    11, 16460),
    (     6, 12242,     8, 16725), (     4, 12405,     6, 16995),
    (     3, 12570,     4, 17270), (     3, 12739,     3, 17551),
    (     2, 12911,     3, 17837), (     2, 13085,     2, 18129) ]

def ep80BinsNat : List (Nat × Nat) :=
  epBandsNat.flatMap fun (af, bf, ag, bg) => [(af, bf), (ag, bg)]

def ep80StaircaseNat : List (Nat × Nat × Nat) :=
  [ (   1,    9, 2290), (   9,   54, 4110), (  54,  201, 5469),
    ( 201,  489, 6400), ( 489,  866, 7000), ( 866, 1235, 7375),
    (1235, 1532, 7603), (1532, 1743, 7740), (1743, 1881, 7821),
    (1881, 2000, 7869) ]

def checkEpBandNat (k : Nat) : Bool :=
  let (af, bf, ag, bg) := epBandsNat.getD k (0, 0, 0, 0)
  let kf_lo := kfLoTab.getD k 0
  let kf_hi := kfLoTab.getD (k + 1) 0 + 1
  let kg_lo := kgLoTab.getD k 0
  let kg_hi := kgLoTab.getD (k + 1) 0 + 1
  let Rk10 := 440 + 5 * k
  let D2 : Nat := 2000000
  let D2_16 := pow16Nat D2
  let ok_b := decide (bf * Rk10 ≤ kf_lo * 500) && decide (bg * Rk10 ≤ kg_lo * 500)
  if 500 * k ≤ 12889 then
    let num := 12889 - 500 * k
    let q := num / 1000
    let r := num % 1000
    let dr16 := pow16Nat (D2 - 87 * r)
    ok_b &&
      decide (2 ^ q * D2_16 * 6 * kf_hi ≤ af * 1000 * dr16) &&
      decide (2 ^ q * D2_16 * 6 * kg_hi ≤ ag * 1000 * dr16)
  else
    let negNum := 500 * k - 12889
    let qAbs := (negNum + 999) / 1000
    let r := 1000 * qAbs - negNum
    let dr16 := pow16Nat (D2 - 87 * r)
    ok_b &&
      decide (D2_16 * 6 * kf_hi ≤ af * 1000 * 2 ^ qAbs * dr16) &&
      decide (D2_16 * 6 * kg_hi ≤ ag * 1000 * 2 ^ qAbs * dr16)

def checkEp80StepNat (d_cur d_next B_1000 : Nat) : Bool :=
  let D := 80000 * d_cur
  decide (B_1000 * 100 * pow16Nat D ≤ sumCertNum d_cur ep80BinsNat) &&
  decide (d_next * pow128Nat 128000 ≤ pow128Nat (128000 + B_1000))

def checkDroppedBandNat (k : Nat) : Bool :=
  let d10k := 124889 - 5000 * k
  let q := d10k / 10000
  let r := d10k % 10000
  let D4 : Nat := 40000000
  let p4 := pow4Nat (D4 + 691 * r)
  let rhs := 1000000000 * pow4Nat D4
  let kf_lo := kfLoTab.getD k 0
  let kg_lo := kgLoTab.getD k 0
  decide (rhs ≤ 2 ^ q * p4 * 6 * kf_lo * 394) &&
  decide (rhs ≤ 2 ^ q * p4 * 6 * kg_lo * 394)

/-- Pure kernel certificates connecting the EXACT 670-bin `EI` formula to both stall & divergence! -/
theorem ep80_dominance_cert : (List.range 40).all checkEpBandNat = true := by decide
theorem ep80_staircase_cert : ep80StaircaseNat.all (fun t => checkEp80StepNat t.1 t.2.1 t.2.2) = true := by decide
theorem dropped_bins_cert :
    (List.range 15).all checkDroppedBandNat = true ∧
    1000000000 * pow4Nat 40000000 ≤ 2 ^ 5 * pow4Nat (40000000 + 691 * 889) * 6 * kgLoTab.getD 15 0 * 394 ∧
    100 * 10000 ≤ 2 ^ 12 * 6 * 394 := by decide

/-- Tight 8th-power dropped-bin check certifying `bin.a * (387 / 10000) ≥ 100` for all 424 dropped bins
    (covering both `v109`'s `exc = 0.0387` and `v86`'s `exc = 0.0394`). -/
def checkDroppedBandNat_v109 (k : Nat) : Bool :=
  let d10k := 124889 - 5000 * k
  let q := d10k / 10000
  let r := d10k % 10000
  let D8 : Nat := 80000000
  let p8 := pow8Nat (D8 + 691 * r)
  let rhs := 1000000000 * pow8Nat D8
  let kf_lo := kfLoTab.getD k 0
  let kg_lo := kgLoTab.getD k 0
  decide (rhs ≤ 2 ^ q * p8 * 6 * kf_lo * 387) &&
  decide (rhs ≤ 2 ^ q * p8 * 6 * kg_lo * 387)

theorem dropped_bins_v109_cert :
    (List.range 15).all checkDroppedBandNat_v109 = true ∧
    1000000000 * pow8Nat 80000000 ≤ 2 ^ 5 * pow8Nat (80000000 + 691 * 889) * 6 * kgLoTab.getD 15 0 * 387 ∧
    100 * 10000 ≤ 2 ^ 12 * 6 * 387 := by decide

/-- Scaled upper bound (in `10⁻⁶` units) on `sumB` of all 246 kept bins in v86's `C < 100` filter. -/
def keptBugCeil1e6 : Nat :=
  let uf := (List.range 25).foldl (fun acc j =>
    let k := 15 + j
    let num := (kfLoTab.getD (k + 1) 0 + 1) * 5000
    let den := 435 + 5 * k
    acc + (num + den - 1) / den) 0
  let ug514 := ((kgLoTab.getD 16 0 + 1) * 1000 + 513) / 514
  let ug := (List.range 24).foldl (fun acc j =>
    let k := 16 + j
    let num := (kgLoTab.getD (k + 1) 0 + 1) * 5000
    let den := 435 + 5 * k
    acc + (num + den - 1) / den) 0
  uf + ug514 + ug

theorem kept_bins_sumB_cert : keptBugCeil1e6 ≤ 6700000 := by decide
theorem buggy_670_cert : pow128Nat 12800 < 1000 * pow128Nat (12800 - 670) := by decide

/-- Exact bin constructor matching `model_bn254_v6.py:959`:
    `I = 30.0 + 0.1*S`, `F = I + 0.1 = (301 + S)/10`,
    `a = 2^(O - F) * 6 * J = exp((O - F) * ln2) * 6 * J`, `b = J * ln(F / I)`. -/
def v86_EI_bin {R : Type} [ExpField R] (O ln2 : R) (lnF J : Nat → R) (S : Nat) : Bin R :=
  ⟨ExpField.exp ((O - ofNat (301 + S) / ofNat 10) * ln2) * ofNat 6 * J S, J S * lnF S⟩

def rangeBins {R : Type} (f : Nat → Bin R) : Nat → Nat → List (Bin R)
  | _, 0 => []
  | lo, n + 1 => f lo :: rangeBins f (lo + 1) n

theorem rangeBins_split {R : Type} (f : Nat → Bin R) :
    ∀ (lo m n : Nat), rangeBins f lo (m + n) = rangeBins f lo m ++ rangeBins f (lo + m) n
  | _, 0, _ => by simp [rangeBins]
  | lo, m + 1, n => by
    simp only [Nat.succ_add, rangeBins, List.cons_append]
    rw [rangeBins_split f (lo + 1) m n, show lo + 1 + m = lo + (m + 1) by omega]

/-- Exact 670-bin table of v86 `model_bn254_v6.py:956-959` (`335` bins on `f`-side + `335` on `g`-side). -/
def v86_EI_bins_exact {R : Type} [ExpField R] (O ln2 : R) (lnF kf kg : Nat → R) : List (Bin R) :=
  rangeBins (v86_EI_bin O ln2 lnF kf) 0 335 ++ rangeBins (v86_EI_bin O ln2 lnF kg) 0 335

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

private theorem sub_le_sub {R : Type} [LinOrdField R] {a b c d : R}
    (h1 : a ≤ c) (h2 : d ≤ b) : a - b ≤ c - d := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add h1 (neg_le_neg h2)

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

/-- Helper: `exp (q * ln2) = powR 2 q` and `exp (-q * ln2) = 1 / powR 2 q` when `exp ln2 = 2`. -/
private theorem exp_nat_mul_ln2 {R : Type} [ExpField R] {ln2 : R} (h2 : ExpField.exp ln2 = ofNat 2)
    (q : Nat) : ExpField.exp (ofNat q * ln2) = ofNat (2 ^ q) := by
  rw [← ExpField.exp_powR, h2, ofNat_pow]

private theorem exp_neg_nat_mul_ln2 {R : Type} [ExpField R] {ln2 : R} (h2 : ExpField.exp ln2 = ofNat 2)
    (q : Nat) : ExpField.exp (-(ofNat q * ln2)) = (1 : R) / ofNat (2 ^ q) := by
  rw [ExpField.exp_neg, exp_nat_mul_ln2 h2 q]

/-- **END-TO-END 670-BIN `EI` AUDIT ACROSS THE EXCESS BAND `exc ∈ [0.0387, 0.0394]`:**
    Covers both `v109` (`exc = 387 / 10000`) and `v86` (`exc = 394 / 10000`) in one theorem.
    Takes explicit mathematical hypotheses (`ExpField R`, `exp ln2 = 2`, `O ∈ [56.4889, 56.489]`,
    `exp (lnF S) = (301 + S)/(300 + S)`, monotonicity + `≥ 1` + the 41-point Dickman `κ_ρ` grid
    bounds `kfLoTab`/`kgLoTab`, and any `C < 100` filter `keep`) and proves:
      1. True 670-bin `EI` fails the non-stalling gate (`1999/2000 ≤ h_true` and
         `surplus_u < 10 * TEXC_REL`) for every iterate and every fixed point `h_true ∈ [0, 1]`.
      2. Buggy `C < 100` filtered 670-bin `EI` strictly diverges (`h_bug < 999/1000` and
         `2 * (1 - h_true) < 1 - h_bug`) for every iterate `n ≥ 1` and every fixed point `h_bug ≤ 1`. -/
theorem bn254_exact_670bin_EI_audit_band {R : Type} [ExpField R]
    (O ln2 exc : R) (lnF kf kg : Nat → R) (keep : Bin R → Bool)
    (hln2 : ExpField.exp ln2 = ofNat 2)
    (hO_lo : ofNat 564889 / ofNat 10000 ≤ O)
    (hO_hi : O ≤ ofNat 56489 / ofNat 1000)
    (hexc_lo : ofNat 387 / ofNat 10000 ≤ exc)
    (hexc_hi : exc ≤ ofNat 394 / ofNat 10000)
    (hlnF : ∀ S : Nat, S < 335 → ExpField.exp (lnF S) = ofNat (301 + S) / ofNat (300 + S))
    (hkf_ge1 : ∀ S : Nat, (1 : R) ≤ kf S)
    (hkg_ge1 : ∀ S : Nat, (1 : R) ≤ kg S)
    (hkf_mono : ∀ S1 S2 : Nat, S1 ≤ S2 → kf S1 ≤ kf S2)
    (hkg_mono : ∀ S1 S2 : Nat, S1 ≤ S2 → kg S1 ≤ kg S2)
    (hkf_lo_grid : ∀ k : Nat, k < 40 → ofNat (kfLoTab.getD k 0) / ofNat 1000 ≤ kf (135 + 5 * k))
    (hkf_hi_grid : ∀ k : Nat, k < 40 → kf (139 + 5 * k) ≤ ofNat (kfLoTab.getD (k + 1) 0 + 1) / ofNat 1000)
    (hkg_lo_grid : ∀ k : Nat, k < 40 → ofNat (kgLoTab.getD k 0) / ofNat 1000 ≤ kg (135 + 5 * k))
    (hkg_hi_grid : ∀ k : Nat, k < 40 → kg (139 + 5 * k) ≤ ofNat (kgLoTab.getD (k + 1) 0 + 1) / ofNat 1000)
    (hkeep : ∀ bin : Bin R, keep bin = true → bin.a * exc < ofNat 100) :
    let E_exact := v86_EI_bins_exact O ln2 lnF kf kg
    let E_bug := E_exact.filter keep
    let texc_rel : R := ofNat 2 / ofNat 1000000
    (∀ n : Nat, ofNat 1999 / ofNat 2000 ≤ peelIter E_exact exc n ∧
      surplus_u E_exact exc (peelIter E_exact exc n) < ofNat 10 * texc_rel) ∧
    (∀ h_true : R, 0 ≤ h_true → h_true ≤ 1 → G_op E_exact exc h_true = h_true →
      ofNat 1999 / ofNat 2000 ≤ h_true ∧ surplus_u E_exact exc h_true < ofNat 10 * texc_rel) ∧
    (∀ n : Nat, 1 ≤ n → peelIter E_bug exc n < ofNat 999 / ofNat 1000 ∧
      ofNat 2 * (1 - peelIter E_exact exc n) < 1 - peelIter E_bug exc n) ∧
    (∀ h_true h_bug : R, 0 ≤ h_true → h_true ≤ 1 → G_op E_exact exc h_true = h_true →
      h_bug ≤ 1 → G_op E_bug exc h_bug = h_bug →
      h_bug < ofNat 999 / ofNat 1000 ∧ ofNat 2 * (1 - h_true) < 1 - h_bug) := by
  intro E_exact E_bug texc_rel
  let exc394 : R := ofNat 394 / ofNat 10000
  let exc387 : R := ofNat 387 / ofNat 10000
  rcases ln2_bracket hln2 with ⟨hln2_lo, hln2_hi⟩
  have hln2_pos : (0 : R) < ln2 := lt_trans (div_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))) hln2_lo
  have hlnF_bounds : ∀ S : Nat, S < 335 →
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
  -- BinsPosA for `E_exact`
  have hE_pos : BinsPosA E_exact := by
    intro bin hmem
    have hside : ∀ (J : Nat → R), (∀ S, (1 : R) ≤ J S) →
        bin ∈ rangeBins (v86_EI_bin O ln2 lnF J) 0 335 → (0 : R) < bin.a ∧ (0 : R) ≤ bin.b := by
      intro J hJ hm
      rcases (mem_rangeBins_iff _ 0 335 bin).mp hm with ⟨S, hS, rfl⟩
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
  have hexc387_nn : (0 : R) ≤ exc387 := by
    dsimp only [exc387]; rw [div_eq_mul_inv]
    exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos (ofNat_pos (by decide))))
  have hexc_nn : (0 : R) ≤ exc := le_trans _ _ _ hexc387_nn hexc_lo
  have hexc394_nn : (0 : R) ≤ exc394 := le_trans _ _ _ hexc_nn hexc_hi
  -- Part A: Prove `∀ h ≤ 1, B_op (ep80BinsNat.map natPairToBin) exc394 h ≤ B_op E_exact exc h`!
  have hdom_ep80_exc : ∀ h : R, h ≤ 1 →
      B_op (ep80BinsNat.map natPairToBin) exc394 h ≤ B_op E_exact exc394 h := by
    intro h hh
    have hband_dom : ∀ k : Nat, k < 40 →
        let (af, bf, ag, bg) := epBandsNat.getD k (0, 0, 0, 0)
        (ofNat bf / ofNat 100000) * ExpField.exp (-(ofNat af * exc394 * (1 - h))) ≤
          B_op (rangeBins (v86_EI_bin O ln2 lnF kf) (135 + 5 * k) 5) exc394 h ∧
        (ofNat bg / ofNat 100000) * ExpField.exp (-(ofNat ag * exc394 * (1 - h))) ≤
          B_op (rangeBins (v86_EI_bin O ln2 lnF kg) (135 + 5 * k) 5) exc394 h := by
      intro k hk
      have hchk := List.all_eq_true.mp ep80_dominance_cert k (List.mem_range.mpr hk)
      unfold checkEpBandNat at hchk
      dsimp only at hchk ⊢
      -- Bound `exp((O - (301 + (135 + 5*k + s))/10) * ln2)` uniformly for `s < 5`
      -- Notice `301 + 135 + 5*k + s = 436 + 5*k + s ≥ 436 + 5*k`!
      have hexp_band_ub : ∀ (s : Nat), s < 5 →
          ∀ (af_hi k_hi_n : Nat) (J : Nat → R),
            (0 : R) ≤ J (135 + 5 * k + s) →
            J (135 + 5 * k + s) ≤ ofNat k_hi_n / ofNat 1000 →
            (if 500 * k ≤ 12889 then
              let num := 12889 - 500 * k; let q := num / 1000; let r := num % 1000
              2 ^ q * pow16Nat 2000000 * 6 * k_hi_n ≤ af_hi * 1000 * pow16Nat (2000000 - 87 * r)
            else
              let negNum := 500 * k - 12889; let qAbs := (negNum + 999) / 1000; let r := 1000 * qAbs - negNum
              pow16Nat 2000000 * 6 * k_hi_n ≤ af_hi * 1000 * 2 ^ qAbs * pow16Nat (2000000 - 87 * r)) →
            (v86_EI_bin O ln2 lnF J (135 + 5 * k + s)).a ≤ ofNat af_hi := by
        intro s hs af_hi k_hi_n J hJ_nn hJ_ub hnat_a
        simp only [v86_EI_bin]
        have hF_ge : (ofNat (436 + 5 * k) : R) / ofNat 10 ≤ ofNat (301 + (135 + 5 * k + s)) / ofNat 10 := by
          rw [div_eq_mul_inv (ofNat (436 + 5 * k)), div_eq_mul_inv (ofNat (301 + (135 + 5 * k + s)))]
          exact mul_le_mul_of_nonneg_right (ofNat_le_ofNat (by omega)) (le_of_lt (inv_pos (ofNat_pos (by decide))))
        have hdiff_le : O - ofNat (301 + (135 + 5 * k + s)) / ofNat 10 ≤
            ofNat 56489 / ofNat 1000 - ofNat (436 + 5 * k) / ofNat 10 :=
          sub_le_sub hO_hi hF_ge
        have h1000_pos : (0 : R) < ofNat 1000 := ofNat_pos (by decide)
        have h10_pos : (0 : R) < ofNat 10 := ofNat_pos (by decide)
        have hD2_pos : (0 : R) < ofNat 2000000 := ofNat_pos (by decide)
        have hD2_16_pos : (0 : R) < ofNat (pow16Nat 2000000) := by
          rw [pow16Nat_eq, ofNat_pow]; exact powR_pos hD2_pos 16
        -- Helper: for any `r < 1000`, `exp ((ofNat r / 1000) * ln2) ≤ ofNat (pow16Nat 2000000) / ofNat (pow16Nat (2000000 - 87 * r))`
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
        have hF1000 : (ofNat (436 + 5 * k) : R) / ofNat 10 = ofNat (100 * (436 + 5 * k)) / ofNat 1000 := by
          have h100_ne : (ofNat 100 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
          rw [ofNat_mul, show (ofNat 1000 : R) = ofNat 100 * ofNat 10 by rw [← ofNat_mul],
              ← div_mul_div_eq _ _ _ _ h100_ne (ne_of_lt h10_pos).symm,
              div_eq_mul_inv (ofNat 100), mul_inv_cancel _ h100_ne, one_mul]
        by_cases hpos : 500 * k ≤ 12889
        · simp only [hpos, ↓reduceIte] at hnat_a
          let num := 12889 - 500 * k
          let q := num / 1000
          let r := num % 1000
          have hnum_eq : 100 * (436 + 5 * k) + num = 56489 := by dsimp only [num]; omega
          have hqr_eq : num = 1000 * q + r := (Nat.div_add_mod num 1000).symm
          have hdiff_split : (ofNat 56489 : R) / ofNat 1000 - ofNat (436 + 5 * k) / ofNat 10 =
              ofNat q + ofNat r / ofNat 1000 := by
            rw [hF1000, ← hnum_eq, ofNat_add, div_eq_mul_inv _ (ofNat 1000), right_distrib,
                ← div_eq_mul_inv (ofNat (100 * (436 + 5 * k))), ← div_eq_mul_inv (ofNat num)]
            have hcan : (ofNat (100 * (436 + 5 * k)) / ofNat 1000 : R) + ofNat num / ofNat 1000 -
                ofNat (100 * (436 + 5 * k)) / ofNat 1000 = ofNat num / ofNat 1000 := by
              rw [sub_eq_add_neg, add_comm (ofNat (100 * (436 + 5 * k)) / ofNat 1000), add_assoc,
                  add_neg_cancel, add_zero]
            rw [hcan, hqr_eq, ofNat_add, ofNat_mul, div_eq_mul_inv _ (ofNat 1000), right_distrib,
                mul_comm (ofNat 1000), mul_assoc, mul_inv_cancel _ (ne_of_lt h1000_pos).symm, mul_one,
                ← div_eq_mul_inv]
          have hexp_ub : ExpField.exp ((O - ofNat (301 + (135 + 5 * k + s)) / ofNat 10) * ln2) ≤
              ofNat (2 ^ q) * (ofNat (pow16Nat 2000000) / ofNat (pow16Nat (2000000 - 87 * r))) := by
            have h1 := ExpField.exp_mono (mul_le_mul_of_nonneg_right hdiff_le (le_of_lt hln2_pos))
            rw [hdiff_split, right_distrib, ExpField.exp_add, exp_nat_mul_ln2 hln2 q] at h1
            exact le_trans _ _ _ h1 (mul_le_mul_of_nonneg_left (hexp_r_ub r (Nat.mod_lt num (by decide)))
              (ofNat_le_ofNat (Nat.zero_le _)))
          have hdr_pos : (0 : R) < ofNat (pow16Nat (2000000 - 87 * r)) := by
            have : r < 1000 := Nat.mod_lt num (by decide)
            rw [pow16Nat_eq, ofNat_pow]; exact powR_pos (ofNat_pos (by omega)) 16
          have ha_step := mul_le_mul (mul_le_mul_of_nonneg_right hexp_ub (ofNat_le_ofNat (Nat.zero_le 6))) hJ_ub
            hJ_nn
            (mul_nonneg _ _ (mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (div_pos hD2_16_pos hdr_pos))) (ofNat_le_ofNat (Nat.zero_le 6)))
          have hden_pos : (0 : R) < ofNat 1000 * ofNat (pow16Nat (2000000 - 87 * r)) := mul_pos h1000_pos hdr_pos
          have hnatR : (ofNat (2 ^ q * pow16Nat 2000000 * 6 * k_hi_n) : R) ≤
              ofNat (af_hi * 1000 * pow16Nat (2000000 - 87 * r)) := ofNat_le_ofNat hnat_a
          have hfin := mul_le_mul_of_nonneg_right hnatR (le_of_lt (inv_pos hden_pos))
          have hinv_d : (1 : R) / (ofNat 1000 * ofNat (pow16Nat (2000000 - 87 * r))) =
              (1 / ofNat 1000) * (1 / ofNat (pow16Nat (2000000 - 87 * r))) := by
            have := div_mul_div_eq (1 : R) 1 (ofNat 1000) (ofNat (pow16Nat (2000000 - 87 * r)))
              (ne_of_lt h1000_pos).symm (ne_of_lt hdr_pos).symm
            simpa [one_mul] using this.symm
          have hLHS_eq : (ofNat (2 ^ q * pow16Nat 2000000 * 6 * k_hi_n) : R) *
              (1 / (ofNat 1000 * ofNat (pow16Nat (2000000 - 87 * r)))) =
              ofNat (2 ^ q) * (ofNat (pow16Nat 2000000) / ofNat (pow16Nat (2000000 - 87 * r))) *
              ofNat 6 * (ofNat k_hi_n / ofNat 1000) := by
            rw [ofNat_mul, ofNat_mul, ofNat_mul, hinv_d,
                div_eq_mul_inv (ofNat (pow16Nat 2000000)), div_eq_mul_inv (ofNat k_hi_n)]
            have hre : ∀ a b c d e f : R, (a * b * c * d) * (e * f) = a * (b * f) * c * (d * e) :=
              fun a b c d e f => by ac_rfl
            exact hre _ _ _ _ _ _
          have hRHS_eq : (ofNat (af_hi * 1000 * pow16Nat (2000000 - 87 * r)) : R) *
              (1 / (ofNat 1000 * ofNat (pow16Nat (2000000 - 87 * r)))) = ofNat af_hi := by
            rw [ofNat_mul, ofNat_mul, mul_assoc (ofNat af_hi), mul_assoc (ofNat af_hi),
                mul_inv_cancel _ (ne_of_lt hden_pos).symm, mul_one]
          rw [hLHS_eq, hRHS_eq] at hfin
          exact le_trans _ _ _ ha_step hfin
        · simp only [hpos, ↓reduceIte] at hnat_a
          let negNum := 500 * k - 12889
          let qAbs := (negNum + 999) / 1000
          let r := 1000 * qAbs - negNum
          have hneg_eq : 56489 + negNum = 100 * (436 + 5 * k) := by dsimp only [negNum]; omega
          have hqr_eq : negNum + r = 1000 * qAbs := by dsimp only [qAbs, r]; omega
          have hr_lt : r < 1000 := by dsimp only [qAbs, r]; omega
          have hdiff_split : (ofNat 56489 : R) / ofNat 1000 - ofNat (436 + 5 * k) / ofNat 10 =
              -(ofNat qAbs) + ofNat r / ofNat 1000 := by
            rw [hF1000, ← hneg_eq, ofNat_add, div_eq_mul_inv (ofNat 56489 + ofNat negNum), right_distrib,
                ← div_eq_mul_inv (ofNat 56489), ← div_eq_mul_inv (ofNat negNum)]
            have hcan : (ofNat 56489 / ofNat 1000 : R) -
                (ofNat 56489 / ofNat 1000 + ofNat negNum / ofNat 1000) = -(ofNat negNum / ofNat 1000) := by
              rw [sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]
            rw [hcan]
            have hsum : (ofNat negNum / ofNat 1000 : R) + ofNat r / ofNat 1000 = ofNat qAbs := by
              rw [div_eq_mul_inv (ofNat negNum), div_eq_mul_inv (ofNat r), ← right_distrib,
                  ← ofNat_add, hqr_eq, ofNat_mul, mul_comm (ofNat 1000), mul_assoc,
                  mul_inv_cancel _ (ne_of_lt h1000_pos).symm, mul_one]
            have hstep := congrArg (fun t => -(ofNat qAbs) + -(ofNat negNum / ofNat 1000) + t) hsum
            have hL : -(ofNat qAbs : R) + -(ofNat negNum / ofNat 1000) +
                (ofNat negNum / ofNat 1000 + ofNat r / ofNat 1000) = -(ofNat qAbs) + ofNat r / ofNat 1000 := by
              rw [add_assoc (-(ofNat qAbs)), ← add_assoc (-(ofNat negNum / ofNat 1000)),
                  neg_add_cancel, zero_add]
            have hR : -(ofNat qAbs : R) + -(ofNat negNum / ofNat 1000) + ofNat qAbs =
                -(ofNat negNum / ofNat 1000) := by
              rw [add_comm (-(ofNat qAbs)), add_assoc, neg_add_cancel, add_zero]
            rw [hL, hR] at hstep; exact hstep.symm
          have hexp_ub : ExpField.exp ((O - ofNat (301 + (135 + 5 * k + s)) / ofNat 10) * ln2) ≤
              (1 / ofNat (2 ^ qAbs)) * (ofNat (pow16Nat 2000000) / ofNat (pow16Nat (2000000 - 87 * r))) := by
            have h1 := ExpField.exp_mono (mul_le_mul_of_nonneg_right hdiff_le (le_of_lt hln2_pos))
            rw [hdiff_split, right_distrib, neg_mul, ExpField.exp_add, exp_neg_nat_mul_ln2 hln2 qAbs] at h1
            exact le_trans _ _ _ h1 (mul_le_mul_of_nonneg_left (hexp_r_ub r hr_lt)
              (le_of_lt (inv_pos (ofNat_pos (Nat.pow_pos (by decide))))))
          have hdr_pos : (0 : R) < ofNat (pow16Nat (2000000 - 87 * r)) := by
            rw [pow16Nat_eq, ofNat_pow]; exact powR_pos (ofNat_pos (by omega)) 16
          have h2q_pos : (0 : R) < ofNat (2 ^ qAbs) := ofNat_pos (Nat.pow_pos (by decide))
          have hden_pos : (0 : R) < ofNat 1000 * ofNat (2 ^ qAbs) * ofNat (pow16Nat (2000000 - 87 * r)) :=
            mul_pos (mul_pos h1000_pos h2q_pos) hdr_pos
          have ha_step := mul_le_mul (mul_le_mul_of_nonneg_right hexp_ub (ofNat_le_ofNat (Nat.zero_le 6))) hJ_ub
            hJ_nn
            (mul_nonneg _ _ (mul_nonneg _ _ (le_of_lt (inv_pos h2q_pos)) (le_of_lt (div_pos hD2_16_pos hdr_pos))) (ofNat_le_ofNat (Nat.zero_le 6)))
          have hnatR : (ofNat (pow16Nat 2000000 * 6 * k_hi_n) : R) ≤
              ofNat (af_hi * 1000 * 2 ^ qAbs * pow16Nat (2000000 - 87 * r)) := ofNat_le_ofNat hnat_a
          have hfin := mul_le_mul_of_nonneg_right hnatR (le_of_lt (inv_pos hden_pos))
          have hinv_d : (1 : R) / (ofNat 1000 * ofNat (2 ^ qAbs) * ofNat (pow16Nat (2000000 - 87 * r))) =
              (1 / ofNat 1000) * (1 / ofNat (2 ^ qAbs)) * (1 / ofNat (pow16Nat (2000000 - 87 * r))) := by
            have h1 := div_mul_div_eq (1 : R) 1 (ofNat 1000) (ofNat (2 ^ qAbs))
              (ne_of_lt h1000_pos).symm (ne_of_lt h2q_pos).symm
            have h2 := div_mul_div_eq (1 : R) 1 (ofNat 1000 * ofNat (2 ^ qAbs)) (ofNat (pow16Nat (2000000 - 87 * r)))
              (ne_of_lt (mul_pos h1000_pos h2q_pos)).symm (ne_of_lt hdr_pos).symm
            rw [one_mul] at h1 h2; rw [← h2, ← h1]
          have hLHS_eq : (ofNat (pow16Nat 2000000 * 6 * k_hi_n) : R) *
              (1 / (ofNat 1000 * ofNat (2 ^ qAbs) * ofNat (pow16Nat (2000000 - 87 * r)))) =
              (1 / ofNat (2 ^ qAbs)) * (ofNat (pow16Nat 2000000) / ofNat (pow16Nat (2000000 - 87 * r))) *
              ofNat 6 * (ofNat k_hi_n / ofNat 1000) := by
            rw [ofNat_mul, ofNat_mul, hinv_d,
                div_eq_mul_inv (ofNat (pow16Nat 2000000)), div_eq_mul_inv (ofNat k_hi_n)]
            have hre : ∀ a b c d e f : R, (a * b * c) * (d * e * f) = e * (a * f) * b * (c * d) :=
              fun a b c d e f => by ac_rfl
            exact hre _ _ _ _ _ _
          have hRHS_eq : (ofNat (af_hi * 1000 * 2 ^ qAbs * pow16Nat (2000000 - 87 * r)) : R) *
              (1 / (ofNat 1000 * ofNat (2 ^ qAbs) * ofNat (pow16Nat (2000000 - 87 * r)))) = ofNat af_hi := by
            rw [ofNat_mul, ofNat_mul, ofNat_mul,
                mul_assoc (ofNat af_hi), mul_assoc (ofNat af_hi), mul_assoc (ofNat af_hi),
                mul_inv_cancel _ (ne_of_lt hden_pos).symm, mul_one]
          rw [hLHS_eq, hRHS_eq] at hfin
          exact le_trans _ _ _ ha_step hfin
      -- Helper for sumB lower bound on 5-bin band `k`
      have hsumB_band_lb : ∀ (b_lo_1e5 k_lo_n : Nat) (J : Nat → R),
          (∀ s : Nat, s < 5 → ofNat k_lo_n / ofNat 1000 ≤ J (135 + 5 * k + s)) →
          b_lo_1e5 * (440 + 5 * k) ≤ k_lo_n * 500 →
          ofNat b_lo_1e5 / ofNat 100000 ≤ sumB (rangeBins (v86_EI_bin O ln2 lnF J) (135 + 5 * k) 5) := by
        intro b_lo_1e5 k_lo_n J hJ_lb hnat_b
        have hterm_ge : ∀ s : Nat, s < 5 →
            (ofNat k_lo_n / ofNat 1000 : R) * ((1 : R) / ofNat (440 + 5 * k)) ≤
              (v86_EI_bin O ln2 lnF J (135 + 5 * k + s)).b := by
          intro s hs
          simp only [v86_EI_bin]
          have hln_ge : (1 : R) / ofNat (440 + 5 * k) ≤ lnF (135 + 5 * k + s) :=
            le_trans _ _ _ (inv_le_inv (ofNat_pos (by omega : 0 < 301 + (135 + 5 * k + s)))
              (ofNat_le_ofNat (by omega))) (hlnF_bounds (135 + 5 * k + s) (by omega)).1
          have hkl_nn : (0 : R) ≤ ofNat k_lo_n / ofNat 1000 := by
            rw [div_eq_mul_inv]; exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos (ofNat_pos (by decide))))
          exact mul_le_mul (hJ_lb s hs) hln_ge (le_of_lt (inv_pos (ofNat_pos (by omega))))
            (le_trans _ _ _ hkl_nn (hJ_lb s hs))
        have h5sum : ofNat 5 * ((ofNat k_lo_n / ofNat 1000 : R) * ((1 : R) / ofNat (440 + 5 * k))) ≤
            sumB (rangeBins (v86_EI_bin O ln2 lnF J) (135 + 5 * k) 5) := by
          simp only [rangeBins, sumB, List.foldr_cons, List.foldr_nil]
          have h0 := hterm_ge 0 (by decide)
          have h1 := hterm_ge 1 (by decide)
          have h2 := hterm_ge 2 (by decide)
          have h3 := hterm_ge 3 (by decide)
          have h4 := hterm_ge 4 (by decide)
          have hsum5 : ∀ x : R, ofNat 5 * x = x + (x + (x + (x + (x + 0)))) := fun x => by
            simp only [ofNat, right_distrib, one_mul, zero_add, add_zero, add_assoc]
          rw [hsum5]
          have hadd := add_le_add h0 (add_le_add h1 (add_le_add h2 (add_le_add h3 (add_le_add h4 (le_refl 0)))))
          simpa [Nat.add_assoc] using hadd
        have hnat_step : (ofNat b_lo_1e5 : R) / ofNat 100000 ≤
            ofNat 5 * ((ofNat k_lo_n / ofNat 1000 : R) * ((1 : R) / ofNat (440 + 5 * k))) := by
          have hden_pos : (0 : R) < ofNat 100000 * ofNat (440 + 5 * k) :=
            mul_pos (ofNat_pos (by decide)) (ofNat_pos (by omega))
          have hnatR : (ofNat (b_lo_1e5 * (440 + 5 * k)) : R) ≤ ofNat (k_lo_n * 500) := ofNat_le_ofNat hnat_b
          have hm := mul_le_mul_of_nonneg_right hnatR (le_of_lt (inv_pos hden_pos))
          have h1e5_ne : (ofNat 100000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
          have h1k_ne : (ofNat 1000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
          have h100_ne : (ofNat 100 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
          have hRk_ne : (ofNat (440 + 5 * k) : R) ≠ 0 := (ne_of_lt (ofNat_pos (by omega))).symm
          have hinv : (1 : R) / (ofNat 100000 * ofNat (440 + 5 * k)) =
              (1 / ofNat 100000) * (1 / ofNat (440 + 5 * k)) := by
            have := div_mul_div_eq (1 : R) 1 (ofNat 100000) (ofNat (440 + 5 * k)) h1e5_ne hRk_ne
            simpa [one_mul] using this.symm
          have hL : (ofNat (b_lo_1e5 * (440 + 5 * k)) : R) * (1 / (ofNat 100000 * ofNat (440 + 5 * k))) =
              ofNat b_lo_1e5 / ofNat 100000 := by
            rw [ofNat_mul, hinv, div_eq_mul_inv (ofNat b_lo_1e5)]
            have hre : (ofNat b_lo_1e5 : R) * ofNat (440 + 5 * k) * ((1 / ofNat 100000) * (1 / ofNat (440 + 5 * k))) =
                (ofNat (440 + 5 * k) * (1 / ofNat (440 + 5 * k))) * (ofNat b_lo_1e5 * (1 / ofNat 100000)) := by ac_rfl
            rw [hre, mul_inv_cancel _ hRk_ne, one_mul]
          have hR : (ofNat (k_lo_n * 500) : R) * (1 / (ofNat 100000 * ofNat (440 + 5 * k))) =
              ofNat 5 * ((ofNat k_lo_n / ofNat 1000 : R) * ((1 : R) / ofNat (440 + 5 * k))) := by
            rw [ofNat_mul, hinv, div_eq_mul_inv (ofNat k_lo_n),
                show (ofNat 500 : R) = ofNat 5 * ofNat 100 by rw [← ofNat_mul],
                show (ofNat 100000 : R) = ofNat 100 * ofNat 1000 by rw [← ofNat_mul]]
            have hinv2 : (1 : R) / (ofNat 100 * ofNat 1000) = (1 / ofNat 100) * (1 / ofNat 1000) := by
              have := div_mul_div_eq (1 : R) 1 (ofNat 100) (ofNat 1000) h100_ne h1k_ne
              simpa [one_mul] using this.symm
            rw [hinv2]
            have hre : (ofNat k_lo_n : R) * (ofNat 5 * ofNat 100) * ((1 / ofNat 100 * (1 / ofNat 1000)) * (1 / ofNat (440 + 5 * k))) =
                (ofNat 100 * (1 / ofNat 100)) * (ofNat 5 * (ofNat k_lo_n * (1 / ofNat 1000) * (1 / ofNat (440 + 5 * k)))) := by ac_rfl
            rw [hre, mul_inv_cancel _ h100_ne, one_mul]
          rwa [hL, hR] at hm
        exact le_trans _ _ _ hnat_step h5sum
      -- Split `checkEpBandNat` boolean conjuncts and apply `coarse_bin_le_group` to both `f` and `g`!
      by_cases hpos : 500 * k ≤ 12889
      · simp only [hpos, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨hbf, hbg⟩, haf⟩, hag⟩
        constructor
        · apply coarse_bin_le_group _ _ _ exc394 h hexc394_nn hh
          · intro x hx
            rcases (mem_rangeBins_iff _ _ 5 x).mp hx with ⟨s, hs, rfl⟩
            exact hexp_band_ub s hs _ _ kf (le_trans _ _ _ (le_of_lt zero_lt_one) (hkf_ge1 _))
              (le_trans _ _ _ (hkf_mono _ _ (by omega)) (hkf_hi_grid k hk))
              (by simp only [hpos, ↓reduceIte]; exact haf)
          · intro x hx
            exact (hE_nn x (List.mem_append_left _ (by
              rcases (mem_rangeBins_iff _ _ 5 x).mp hx with ⟨s, hs, rfl⟩
              exact (mem_rangeBins_iff _ 0 335 _).mpr ⟨135 + 5 * k + s, by omega, by simp⟩))).2
          · exact hsumB_band_lb _ _ kf (fun s hs => le_trans _ _ _ (hkf_lo_grid k hk) (hkf_mono _ _ (by omega))) hbf
        · apply coarse_bin_le_group _ _ _ exc394 h hexc394_nn hh
          · intro x hx
            rcases (mem_rangeBins_iff _ _ 5 x).mp hx with ⟨s, hs, rfl⟩
            exact hexp_band_ub s hs _ _ kg (le_trans _ _ _ (le_of_lt zero_lt_one) (hkg_ge1 _))
              (le_trans _ _ _ (hkg_mono _ _ (by omega)) (hkg_hi_grid k hk))
              (by simp only [hpos, ↓reduceIte]; exact hag)
          · intro x hx
            exact (hE_nn x (List.mem_append_right _ (by
              rcases (mem_rangeBins_iff _ _ 5 x).mp hx with ⟨s, hs, rfl⟩
              exact (mem_rangeBins_iff _ 0 335 _).mpr ⟨135 + 5 * k + s, by omega, by simp⟩))).2
          · exact hsumB_band_lb _ _ kg (fun s hs => le_trans _ _ _ (hkg_lo_grid k hk) (hkg_mono _ _ (by omega))) hbg
      · simp only [hpos, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨hbf, hbg⟩, haf⟩, hag⟩
        constructor
        · apply coarse_bin_le_group _ _ _ exc394 h hexc394_nn hh
          · intro x hx
            rcases (mem_rangeBins_iff _ _ 5 x).mp hx with ⟨s, hs, rfl⟩
            exact hexp_band_ub s hs _ _ kf (le_trans _ _ _ (le_of_lt zero_lt_one) (hkf_ge1 _))
              (le_trans _ _ _ (hkf_mono _ _ (by omega)) (hkf_hi_grid k hk))
              (by simp only [hpos, ↓reduceIte]; exact haf)
          · intro x hx
            exact (hE_nn x (List.mem_append_left _ (by
              rcases (mem_rangeBins_iff _ _ 5 x).mp hx with ⟨s, hs, rfl⟩
              exact (mem_rangeBins_iff _ 0 335 _).mpr ⟨135 + 5 * k + s, by omega, by simp⟩))).2
          · exact hsumB_band_lb _ _ kf (fun s hs => le_trans _ _ _ (hkf_lo_grid k hk) (hkf_mono _ _ (by omega))) hbf
        · apply coarse_bin_le_group _ _ _ exc394 h hexc394_nn hh
          · intro x hx
            rcases (mem_rangeBins_iff _ _ 5 x).mp hx with ⟨s, hs, rfl⟩
            exact hexp_band_ub s hs _ _ kg (le_trans _ _ _ (le_of_lt zero_lt_one) (hkg_ge1 _))
              (le_trans _ _ _ (hkg_mono _ _ (by omega)) (hkg_hi_grid k hk))
              (by simp only [hpos, ↓reduceIte]; exact hag)
          · intro x hx
            exact (hE_nn x (List.mem_append_right _ (by
              rcases (mem_rangeBins_iff _ _ 5 x).mp hx with ⟨s, hs, rfl⟩
              exact (mem_rangeBins_iff _ 0 335 _).mpr ⟨135 + 5 * k + s, by omega, by simp⟩))).2
          · exact hsumB_band_lb _ _ kg (fun s hs => le_trans _ _ _ (hkg_lo_grid k hk) (hkg_mono _ _ (by omega))) hbg
    -- Combine all 40 bands across `[135, 335)` + nonnegative `[0, 135)` extra bins!
    have h40 : ∀ n : Nat, n ≤ 40 →
        B_op ((epBandsNat.take n).flatMap (fun (af, bf, ag, bg) => [(af, bf), (ag, bg)]) |>.map natPairToBin) exc394 h ≤
        B_op (rangeBins (v86_EI_bin O ln2 lnF kf) 135 (5 * n)) exc394 h +
        B_op (rangeBins (v86_EI_bin O ln2 lnF kg) 135 (5 * n)) exc394 h := by
      intro n
      induction n with
      | zero => intro _; simp [B_op_nil, rangeBins, zero_add]; exact le_refl 0
      | succ n ih =>
        intro hn
        have hlen : n < epBandsNat.length := by show n < 40; omega
        have htake : epBandsNat.take (n + 1) = epBandsNat.take n ++ [epBandsNat.getD n (0, 0, 0, 0)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some]
          congr 2; simp [List.getD, hlen]
        rw [htake, List.flatMap_append, List.map_append, B_op_append]
        rw [show 5 * (n + 1) = 5 * n + 5 by omega, rangeBins_split, rangeBins_split, B_op_append, B_op_append]
        have hprev := ih (by omega)
        have hcur := hband_dom n (by omega)
        have hflat1 : ([epBandsNat.getD n (0, 0, 0, 0)].flatMap
            (fun (af, bf, ag, bg) => [(af, bf), (ag, bg)]) |>.map (natPairToBin (R := R))) =
            [natPairToBin ((epBandsNat.getD n (0, 0, 0, 0)).1, (epBandsNat.getD n (0, 0, 0, 0)).2.1),
             natPairToBin ((epBandsNat.getD n (0, 0, 0, 0)).2.2.1, (epBandsNat.getD n (0, 0, 0, 0)).2.2.2)] := rfl
        rw [hflat1, B_op_cons, B_op_cons, B_op_nil, add_zero]
        have hsum_step := add_le_add hprev (add_le_add hcur.1 hcur.2)
        have hre : B_op (rangeBins (v86_EI_bin O ln2 lnF kf) 135 (5 * n)) exc394 h +
            B_op (rangeBins (v86_EI_bin O ln2 lnF kg) 135 (5 * n)) exc394 h +
            (B_op (rangeBins (v86_EI_bin O ln2 lnF kf) (135 + 5 * n) 5) exc394 h +
             B_op (rangeBins (v86_EI_bin O ln2 lnF kg) (135 + 5 * n) 5) exc394 h) =
            (B_op (rangeBins (v86_EI_bin O ln2 lnF kf) 135 (5 * n)) exc394 h +
             B_op (rangeBins (v86_EI_bin O ln2 lnF kf) (135 + 5 * n) 5) exc394 h) +
            (B_op (rangeBins (v86_EI_bin O ln2 lnF kg) 135 (5 * n)) exc394 h +
             B_op (rangeBins (v86_EI_bin O ln2 lnF kg) (135 + 5 * n) 5) exc394 h) := by ac_rfl
        rwa [hre] at hsum_step
    have h40_full := h40 40 (Nat.le_refl 40)
    have htake40 : epBandsNat.take 40 = epBandsNat := List.take_of_length_le (by decide)
    rw [htake40] at h40_full
    have hE_split : B_op E_exact exc394 h =
        (B_op (rangeBins (v86_EI_bin O ln2 lnF kf) 0 135) exc394 h +
         B_op (rangeBins (v86_EI_bin O ln2 lnF kg) 0 135) exc394 h) +
        (B_op (rangeBins (v86_EI_bin O ln2 lnF kf) 135 200) exc394 h +
         B_op (rangeBins (v86_EI_bin O ln2 lnF kg) 135 200) exc394 h) := by
      dsimp only [E_exact, v86_EI_bins_exact]
      rw [show (335 : Nat) = 135 + 200 by decide, rangeBins_split, rangeBins_split]
      simp only [Nat.zero_add, B_op_append]; ac_rfl
    have hextra_nn : (0 : R) ≤
        B_op (rangeBins (v86_EI_bin O ln2 lnF kf) 0 135) exc394 h +
        B_op (rangeBins (v86_EI_bin O ln2 lnF kg) 0 135) exc394 h := by
      have hf_nn : BinsNonneg (rangeBins (v86_EI_bin O ln2 lnF kf) 0 135) := fun x hx =>
        hE_nn x (List.mem_append_left _ (by
          rcases (mem_rangeBins_iff _ 0 135 x).mp hx with ⟨i, hi, rfl⟩
          exact (mem_rangeBins_iff _ 0 335 _).mpr ⟨i, by omega, rfl⟩))
      have hg_nn : BinsNonneg (rangeBins (v86_EI_bin O ln2 lnF kg) 0 135) := fun x hx =>
        hE_nn x (List.mem_append_right _ (by
          rcases (mem_rangeBins_iff _ 0 135 x).mp hx with ⟨i, hi, rfl⟩
          exact (mem_rangeBins_iff _ 0 335 _).mpr ⟨i, by omega, rfl⟩))
      simpa [zero_add] using add_le_add (B_op_nonneg hf_nn exc394 h) (B_op_nonneg hg_nn exc394 h)
    show B_op ((epBandsNat.flatMap (fun (af, bf, ag, bg) => [(af, bf), (ag, bg)])).map natPairToBin) exc394 h ≤ _
    rw [hE_split]
    simpa [zero_add] using add_le_add hextra_nn h40_full
  have hdom_ep80 : ∀ h : R, h ≤ 1 →
      B_op (ep80BinsNat.map natPairToBin) exc394 h ≤ B_op E_exact exc h := fun h hh =>
    le_trans _ _ _ (hdom_ep80_exc h hh) (B_op_antitone_exc hE_nn hexc_hi hh)
  -- Part B: Certify the 10-step staircase on `ep80BinsNat` reaching `d = 2000` (`1999/2000`)!
  have hstep_ep80 : ∀ (d1 d2 B1000 : Nat), 0 < d1 → 0 < d2 →
      (d1, d2, B1000) ∈ ep80StaircaseNat →
      (1 : R) - 1 / ofNat d2 ≤ G_op E_exact exc (1 - 1 / ofNat d1) := by
    intro d1 d2 B1000 hd1 hd2 hm
    have hchk := List.all_eq_true.mp ep80_staircase_cert (d1, d2, B1000) hm
    unfold checkEp80StepNat at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hsum_nat, hexp_nat⟩
    let D : Nat := 80000 * d1
    have hD_pos : 0 < D := by dsimp only [D]; omega
    have h1e5_pos : (0 : R) < ofNat 100000 := ofNat_pos (by decide)
    have hD16_pos : (0 : R) < ofNat (pow16Nat D) := by
      rw [pow16Nat_eq, ofNat_pow]; exact powR_pos (ofNat_pos hD_pos) 16
    have hden_pos : (0 : R) < ofNat 100000 * ofNat (pow16Nat D) := mul_pos h1e5_pos hD16_pos
    have hB_lb : (ofNat B1000 : R) / ofNat 1000 ≤ B_op (ep80BinsNat.map natPairToBin) exc394 (1 - 1 / ofNat d1) := by
      have hnatR : (ofNat (B1000 * 100 * pow16Nat D) : R) ≤ ofNat (sumCertNum d1 ep80BinsNat) :=
        ofNat_le_ofNat hsum_nat
      have h1 : (ofNat B1000 : R) / ofNat 1000 ≤
          ofNat (sumCertNum d1 ep80BinsNat) / (ofNat 100000 * ofNat (pow16Nat D)) := by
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
      exact le_trans _ _ _ h1 (sumCertNum_sound d1 hd1 ep80BinsNat)
    have hB0_nn : (0 : R) ≤ ofNat B1000 / ofNat 1000 := by
      rw [div_eq_mul_inv]; exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos (ofNat_pos (by decide))))
    have hexp_ub : ExpField.exp (-(ofNat B1000 / ofNat 1000)) ≤ (1 : R) / ofNat d2 := by
      have hinv := ExpField.exp_neg_le_inv_pow (by decide : 0 < 128) hB0_nn
      have h1000_ne : (ofNat 1000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h128_ne : (ofNat 128 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h128k_ne : (ofNat 128000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have hbase : (1 : R) + (ofNat B1000 / ofNat 1000) / ofNat 128 = ofNat (128000 + B1000) / ofNat 128000 := by
        rw [ofNat_add, div_eq_mul_inv _ (ofNat 128000), right_distrib, mul_inv_cancel _ h128k_ne]
        congr 1
        rw [div_eq_mul_inv (ofNat B1000), div_eq_mul_inv _ (ofNat 128), mul_assoc,
            show (ofNat 128000 : R) = ofNat 1000 * ofNat 128 by rw [← ofNat_mul]]
        congr 1
        have := div_mul_div_eq (1 : R) 1 (ofNat 1000) (ofNat 128) h1000_ne h128_ne
        simpa [one_mul] using this
      have hpow_ge : (ofNat d2 : R) ≤ powR ((1 : R) + (ofNat B1000 / ofNat 1000) / ofNat 128) 128 := by
        rw [hbase, div_powR_eq _ _ h128k_ne 128, ← ofNat_pow, ← ofNat_pow, ← pow128Nat_eq, ← pow128Nat_eq]
        have hden128_pos : (0 : R) < ofNat (pow128Nat 128000) := by
          rw [pow128Nat_eq, ofNat_pow]; exact powR_pos (ofNat_pos (by decide)) 128
        have hm1 := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (R := R) hexp_nat) (le_of_lt (inv_pos hden128_pos))
        rw [ofNat_mul, mul_assoc, mul_inv_cancel _ (ne_of_lt hden128_pos).symm, mul_one, ← div_eq_mul_inv] at hm1
        exact hm1
      exact le_trans _ _ _ hinv (inv_le_inv (ofNat_pos hd2) hpow_ge)
    have hle1 : (1 : R) - 1 / ofNat d1 ≤ 1 := le_of_lt (sub_lt_self_of_pos (inv_pos (ofNat_pos hd1)))
    exact le_trans _ _ _ (sub_le_sub_left 1 hexp_ub) (one_sub_exp_neg_mono (le_trans _ _ _ hB_lb (hdom_ep80 _ hle1)))
  -- Deduce `h_true ≥ 1999/2000` and `surplus_u < 10 * texc_rel` for ALL iterates & ALL fixed points!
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
      have hs3_le : exc * (1 / ofNat 2000) ≤ exc394 * (1 / ofNat 2000) :=
        mul_le_mul_of_nonneg_right hexc_hi (le_of_lt (inv_pos (ofNat_pos (by decide : 0 < 2000))))
      have hs3_394 : exc394 * (1 / ofNat 2000) < ofNat 10 * texc_rel := by
        dsimp only [exc394, texc_rel]
        have h10k_ne : (ofNat 10000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
        have h2k_ne : (ofNat 2000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
        have h1e6_ne : (ofNat 1000000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
        have h20_ne : (ofNat 20 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
        have h20m_pos : (0 : R) < ofNat 20000000 := ofNat_pos (by decide)
        have hLHS : (ofNat 394 / ofNat 10000 : R) * (1 / ofNat 2000) = ofNat 394 / ofNat 20000000 := by
          rw [div_mul_div_eq _ _ _ _ h10k_ne h2k_ne, mul_one, ← ofNat_mul]
        have hRHS : (ofNat 10 : R) * (ofNat 2 / ofNat 1000000) = ofNat 400 / ofNat 20000000 := by
          rw [show (ofNat 400 : R) = (ofNat 10 * ofNat 2) * ofNat 20 by rw [← ofNat_mul, ← ofNat_mul],
              show (ofNat 20000000 : R) = ofNat 1000000 * ofNat 20 by rw [← ofNat_mul],
              ← div_mul_div_eq _ _ _ _ h1e6_ne h20_ne,
              div_eq_mul_inv (ofNat 20), mul_inv_cancel _ h20_ne, mul_one,
              div_eq_mul_inv (ofNat 10 * ofNat 2), div_eq_mul_inv (ofNat 2), mul_assoc]
        rw [hLHS, hRHS, div_eq_mul_inv (ofNat 394), div_eq_mul_inv (ofNat 400)]
        exact mul_lt_mul_of_pos_right (ofNat_lt_ofNat (by decide : 394 < 400)) (inv_pos h20m_pos)
      exact lt_of_le_of_lt hs3_le hs3_394
    exact lt_of_le_of_lt (le_trans _ _ _ hs1 hs2) hs3
  have hbar : ofNat 1999 / ofNat 2000 ≤ G_op E_exact exc (ofNat 1999 / ofNat 2000) := by
    rw [h1999_eq]
    have h1881 := hstep_ep80 1881 2000 7869 (by decide) (by decide) (by simp [ep80StaircaseNat])
    have hmono := sub_le_sub_left 1 (inv_le_inv (ofNat_pos (R := R) (by decide : 0 < 1881)) (ofNat_le_ofNat (by decide : 1881 ≤ 2000)))
    exact le_trans _ _ _ h1881 (G_op_mono hE_nn hexc_nn hmono)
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
    have hc : ∀ (d1 d2 B1000 : Nat), 0 < d1 → 0 < d2 → (d1, d2, B1000) ∈ ep80StaircaseNat →
        (1 : R) - 1 / ofNat d1 ≤ h_true → (1 : R) - 1 / ofNat d2 ≤ h_true := fun d1 d2 B1000 hd1 hd2 hm hcur =>
      le_trans _ _ _ (hstep_ep80 d1 d2 B1000 hd1 hd2 hm) (le_trans _ _ _ (G_op_mono hE_nn hexc_nn hcur) hfix_le)
    have hd1 : (1 : R) - 1 / ofNat 1 ≤ h_true := by
      have h1eq : (ofNat 1 : R) = 1 := by simp only [ofNat, zero_add]
      have hi1 : (1 : R) / 1 = 1 := by
        rw [div_eq_mul_inv, one_mul]; have := mul_inv_cancel (1 : R) (ne_of_lt zero_lt_one).symm; rwa [one_mul] at this
      rw [h1eq, hi1, sub_self]; exact h0
    have hd9 := hc 1 9 2290 (by decide) (by decide) (by simp [ep80StaircaseNat]) hd1
    have hd54 := hc 9 54 4110 (by decide) (by decide) (by simp [ep80StaircaseNat]) hd9
    have hd201 := hc 54 201 5469 (by decide) (by decide) (by simp [ep80StaircaseNat]) hd54
    have hd489 := hc 201 489 6400 (by decide) (by decide) (by simp [ep80StaircaseNat]) hd201
    have hd866 := hc 489 866 7000 (by decide) (by decide) (by simp [ep80StaircaseNat]) hd489
    have hd1235 := hc 866 1235 7375 (by decide) (by decide) (by simp [ep80StaircaseNat]) hd866
    have hd1532 := hc 1235 1532 7603 (by decide) (by decide) (by simp [ep80StaircaseNat]) hd1235
    have hd1743 := hc 1532 1743 7740 (by decide) (by decide) (by simp [ep80StaircaseNat]) hd1532
    have hd1881 := hc 1743 1881 7821 (by decide) (by decide) (by simp [ep80StaircaseNat]) hd1743
    have hd2000 := hc 1881 2000 7869 (by decide) (by decide) (by simp [ep80StaircaseNat]) hd1881
    rw [← h1999_eq] at hd2000
    exact ⟨hd2000, hsurp_of_ge h_true hd2000 hle1⟩
  -- Part C: Prove `keep bin = false` on ALL 424 dropped bins (`S < 210` on `f`, `S < 214` on `g`)
  --         and `sumB E_bug ≤ 670 / 100`, hence `h_bug < 999 / 1000`!
  have hdrop_of_ge100 : ∀ bin : Bin R, (0 : R) ≤ bin.a → ofNat 100 ≤ bin.a * exc387 → keep bin = false := by
    intro bin ha hge
    have hge_exc : ofNat 100 ≤ bin.a * exc :=
      le_trans _ _ _ hge (mul_le_mul_of_nonneg_left hexc_lo ha)
    cases hk : keep bin with
    | false => rfl
    | true =>
      have hlt := hkeep bin hk
      exact absurd hge_exc ((lt_iff_le_not_le _ _).mp hlt).2
  have hdrop_pow8 : ∀ (F10 k_lo_n : Nat) (J : Nat → R) (S : Nat),
      301 + S ≤ F10 → 1000 * F10 ≤ 564889 →
      ofNat k_lo_n / ofNat 1000 ≤ J S →
      let d10k := 564889 - 1000 * F10
      let q := d10k / 10000; let r := d10k % 10000
      1000000000 * pow8Nat 80000000 ≤ 2 ^ q * pow8Nat (80000000 + 691 * r) * 6 * k_lo_n * 387 →
      keep (v86_EI_bin O ln2 lnF J S) = false := by
    intro F10 k_lo_n J S hSF hF_ub hJ_lb d10k q r hnat_d
    have h10k_pos : (0 : R) < ofNat 10000 := ofNat_pos (by decide)
    have h1k_pos : (0 : R) < ofNat 1000 := ofNat_pos (by decide)
    have h10_pos : (0 : R) < ofNat 10 := ofNat_pos (by decide)
    have hkl_nn : (0 : R) ≤ ofNat k_lo_n / ofNat 1000 := by
      rw [div_eq_mul_inv]; exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos h1k_pos))
    have hJ_nn : (0 : R) ≤ J S := le_trans _ _ _ hkl_nn hJ_lb
    apply hdrop_of_ge100 _ (mul_nonneg _ _ (mul_nonneg _ _ (ExpField.exp_nonneg _) (ofNat_le_ofNat (Nat.zero_le 6))) hJ_nn)
    simp only [v86_EI_bin]
    have hD8_pos : (0 : R) < ofNat 80000000 := ofNat_pos (by decide)
    have hD8_8_pos : (0 : R) < ofNat (pow8Nat 80000000) := by
      rw [pow8Nat_eq, ofNat_pow]; exact powR_pos hD8_pos 8
    have hF_le : (ofNat (301 + S) : R) / ofNat 10 ≤ ofNat F10 / ofNat 10 := by
      rw [div_eq_mul_inv (ofNat (301 + S)), div_eq_mul_inv (ofNat F10)]
      exact mul_le_mul_of_nonneg_right (ofNat_le_ofNat hSF) (le_of_lt (inv_pos h10_pos))
    have hdiff_ge : ofNat 564889 / ofNat 10000 - ofNat F10 / ofNat 10 ≤ O - ofNat (301 + S) / ofNat 10 :=
      sub_le_sub hO_lo hF_le
    have hF10k : (ofNat F10 : R) / ofNat 10 = ofNat (1000 * F10) / ofNat 10000 := by
      rw [ofNat_mul, show (ofNat 10000 : R) = ofNat 1000 * ofNat 10 by rw [← ofNat_mul],
          ← div_mul_div_eq _ _ _ _ (ne_of_lt h1k_pos).symm (ne_of_lt h10_pos).symm,
          div_eq_mul_inv (ofNat 1000), mul_inv_cancel _ (ne_of_lt h1k_pos).symm, one_mul]
    have hd10k_eq : 1000 * F10 + d10k = 564889 := by dsimp only [d10k]; omega
    have hqr_eq : d10k = 10000 * q + r := (Nat.div_add_mod d10k 10000).symm
    have hdiff_split : (ofNat 564889 : R) / ofNat 10000 - ofNat F10 / ofNat 10 = ofNat q + ofNat r / ofNat 10000 := by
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
        ofNat 6 * (ofNat k_lo_n / ofNat 1000) * exc387 ≤
        ExpField.exp ((O - ofNat (301 + S) / ofNat 10) * ln2) * ofNat 6 * J S * exc387 := by
      have h1 := mul_le_mul_of_nonneg_right hexp_lb (ofNat_le_ofNat (Nat.zero_le 6))
      have h2 := mul_le_mul h1 hJ_lb hkl_nn (mul_nonneg _ _ (ExpField.exp_nonneg _) (ofNat_le_ofNat (Nat.zero_le 6)))
      exact mul_le_mul_of_nonneg_right h2 hexc387_nn
    have hden_pos : (0 : R) < ofNat 10000000 * ofNat (pow8Nat 80000000) :=
      mul_pos (ofNat_pos (by decide)) hD8_8_pos
    have hnatR := ofNat_le_ofNat (R := R) hnat_d
    have hm := mul_le_mul_of_nonneg_right hnatR (le_of_lt (inv_pos hden_pos))
    have hL : (ofNat (1000000000 * pow8Nat 80000000) : R) * (1 / (ofNat 10000000 * ofNat (pow8Nat 80000000))) =
        ofNat 100 := by
      rw [show (1000000000 : Nat) = 100 * 10000000 by decide, ofNat_mul, ofNat_mul,
          mul_assoc (ofNat 100), mul_assoc (ofNat 100), mul_inv_cancel _ (ne_of_lt hden_pos).symm, mul_one]
    have hR : (ofNat (2 ^ q * pow8Nat (80000000 + 691 * r) * 6 * k_lo_n * 387) : R) *
        (1 / (ofNat 10000000 * ofNat (pow8Nat 80000000))) =
        ofNat (2 ^ q) * (ofNat (pow8Nat (80000000 + 691 * r)) / ofNat (pow8Nat 80000000)) *
        ofNat 6 * (ofNat k_lo_n / ofNat 1000) * exc387 := by
      dsimp only [exc387]
      have hinv : (1 : R) / (ofNat 10000000 * ofNat (pow8Nat 80000000)) =
          (1 / ofNat 1000) * (1 / ofNat 10000) * (1 / ofNat (pow8Nat 80000000)) := by
        have h1 := div_mul_div_eq (1 : R) 1 (ofNat 1000) (ofNat 10000) (ne_of_lt h1k_pos).symm (ne_of_lt h10k_pos).symm
        have h2 := div_mul_div_eq (1 : R) 1 (ofNat 1000 * ofNat 10000) (ofNat (pow8Nat 80000000))
          (ne_of_lt (mul_pos h1k_pos h10k_pos)).symm (ne_of_lt hD8_8_pos).symm
        rw [one_mul] at h1 h2
        rw [show (ofNat 10000000 : R) = ofNat 1000 * ofNat 10000 by rw [← ofNat_mul], ← h2, ← h1]
      rw [ofNat_mul, ofNat_mul, ofNat_mul, ofNat_mul, hinv,
          div_eq_mul_inv (ofNat (pow8Nat (80000000 + 691 * r))),
          div_eq_mul_inv (ofNat k_lo_n), div_eq_mul_inv (ofNat 387)]
      have hre : ∀ a b c d e f g h : R,
          (a * b * c * d * e) * (f * g * h) = a * (b * h) * c * (d * f) * (e * g) :=
        fun a b c d e f g h => by ac_rfl
      exact hre _ _ _ _ _ _ _ _
    rw [hL, hR] at hm
    exact le_trans _ _ _ hm hprod_lb
  -- Drop `S < 135` on both sides (`F ≤ 43.5`, `2^(O-F) ≥ 2^12`, `J ≥ 1`)
  have hdrop_small : ∀ (J : Nat → R), (∀ S, (1 : R) ≤ J S) →
      ∀ S : Nat, S < 135 → keep (v86_EI_bin O ln2 lnF J S) = false := by
    intro J hJ S hS
    apply hdrop_of_ge100 _ (mul_nonneg _ _ (mul_nonneg _ _ (ExpField.exp_nonneg _) (ofNat_le_ofNat (Nat.zero_le 6)))
      (le_trans _ _ _ (le_of_lt zero_lt_one) (hJ S)))
    simp only [v86_EI_bin]
    have hdiff_ge12 : (ofNat 12 : R) ≤ O - ofNat (301 + S) / ofNat 10 := by
      have h10_pos : (0 : R) < ofNat 10 := ofNat_pos (by decide)
      have h10k_pos : (0 : R) < ofNat 10000 := ofNat_pos (by decide)
      have hF_le : (ofNat (301 + S) : R) / ofNat 10 ≤ ofNat 435 / ofNat 10 := by
        rw [div_eq_mul_inv (ofNat (301 + S)), div_eq_mul_inv (ofNat 435)]
        exact mul_le_mul_of_nonneg_right (ofNat_le_ofNat (by omega)) (le_of_lt (inv_pos h10_pos))
      have hsub := sub_le_sub hO_lo hF_le
      have h12 : (ofNat 12 : R) ≤ ofNat 564889 / ofNat 10000 - ofNat 435 / ofNat 10 := by
        have h435 : (ofNat 435 : R) / ofNat 10 = ofNat 435000 / ofNat 10000 := by
          rw [show (ofNat 435000 : R) = ofNat 1000 * ofNat 435 by rw [← ofNat_mul],
              show (ofNat 10000 : R) = ofNat 1000 * ofNat 10 by rw [← ofNat_mul],
              ← div_mul_div_eq _ _ _ _ (ne_of_lt (ofNat_pos (by decide))).symm (ne_of_lt h10_pos).symm,
              div_eq_mul_inv (ofNat 1000), mul_inv_cancel _ (ne_of_lt (ofNat_pos (by decide))).symm, one_mul]
        rw [h435, div_eq_mul_inv (ofNat 564889), div_eq_mul_inv (ofNat 435000), ← sub_mul,
            ← ofNat_sub_eq (by decide : 435000 ≤ 564889)]
        have hm := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (R := R) (show 12 * 10000 ≤ 564889 - 435000 by decide))
          (le_of_lt (inv_pos h10k_pos))
        rwa [ofNat_mul, mul_assoc, mul_inv_cancel _ (ne_of_lt h10k_pos).symm, mul_one] at hm
      exact le_trans _ _ _ h12 hsub
    have hexp_ge : (ofNat (2 ^ 12) : R) ≤ ExpField.exp ((O - ofNat (301 + S) / ofNat 10) * ln2) := by
      rw [← exp_nat_mul_ln2 hln2 12]
      exact ExpField.exp_mono (mul_le_mul_of_nonneg_right hdiff_ge12 (le_of_lt hln2_pos))
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hexp_ge (ofNat_le_ofNat (Nat.zero_le 6)))
      (hJ S) (le_of_lt zero_lt_one) (mul_nonneg _ _ (ExpField.exp_nonneg _) (ofNat_le_ofNat (Nat.zero_le 6)))) hexc387_nn
    rw [mul_one] at h1
    have h100_le : (ofNat 100 : R) ≤ ofNat (2 ^ 12) * ofNat 6 * exc387 := by
      dsimp only [exc387]
      have h10k_pos : (0 : R) < ofNat 10000 := ofNat_pos (by decide)
      have hm := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (R := R) dropped_bins_v109_cert.2.2) (le_of_lt (inv_pos h10k_pos))
      rw [ofNat_mul 100 10000, mul_assoc (ofNat 100), mul_inv_cancel _ (ne_of_lt h10k_pos).symm, mul_one,
          ofNat_mul, ofNat_mul] at hm
      rw [div_eq_mul_inv (ofNat 387)]
      have hre : ∀ a b c d : R, a * b * c * d = a * b * (c * d) := fun a b c d => by ac_rfl
      rwa [hre] at hm
    exact le_trans _ _ _ h100_le h1
  -- Drop `S ∈ [135, 210)` on `f` and `S ∈ [135, 214)` on `g`!
  have hdrop_f210 : (rangeBins (v86_EI_bin O ln2 lnF kf) 0 210).filter keep = [] := by
    apply filter_nil_of_all_false
    intro x hx
    rcases (mem_rangeBins_iff _ 0 210 x).mp hx with ⟨S, hS, rfl⟩
    simp only [Nat.zero_add]
    by_cases h135 : S < 135
    · exact hdrop_small kf hkf_ge1 S h135
    · let k := (S - 135) / 5
      have hk15 : k < 15 := by dsimp only [k]; omega
      have hchk := List.all_eq_true.mp dropped_bins_v109_cert.1 k (List.mem_range.mpr hk15)
      unfold checkDroppedBandNat_v109 at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hdk : 564889 - 1000 * (440 + 5 * k) = 124889 - 5000 * k := by omega
      apply hdrop_pow8 (440 + 5 * k) (kfLoTab.getD k 0) kf S (by dsimp only [k]; omega) (by omega)
        (le_trans _ _ _ (hkf_lo_grid k (by omega)) (hkf_mono _ _ (by dsimp only [k]; omega)))
      simpa only [hdk] using hchk.1
  have hdrop_g214 : (rangeBins (v86_EI_bin O ln2 lnF kg) 0 214).filter keep = [] := by
    apply filter_nil_of_all_false
    intro x hx
    rcases (mem_rangeBins_iff _ 0 214 x).mp hx with ⟨S, hS, rfl⟩
    simp only [Nat.zero_add]
    by_cases h135 : S < 135
    · exact hdrop_small kg hkg_ge1 S h135
    · by_cases h210 : S < 210
      · let k := (S - 135) / 5
        have hk15 : k < 15 := by dsimp only [k]; omega
        have hchk := List.all_eq_true.mp dropped_bins_v109_cert.1 k (List.mem_range.mpr hk15)
        unfold checkDroppedBandNat_v109 at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        have hdk : 564889 - 1000 * (440 + 5 * k) = 124889 - 5000 * k := by omega
        apply hdrop_pow8 (440 + 5 * k) (kgLoTab.getD k 0) kg S (by dsimp only [k]; omega) (by omega)
          (le_trans _ _ _ (hkg_lo_grid k (by omega)) (hkg_mono _ _ (by dsimp only [k]; omega)))
        simpa only [hdk] using hchk.2
      · -- `S ∈ {210, 211, 212, 213}` (`301 + S ≤ 514`)
        apply hdrop_pow8 514 (kgLoTab.getD 15 0) kg S (by omega) (by decide)
          (le_trans _ _ _ (hkg_lo_grid 15 (by decide)) (hkg_mono _ _ (by omega)))
        exact dropped_bins_v109_cert.2.1
  -- Bound `sumB E_bug ≤ 670 / 100`!
  have hsumB_bug : sumB E_bug ≤ ofNat 670 / ofNat 100 := by
    have hband_ub : ∀ (J : Nat → R) (tab : List Nat) (k : Nat), k < 40 →
        J (139 + 5 * k) ≤ ofNat (tab.getD (k + 1) 0 + 1) / ofNat 1000 →
        (∀ S1 S2, S1 ≤ S2 → J S1 ≤ J S2) →
        sumB (rangeBins (v86_EI_bin O ln2 lnF J) (135 + 5 * k) 5) ≤
          ofNat (((tab.getD (k + 1) 0 + 1) * 5000 + (435 + 5 * k) - 1) / (435 + 5 * k)) / ofNat 1000000 := by
      intro J tab k hk hJ_hi hJ_mono
      have hterm_le : ∀ s : Nat, s < 5 →
          (v86_EI_bin O ln2 lnF J (135 + 5 * k + s)).b ≤
            (ofNat (tab.getD (k + 1) 0 + 1) / ofNat 1000 : R) * ((1 : R) / ofNat (435 + 5 * k)) := by
        intro s hs
        simp only [v86_EI_bin]
        have hln_le : lnF (135 + 5 * k + s) ≤ (1 : R) / ofNat (435 + 5 * k) :=
          le_trans _ _ _ (hlnF_bounds (135 + 5 * k + s) (by omega)).2
            (inv_le_inv (ofNat_pos (by omega : 0 < 435 + 5 * k)) (ofNat_le_ofNat (by omega)))
        have hJ_le : J (135 + 5 * k + s) ≤ ofNat (tab.getD (k + 1) 0 + 1) / ofNat 1000 :=
          le_trans _ _ _ (hJ_mono _ _ (by omega)) hJ_hi
        have hln_nn : (0 : R) ≤ lnF (135 + 5 * k + s) :=
          le_trans _ _ _ (le_of_lt (inv_pos (ofNat_pos (by omega)))) (hlnF_bounds (135 + 5 * k + s) (by omega)).1
        have hkh_nn : (0 : R) ≤ ofNat (tab.getD (k + 1) 0 + 1) / ofNat 1000 := by
          rw [div_eq_mul_inv]; exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos (ofNat_pos (by decide))))
        exact mul_le_mul hJ_le hln_le hln_nn hkh_nn
      have hsum5 : sumB (rangeBins (v86_EI_bin O ln2 lnF J) (135 + 5 * k) 5) ≤
          ofNat 5 * ((ofNat (tab.getD (k + 1) 0 + 1) / ofNat 1000 : R) * ((1 : R) / ofNat (435 + 5 * k))) := by
        simp only [rangeBins, sumB, List.foldr_cons, List.foldr_nil]
        have h5eq : ∀ x : R, ofNat 5 * x = x + (x + (x + (x + (x + 0)))) := fun x => by
          simp only [ofNat, right_distrib, one_mul, zero_add, add_zero, add_assoc]
        rw [h5eq]
        have hadd := add_le_add (hterm_le 0 (by decide)) (add_le_add (hterm_le 1 (by decide))
          (add_le_add (hterm_le 2 (by decide)) (add_le_add (hterm_le 3 (by decide))
            (add_le_add (hterm_le 4 (by decide)) (le_refl 0)))))
        simpa [Nat.add_assoc] using hadd
      have hceil_nat : (tab.getD (k + 1) 0 + 1) * 5000 ≤
          (((tab.getD (k + 1) 0 + 1) * 5000 + (435 + 5 * k) - 1) / (435 + 5 * k)) * (435 + 5 * k) := by
        have hd_pos : 0 < 435 + 5 * k := by omega
        have hmod := Nat.div_add_mod ((tab.getD (k + 1) 0 + 1) * 5000 + (435 + 5 * k) - 1) (435 + 5 * k)
        have hlt := Nat.mod_lt ((tab.getD (k + 1) 0 + 1) * 5000 + (435 + 5 * k) - 1) hd_pos
        rw [Nat.mul_comm] at hmod; omega
      have hden_pos : (0 : R) < ofNat 1000000 * ofNat (435 + 5 * k) :=
        mul_pos (ofNat_pos (by decide)) (ofNat_pos (by omega))
      have hm := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (R := R) hceil_nat) (le_of_lt (inv_pos hden_pos))
      have h1e6_ne : (ofNat 1000000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h1k_ne : (ofNat 1000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have hLk_ne : (ofNat (435 + 5 * k) : R) ≠ 0 := (ne_of_lt (ofNat_pos (by omega))).symm
      have hinv : (1 : R) / (ofNat 1000000 * ofNat (435 + 5 * k)) =
          (1 / ofNat 1000000) * (1 / ofNat (435 + 5 * k)) := by
        have := div_mul_div_eq (1 : R) 1 (ofNat 1000000) (ofNat (435 + 5 * k)) h1e6_ne hLk_ne
        simpa [one_mul] using this.symm
      have hL : (ofNat ((tab.getD (k + 1) 0 + 1) * 5000) : R) * (1 / (ofNat 1000000 * ofNat (435 + 5 * k))) =
          ofNat 5 * ((ofNat (tab.getD (k + 1) 0 + 1) / ofNat 1000 : R) * ((1 : R) / ofNat (435 + 5 * k))) := by
        rw [ofNat_mul, hinv, show (ofNat 5000 : R) = ofNat 5 * ofNat 1000 by rw [← ofNat_mul],
            show (ofNat 1000000 : R) = ofNat 1000 * ofNat 1000 by rw [← ofNat_mul]]
        have hinv2 : (1 : R) / (ofNat 1000 * ofNat 1000) = (1 / ofNat 1000) * (1 / ofNat 1000) := by
          have := div_mul_div_eq (1 : R) 1 (ofNat 1000) (ofNat 1000) h1k_ne h1k_ne
          simpa [one_mul] using this.symm
        rw [hinv2, div_eq_mul_inv (ofNat (tab.getD (k + 1) 0 + 1))]
        have hre : (ofNat (tab.getD (k + 1) 0 + 1) : R) * (ofNat 5 * ofNat 1000) *
            ((1 / ofNat 1000 * (1 / ofNat 1000)) * (1 / ofNat (435 + 5 * k))) =
            (ofNat 1000 * (1 / ofNat 1000)) *
            (ofNat 5 * (ofNat (tab.getD (k + 1) 0 + 1) * (1 / ofNat 1000) * (1 / ofNat (435 + 5 * k)))) := by ac_rfl
        rw [hre, mul_inv_cancel _ h1k_ne, one_mul]
      have hR : (ofNat ((((tab.getD (k + 1) 0 + 1) * 5000 + (435 + 5 * k) - 1) / (435 + 5 * k)) * (435 + 5 * k)) : R) *
          (1 / (ofNat 1000000 * ofNat (435 + 5 * k))) =
          ofNat (((tab.getD (k + 1) 0 + 1) * 5000 + (435 + 5 * k) - 1) / (435 + 5 * k)) / ofNat 1000000 := by
        rw [ofNat_mul, hinv, div_eq_mul_inv (ofNat (((tab.getD (k + 1) 0 + 1) * 5000 + (435 + 5 * k) - 1) / (435 + 5 * k)))]
        have hre : (ofNat (((tab.getD (k + 1) 0 + 1) * 5000 + (435 + 5 * k) - 1) / (435 + 5 * k)) : R) *
            ofNat (435 + 5 * k) * ((1 / ofNat 1000000) * (1 / ofNat (435 + 5 * k))) =
            (ofNat (435 + 5 * k) * (1 / ofNat (435 + 5 * k))) *
            (ofNat (((tab.getD (k + 1) 0 + 1) * 5000 + (435 + 5 * k) - 1) / (435 + 5 * k)) * (1 / ofNat 1000000)) := by ac_rfl
        rw [hre, mul_inv_cancel _ hLk_ne, one_mul]
      rw [hL, hR] at hm
      exact le_trans _ _ _ hsum5 hm
    have hfold_ub : ∀ (J : Nat → R) (tab : List Nat) (k0 n : Nat), k0 + n ≤ 40 →
        (∀ k, k < 40 → J (139 + 5 * k) ≤ ofNat (tab.getD (k + 1) 0 + 1) / ofNat 1000) →
        (∀ S1 S2, S1 ≤ S2 → J S1 ≤ J S2) →
        sumB (rangeBins (v86_EI_bin O ln2 lnF J) (135 + 5 * k0) (5 * n)) ≤
          ofNat ((List.range n).foldl (fun acc j =>
            let k := k0 + j
            let num := (tab.getD (k + 1) 0 + 1) * 5000
            let den := 435 + 5 * k
            acc + (num + den - 1) / den) 0) / ofNat 1000000 := by
      intro J tab k0 n
      induction n with
      | zero =>
        intro _ _ _
        show (0 : R) ≤ ofNat 0 / ofNat 1000000
        rw [ofNat, div_eq_mul_inv, zero_mul]; exact le_refl 0
      | succ n ih =>
        intro hn hhi hmo
        rw [show 5 * (n + 1) = 5 * n + 5 by omega, rangeBins_split, sumB_append,
            List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            ofNat_add, div_eq_mul_inv _ (ofNat 1000000), right_distrib, ← div_eq_mul_inv, ← div_eq_mul_inv]
        have h1 := ih (by omega) hhi hmo
        have h2 := hband_ub J tab (k0 + n) (by omega) (hhi (k0 + n) (by omega)) hmo
        rw [show 135 + 5 * k0 + 5 * n = 135 + 5 * (k0 + n) by omega]
        exact add_le_add h1 h2
    -- Split `E_bug` into empty dropped prefixes + kept suffixes!
    have hbug_split : E_bug =
        (rangeBins (v86_EI_bin O ln2 lnF kf) 210 125).filter keep ++
        ((v86_EI_bin O ln2 lnF kg 214 :: rangeBins (v86_EI_bin O ln2 lnF kg) 215 120).filter keep) := by
      dsimp only [E_bug, E_exact, v86_EI_bins_exact]
      rw [List.filter_append]
      have hf_eq : (rangeBins (v86_EI_bin O ln2 lnF kf) 0 335).filter keep =
          (rangeBins (v86_EI_bin O ln2 lnF kf) 210 125).filter keep := by
        rw [show (335 : Nat) = 210 + 125 by decide, rangeBins_split, Nat.zero_add,
            List.filter_append, hdrop_f210, List.nil_append]
      have hg_eq : (rangeBins (v86_EI_bin O ln2 lnF kg) 0 335).filter keep =
          (v86_EI_bin O ln2 lnF kg 214 :: rangeBins (v86_EI_bin O ln2 lnF kg) 215 120).filter keep := by
        rw [show (335 : Nat) = 214 + 121 by decide, rangeBins_split, Nat.zero_add,
            List.filter_append, hdrop_g214, List.nil_append]
        rfl
      rw [hf_eq, hg_eq]
    have hkf_nn : BinsNonneg (rangeBins (v86_EI_bin O ln2 lnF kf) 210 125) := fun x hx =>
      hE_nn x (List.mem_append_left _ (by
        rcases (mem_rangeBins_iff _ 210 125 x).mp hx with ⟨i, hi, rfl⟩
        exact (mem_rangeBins_iff _ 0 335 _).mpr ⟨210 + i, by omega, by simp⟩))
    have hkg_nn : BinsNonneg (v86_EI_bin O ln2 lnF kg 214 :: rangeBins (v86_EI_bin O ln2 lnF kg) 215 120) := fun x hx =>
      hE_nn x (List.mem_append_right _ (by
        cases hx with
        | head => exact (mem_rangeBins_iff _ 0 335 _).mpr ⟨214, by decide, by simp⟩
        | tail _ hm =>
          rcases (mem_rangeBins_iff _ 215 120 x).mp hm with ⟨i, hi, rfl⟩
          exact (mem_rangeBins_iff _ 0 335 _).mpr ⟨215 + i, by omega, by simp⟩))
    have hg214_ub : (v86_EI_bin O ln2 lnF kg 214).b ≤
        ofNat (((kgLoTab.getD 16 0 + 1) * 1000 + 513) / 514) / ofNat 1000000 := by
      simp only [v86_EI_bin]
      have hJ : kg 214 ≤ ofNat (kgLoTab.getD 16 0 + 1) / ofNat 1000 := hkg_hi_grid 15 (by decide)
      have hln := (hlnF_bounds 214 (by decide)).2
      have hln_nn : (0 : R) ≤ lnF 214 := le_trans _ _ _ (le_of_lt (inv_pos (ofNat_pos (by decide)))) (hlnF_bounds 214 (by decide)).1
      have hkh_nn : (0 : R) ≤ ofNat (kgLoTab.getD 16 0 + 1) / ofNat 1000 := by
        rw [div_eq_mul_inv]; exact mul_nonneg _ _ (ofNat_le_ofNat (Nat.zero_le _)) (le_of_lt (inv_pos (ofNat_pos (by decide))))
      have h1 := mul_le_mul hJ hln hln_nn hkh_nn
      have hceil : (kgLoTab.getD 16 0 + 1) * 1000 ≤ (((kgLoTab.getD 16 0 + 1) * 1000 + 513) / 514) * 514 := by
        have hmod := Nat.div_add_mod ((kgLoTab.getD 16 0 + 1) * 1000 + 513) 514
        have hlt := Nat.mod_lt ((kgLoTab.getD 16 0 + 1) * 1000 + 513) (by decide : 0 < 514)
        rw [Nat.mul_comm] at hmod; omega
      have hden_pos : (0 : R) < ofNat 1000000 * ofNat 514 := mul_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))
      have hm := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (R := R) hceil) (le_of_lt (inv_pos hden_pos))
      have h1e6_ne : (ofNat 1000000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h1k_ne : (ofNat 1000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h514_ne : (ofNat 514 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have hinv : (1 : R) / (ofNat 1000000 * ofNat 514) = (1 / ofNat 1000000) * (1 / ofNat 514) := by
        have := div_mul_div_eq (1 : R) 1 (ofNat 1000000) (ofNat 514) h1e6_ne h514_ne
        simpa [one_mul] using this.symm
      have hL : (ofNat ((kgLoTab.getD 16 0 + 1) * 1000) : R) * (1 / (ofNat 1000000 * ofNat 514)) =
          (ofNat (kgLoTab.getD 16 0 + 1) / ofNat 1000) * ((1 : R) / ofNat 514) := by
        rw [ofNat_mul, hinv, show (ofNat 1000000 : R) = ofNat 1000 * ofNat 1000 by rw [← ofNat_mul]]
        have hinv2 : (1 : R) / (ofNat 1000 * ofNat 1000) = (1 / ofNat 1000) * (1 / ofNat 1000) := by
          have := div_mul_div_eq (1 : R) 1 (ofNat 1000) (ofNat 1000) h1k_ne h1k_ne
          simpa [one_mul] using this.symm
        rw [hinv2, div_eq_mul_inv (ofNat (kgLoTab.getD 16 0 + 1))]
        have hre : (ofNat (kgLoTab.getD 16 0 + 1) : R) * ofNat 1000 * ((1 / ofNat 1000 * (1 / ofNat 1000)) * (1 / ofNat 514)) =
            (ofNat 1000 * (1 / ofNat 1000)) * (ofNat (kgLoTab.getD 16 0 + 1) * (1 / ofNat 1000) * (1 / ofNat 514)) := by ac_rfl
        rw [hre, mul_inv_cancel _ h1k_ne, one_mul]
      have hR : (ofNat ((((kgLoTab.getD 16 0 + 1) * 1000 + 513) / 514) * 514) : R) *
          (1 / (ofNat 1000000 * ofNat 514)) = ofNat (((kgLoTab.getD 16 0 + 1) * 1000 + 513) / 514) / ofNat 1000000 := by
        rw [ofNat_mul, hinv, div_eq_mul_inv (ofNat (((kgLoTab.getD 16 0 + 1) * 1000 + 513) / 514))]
        have hre : (ofNat (((kgLoTab.getD 16 0 + 1) * 1000 + 513) / 514) : R) * ofNat 514 *
            ((1 / ofNat 1000000) * (1 / ofNat 514)) =
            (ofNat 514 * (1 / ofNat 514)) * (ofNat (((kgLoTab.getD 16 0 + 1) * 1000 + 513) / 514) * (1 / ofNat 1000000)) := by ac_rfl
        rw [hre, mul_inv_cancel _ h514_ne, one_mul]
      rw [hL, hR] at hm
      exact le_trans _ _ _ h1 hm
    rw [hbug_split, sumB_append]
    have hstep1 := add_le_add (sumB_filter_le _ keep hkf_nn) (sumB_filter_le _ keep hkg_nn)
    have hf_ub := hfold_ub kf kfLoTab 15 25 (by decide) hkf_hi_grid hkf_mono
    have hg_ub := hfold_ub kg kgLoTab 16 24 (by decide) hkg_hi_grid hkg_mono
    have hsum_all : sumB (rangeBins (v86_EI_bin O ln2 lnF kf) 210 125) +
        sumB (v86_EI_bin O ln2 lnF kg 214 :: rangeBins (v86_EI_bin O ln2 lnF kg) 215 120) ≤
        ofNat keptBugCeil1e6 / ofNat 1000000 := by
      show _ + ((v86_EI_bin O ln2 lnF kg 214).b + sumB (rangeBins (v86_EI_bin O ln2 lnF kg) 215 120)) ≤ _
      unfold keptBugCeil1e6
      dsimp only
      rw [ofNat_add, ofNat_add, div_eq_mul_inv (_ + _ + _), right_distrib, right_distrib,
          ← div_eq_mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv]
      have h2 := add_le_add hf_ub (add_le_add hg214_ub hg_ub)
      rw [← add_assoc (ofNat _ / ofNat 1000000)] at h2
      exact h2
    have h670 : (ofNat keptBugCeil1e6 : R) / ofNat 1000000 ≤ ofNat 670 / ofNat 100 := by
      have h10k_ne : (ofNat 10000 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h100_ne : (ofNat 100 : R) ≠ 0 := (ne_of_lt (ofNat_pos (by decide))).symm
      have h670_eq : (ofNat 670 : R) / ofNat 100 = ofNat 6700000 / ofNat 1000000 := by
        rw [show (ofNat 6700000 : R) = ofNat 670 * ofNat 10000 by rw [← ofNat_mul],
            show (ofNat 1000000 : R) = ofNat 100 * ofNat 10000 by rw [← ofNat_mul],
            ← div_mul_div_eq _ _ _ _ h100_ne h10k_ne,
            div_eq_mul_inv (ofNat 10000), mul_inv_cancel _ h10k_ne, mul_one]
      rw [h670_eq, div_eq_mul_inv (ofNat keptBugCeil1e6), div_eq_mul_inv (ofNat 6700000)]
      exact mul_le_mul_of_nonneg_right (ofNat_le_ofNat kept_bins_sumB_cert) (le_of_lt (inv_pos (ofNat_pos (by decide))))
    exact le_trans _ _ _ hstep1 (le_trans _ _ _ hsum_all h670)
  -- Deduce `h_bug < 999 / 1000` from `sumB E_bug ≤ 670 / 100` & `buggy_670_cert`!
  have hE_bug_nn : BinsNonneg E_bug := fun bin hm => hE_nn bin (List.mem_filter.mp hm).1
  have hG1_bug_lt : G_op E_bug exc 1 < ofNat 999 / ofNat 1000 := by
    have h100_pos : (0 : R) < ofNat 100 := ofNat_pos (by decide)
    have h128_pos : (0 : R) < ofNat 128 := ofNat_pos (by decide)
    have h12800_pos : (0 : R) < ofNat 12800 := ofNat_pos (by decide)
    have h670_le_128 : (ofNat 670 : R) / ofNat 100 ≤ ofNat 128 := by
      have hm := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (R := R) (show 670 ≤ 128 * 100 by decide)) (le_of_lt (inv_pos h100_pos))
      rwa [ofNat_mul, mul_assoc, mul_inv_cancel _ (ne_of_lt h100_pos).symm, mul_one, ← div_eq_mul_inv] at hm
    have hexp_ge := ExpField.exp_neg_ge_pow (by decide : 0 < 128) h670_le_128
    have hpow_gt : (1 : R) / ofNat 1000 < powR ((1 : R) - (ofNat 670 / ofNat 100) / ofNat 128) 128 := by
      have hbase : (1 : R) - (ofNat 670 / ofNat 100) / ofNat 128 = ofNat (12800 - 670) / ofNat 12800 := by
        rw [ofNat_sub_eq (by decide : 670 ≤ 12800), div_eq_mul_inv _ (ofNat 12800), sub_mul,
            mul_inv_cancel _ (ne_of_lt h12800_pos).symm]
        congr 1
        rw [div_eq_mul_inv (ofNat 670), div_eq_mul_inv _ (ofNat 128), mul_assoc,
            show (ofNat 12800 : R) = ofNat 100 * ofNat 128 by rw [← ofNat_mul]]
        congr 1
        have := div_mul_div_eq (1 : R) 1 (ofNat 100) (ofNat 128) (ne_of_lt h100_pos).symm (ne_of_lt h128_pos).symm
        simpa [one_mul] using this
      rw [hbase, div_powR_eq _ _ (ne_of_lt h12800_pos).symm 128,
          ← ofNat_pow, ← ofNat_pow, ← pow128Nat_eq, ← pow128Nat_eq]
      have h128p_pos : (0 : R) < ofNat (pow128Nat 12800) := by
        rw [pow128Nat_eq, ofNat_pow]; exact powR_pos h12800_pos 128
      have h1000_pos : (0 : R) < ofNat 1000 := ofNat_pos (by decide)
      have hm := mul_lt_mul_of_pos_right (ofNat_lt_ofNat (R := R) buggy_670_cert) (inv_pos (mul_pos h1000_pos h128p_pos))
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
      have hR : (ofNat 1000 * ofNat (pow128Nat (12800 - 670)) : R) *
          ((1 / ofNat 1000) * (1 / ofNat (pow128Nat 12800))) =
          ofNat (pow128Nat (12800 - 670)) / ofNat (pow128Nat 12800) := by
        have hre : (ofNat 1000 * ofNat (pow128Nat (12800 - 670)) : R) *
            ((1 / ofNat 1000) * (1 / ofNat (pow128Nat 12800))) =
            (ofNat 1000 * (1 / ofNat 1000)) *
            (ofNat (pow128Nat (12800 - 670)) * (1 / ofNat (pow128Nat 12800))) := by ac_rfl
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

/-- **EXACT 670-BIN `v86` `EI` AUDIT (`exc = 394 / 10000`):**
    Direct instantiation of `bn254_exact_670bin_EI_audit_band` at `v86`'s operating excess `0.0394`. -/
theorem bn254_v86_exact_670bin_EI_audit {R : Type} [ExpField R]
    (O ln2 : R) (lnF kf kg : Nat → R) (keep : Bin R → Bool)
    (hln2 : ExpField.exp ln2 = ofNat 2)
    (hO_lo : ofNat 564889 / ofNat 10000 ≤ O)
    (hO_hi : O ≤ ofNat 56489 / ofNat 1000)
    (hlnF : ∀ S : Nat, S < 335 → ExpField.exp (lnF S) = ofNat (301 + S) / ofNat (300 + S))
    (hkf_ge1 : ∀ S : Nat, (1 : R) ≤ kf S)
    (hkg_ge1 : ∀ S : Nat, (1 : R) ≤ kg S)
    (hkf_mono : ∀ S1 S2 : Nat, S1 ≤ S2 → kf S1 ≤ kf S2)
    (hkg_mono : ∀ S1 S2 : Nat, S1 ≤ S2 → kg S1 ≤ kg S2)
    (hkf_lo_grid : ∀ k : Nat, k < 40 → ofNat (kfLoTab.getD k 0) / ofNat 1000 ≤ kf (135 + 5 * k))
    (hkf_hi_grid : ∀ k : Nat, k < 40 → kf (139 + 5 * k) ≤ ofNat (kfLoTab.getD (k + 1) 0 + 1) / ofNat 1000)
    (hkg_lo_grid : ∀ k : Nat, k < 40 → ofNat (kgLoTab.getD k 0) / ofNat 1000 ≤ kg (135 + 5 * k))
    (hkg_hi_grid : ∀ k : Nat, k < 40 → kg (139 + 5 * k) ≤ ofNat (kgLoTab.getD (k + 1) 0 + 1) / ofNat 1000)
    (hkeep : ∀ bin : Bin R, keep bin = true → bin.a * (ofNat 394 / ofNat 10000) < ofNat 100) :
    let E_exact := v86_EI_bins_exact O ln2 lnF kf kg
    let E_bug := E_exact.filter keep
    let exc : R := ofNat 394 / ofNat 10000
    let texc_rel : R := ofNat 2 / ofNat 1000000
    (∀ n : Nat, ofNat 1999 / ofNat 2000 ≤ peelIter E_exact exc n ∧
      surplus_u E_exact exc (peelIter E_exact exc n) < ofNat 10 * texc_rel) ∧
    (∀ h_true : R, 0 ≤ h_true → h_true ≤ 1 → G_op E_exact exc h_true = h_true →
      ofNat 1999 / ofNat 2000 ≤ h_true ∧ surplus_u E_exact exc h_true < ofNat 10 * texc_rel) ∧
    (∀ n : Nat, 1 ≤ n → peelIter E_bug exc n < ofNat 999 / ofNat 1000 ∧
      ofNat 2 * (1 - peelIter E_exact exc n) < 1 - peelIter E_bug exc n) ∧
    (∀ h_true h_bug : R, 0 ≤ h_true → h_true ≤ 1 → G_op E_exact exc h_true = h_true →
      h_bug ≤ 1 → G_op E_bug exc h_bug = h_bug →
      h_bug < ofNat 999 / ofNat 1000 ∧ ofNat 2 * (1 - h_true) < 1 - h_bug) := by
  have hle : (ofNat 387 : R) / ofNat 10000 ≤ ofNat 394 / ofNat 10000 := by
    rw [div_eq_mul_inv (ofNat 387), div_eq_mul_inv (ofNat 394)]
    exact mul_le_mul_of_nonneg_right (ofNat_le_ofNat (by decide : 387 ≤ 394))
      (le_of_lt (inv_pos (ofNat_pos (by decide : 0 < 10000))))
  exact bn254_exact_670bin_EI_audit_band O ln2 (ofNat 394 / ofNat 10000) lnF kf kg keep
    hln2 hO_lo hO_hi hle (le_refl _) hlnF hkf_ge1 hkg_ge1 hkf_mono hkg_mono
    hkf_lo_grid hkf_hi_grid hkg_lo_grid hkg_hi_grid hkeep

/-- **EXACT 670-BIN `v109` `EI` AUDIT (`exc = 387 / 10000`):**
    Direct instantiation of `bn254_exact_670bin_EI_audit_band` at `v109`'s operating excess `0.0387`.
    Proves inside Lean (under the explicit `ExpField`, `O`, `lnF`, and 41-point Dickman `κ_ρ` grid
    hypotheses) that `v109`'s corrected 670-bin `EI` fails the `10 * TEXC_REL` non-stalling gate
    (`h_true ≥ 1999/2000`, `surplus_u < 2e-5`) while any `C < 100` filter yields `h_bug < 999/1000`
    and `2 * (1 - h_true) < 1 - h_bug`. -/
theorem bn254_v109_exact_670bin_EI_audit {R : Type} [ExpField R]
    (O ln2 : R) (lnF kf kg : Nat → R) (keep : Bin R → Bool)
    (hln2 : ExpField.exp ln2 = ofNat 2)
    (hO_lo : ofNat 564889 / ofNat 10000 ≤ O)
    (hO_hi : O ≤ ofNat 56489 / ofNat 1000)
    (hlnF : ∀ S : Nat, S < 335 → ExpField.exp (lnF S) = ofNat (301 + S) / ofNat (300 + S))
    (hkf_ge1 : ∀ S : Nat, (1 : R) ≤ kf S)
    (hkg_ge1 : ∀ S : Nat, (1 : R) ≤ kg S)
    (hkf_mono : ∀ S1 S2 : Nat, S1 ≤ S2 → kf S1 ≤ kf S2)
    (hkg_mono : ∀ S1 S2 : Nat, S1 ≤ S2 → kg S1 ≤ kg S2)
    (hkf_lo_grid : ∀ k : Nat, k < 40 → ofNat (kfLoTab.getD k 0) / ofNat 1000 ≤ kf (135 + 5 * k))
    (hkf_hi_grid : ∀ k : Nat, k < 40 → kf (139 + 5 * k) ≤ ofNat (kfLoTab.getD (k + 1) 0 + 1) / ofNat 1000)
    (hkg_lo_grid : ∀ k : Nat, k < 40 → ofNat (kgLoTab.getD k 0) / ofNat 1000 ≤ kg (135 + 5 * k))
    (hkg_hi_grid : ∀ k : Nat, k < 40 → kg (139 + 5 * k) ≤ ofNat (kgLoTab.getD (k + 1) 0 + 1) / ofNat 1000)
    (hkeep : ∀ bin : Bin R, keep bin = true → bin.a * (ofNat 387 / ofNat 10000) < ofNat 100) :
    let E_exact := v86_EI_bins_exact O ln2 lnF kf kg
    let E_bug := E_exact.filter keep
    let exc : R := ofNat 387 / ofNat 10000
    let texc_rel : R := ofNat 2 / ofNat 1000000
    (∀ n : Nat, ofNat 1999 / ofNat 2000 ≤ peelIter E_exact exc n ∧
      surplus_u E_exact exc (peelIter E_exact exc n) < ofNat 10 * texc_rel) ∧
    (∀ h_true : R, 0 ≤ h_true → h_true ≤ 1 → G_op E_exact exc h_true = h_true →
      ofNat 1999 / ofNat 2000 ≤ h_true ∧ surplus_u E_exact exc h_true < ofNat 10 * texc_rel) ∧
    (∀ n : Nat, 1 ≤ n → peelIter E_bug exc n < ofNat 999 / ofNat 1000 ∧
      ofNat 2 * (1 - peelIter E_exact exc n) < 1 - peelIter E_bug exc n) ∧
    (∀ h_true h_bug : R, 0 ≤ h_true → h_true ≤ 1 → G_op E_exact exc h_true = h_true →
      h_bug ≤ 1 → G_op E_bug exc h_bug = h_bug →
      h_bug < ofNat 999 / ofNat 1000 ∧ ofNat 2 * (1 - h_true) < 1 - h_bug) := by
  have hle : (ofNat 387 : R) / ofNat 10000 ≤ ofNat 394 / ofNat 10000 := by
    rw [div_eq_mul_inv (ofNat 387), div_eq_mul_inv (ofNat 394)]
    exact mul_le_mul_of_nonneg_right (ofNat_le_ofNat (by decide : 387 ≤ 394))
      (le_of_lt (inv_pos (ofNat_pos (by decide : 0 < 10000))))
  exact bn254_exact_670bin_EI_audit_band O ln2 (ofNat 387 / ofNat 10000) lnF kf kg keep
    hln2 hO_lo hO_hi (le_refl _) hle hlnF hkf_ge1 hkg_ge1 hkf_mono hkg_mono
    hkf_lo_grid hkf_hi_grid hkg_lo_grid hkg_hi_grid hkeep

/-! ## Section 4: Formal Finite-Scale Extrapolation Soundness-Gap Theorem (H3-a / H3-b) -/

/-- **General Non-Identifiability of Full-Scale H3 from a Finite Empirical Ladder:**
    For ANY empirical property `P : Nat → Prop` verified across all scales `k ≤ 28`
    (such as v86's 50-run ladder on `log₂ U' ∈ {20..28}` or Botrel's Table 6 on `{18..25}`),
    there exist two full-scale trajectories `P_pass, P_fail : Nat → Prop` agreeing identically
    on every scale `k ≤ 28` such that `P_pass 56` holds while `¬ P_fail 56` holds. -/
theorem finite_ladder_non_identifiable (P : Nat → Prop) :
    ∃ (P_pass P_fail : Nat → Prop),
      (∀ k, k ≤ 28 → (P_pass k ↔ P k) ∧ (P_fail k ↔ P k)) ∧
      P_pass 56 ∧ ¬ P_fail 56 := by
  refine ⟨fun k => if k ≤ 28 then P k else True,
          fun k => if k ≤ 28 then P k else False, ?_, ?_, ?_⟩
  · intro k hk; simp [hk]
  · simp
  · simp

/-- **Concrete Monotone-Ladder vs. Full-Scale Divergence Theorem:**
    Even restricting to explicit quantitative ratio sequences `r : Nat → Nat` (scaled integers,
    e.g., `N_sw / U'` in units of `10⁻⁷`) that satisfy ALL of v86's empirical ladder gates on
    `20..28`:
      - strictly decreasing across every step `20..28` (`ladder_all4_monotonic`), AND
      - strictly below a cap `C = 35` (`NU_SW_CAP = 3.5 × 10⁻⁶`) at `k = 28`,
    there exist TWO explicit sequences `r_safe` and `r_blowup` that are **IDENTICAL** on all
    `k ≤ 28`, both strictly decreasing on `20..28`, yet `r_safe 56 < 35` while `r_blowup 56 ≥ 35`!
    This formally captures the exact epistemic boundary of H3-a/b: finite-scale ladders
    (`2^20..2^28`) cannot logically discharge the full-scale (`2^56.49`) cap without an
    explicit distributional/asymptotic extrapolation theorem. -/
theorem monotone_ladder_extrapolation_gap :
    let cap : Nat := 35
    let r_safe : Nat → Nat := fun k => 60 - k
    let r_blowup : Nat → Nat := fun k => if k ≤ 28 then 60 - k else 60
    (∀ k, k ≤ 28 → r_safe k = r_blowup k) ∧
    (∀ k, 20 ≤ k → k < 28 → r_safe (k + 1) < r_safe k ∧ r_blowup (k + 1) < r_blowup k) ∧
    (r_safe 28 < cap ∧ r_blowup 28 < cap) ∧
    (r_safe 56 < cap ∧ cap ≤ r_blowup 56) := by
  refine ⟨fun k hk => by simp [hk], fun k hk1 hk2 => ?_, by decide, by decide⟩
  simp only [show k ≤ 28 by omega, show k + 1 ≤ 28 by omega, ↓reduceIte]
  omega

end H3Lean.PercolationAudit
