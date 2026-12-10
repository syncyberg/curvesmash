/-
  H3Lean/FilteringCore.lean

  Formal verification of the deterministic H3 filtering core (Botrel ePrint 2026/2831
  Algorithm 3 §6.2 & soispoke v86 `verify_live_filtsim_z6` / `RANK-BRIDGE.md` §1):

    1. Eisenstein integer ring Z[ω] (ω^2 - ω + 1 = 0), exact 6-unit group Z[ω]^×,
       and ring homomorphism φ_χ : Z[ω] → Z/rZ for BN254's χ = p^10 mod r.
    2. Dynamic H3 filtering state machine over Z[ω] with three guarded operations:
         - Safe-Peel (Algorithm 3 Step 4 / v86 `BE` with stack)
         - Degree-Preserving Excess Trim (Algorithm 3 Step 5 / v86 lines 576–601)
         - Guarded Markowitz Merge (Algorithm 3 Step 6 / v86 lines 631–672)
       Proving:
         - Well-founded termination (strict decrease in `rowAliveCount`, ≤ R steps)
         - Zero-column-loss conservation (`activeCols ∪ stackCols = observedCols`, deg ≥ 1)
         - Exact `h_omit` row-column surplus accounting
         - Exact LIFO back-substitution & kernel bijection for Safe-Peel and Guarded Merge
         - Kernel inclusion for Excess Trim + explicit formal counterexample proving
           zero-column-loss Excess Trim can strictly enlarge the kernel (separating H3 from H-R!)
         - Exact Safe-Peel stall characterization + explicit multi-singleton stall witness
    3. Topological Partial Triangulation (`L_rec`, `M_prod`) & Schur-Complement Bijection:
       Proving that v86's timestamp ordering (`Al[c] ∈ (Am, CO)`, lines 683–695) guarantees
       unique triangular solvability of `L_rec` mod r and an exact kernel bijection
       `ker([L_rec B_rec; E_live M_live]) ≅ ker(M_prod)`.

  Standalone, zero external dependencies (Lean 4.35.0 core only),
  zero `sorry`, zero `native_decide`, zero custom axioms.
-/

import H3Lean.ClassNumber

namespace H3Lean.FilteringCore

/-! ## Section 1: Eisenstein Ring `Z[ω]` (`ω^2 - ω + 1 = 0`) & Homomorphism `φ_χ : Z[ω] → Z/rZ` -/

/-- Eisenstein integer `a + b·ω` where `ω^2 = ω - 1` (`ω^2 - ω + 1 = 0`).
    Matches v86 `verify_live_filtsim_z6` (`An(x,y) = (x0*y0 - x1*y1, x0*y1 + x1*y0 + x1*y1)`). -/
structure ZOmega where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZOmega

def zero : ZOmega := ⟨0, 0⟩
def one : ZOmega := ⟨1, 0⟩
def omega : ZOmega := ⟨0, 1⟩

def add (x y : ZOmega) : ZOmega := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZOmega) : ZOmega := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : ZOmega) : ZOmega := ⟨-x.a, -x.b⟩
def mul (x y : ZOmega) : ZOmega := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

instance : Zero ZOmega := ⟨zero⟩
instance : One ZOmega := ⟨one⟩
instance : Add ZOmega := ⟨add⟩
instance : Sub ZOmega := ⟨sub⟩
instance : Neg ZOmega := ⟨neg⟩
instance : Mul ZOmega := ⟨mul⟩

theorem add_mk (a1 b1 a2 b2 : Int) : (⟨a1, b1⟩ : ZOmega) + ⟨a2, b2⟩ = ⟨a1 + a2, b1 + b2⟩ := rfl
theorem sub_mk (a1 b1 a2 b2 : Int) : (⟨a1, b1⟩ : ZOmega) - ⟨a2, b2⟩ = ⟨a1 - a2, b1 - b2⟩ := rfl
theorem mul_mk (a1 b1 a2 b2 : Int) :
    (⟨a1, b1⟩ : ZOmega) * ⟨a2, b2⟩ = ⟨a1 * a2 - b1 * b2, a1 * b2 + b1 * a2 + b1 * b2⟩ := rfl
theorem zero_eq : (0 : ZOmega) = ⟨0, 0⟩ := rfl
theorem one_eq : (1 : ZOmega) = ⟨1, 0⟩ := rfl

theorem add_assoc (x y z : ZOmega) : (x + y) + z = x + (y + z) := by
  rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩; rcases z with ⟨za, zb⟩
  simp only [add_mk]; congr 1 <;> omega

theorem add_comm (x y : ZOmega) : x + y = y + x := by
  rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩
  simp only [add_mk]; congr 1 <;> omega

theorem zero_add (x : ZOmega) : 0 + x = x := by
  rcases x with ⟨xa, xb⟩; simp only [zero_eq, add_mk]; congr 1 <;> omega

theorem add_zero (x : ZOmega) : x + 0 = x := by
  rcases x with ⟨xa, xb⟩; simp only [zero_eq, add_mk]; congr 1 <;> omega

theorem sub_self (x : ZOmega) : x - x = 0 := by
  rcases x with ⟨xa, xb⟩; simp only [zero_eq, sub_mk]; congr 1 <;> omega

theorem sub_zero (x : ZOmega) : x - 0 = x := by
  rcases x with ⟨xa, xb⟩; simp only [zero_eq, sub_mk]; congr 1 <;> omega

theorem mul_comm (x y : ZOmega) : x * y = y * x := by
  rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩
  simp only [mul_mk]; congr 1 <;> grind

theorem mul_assoc (x y z : ZOmega) : (x * y) * z = x * (y * z) := by
  rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩; rcases z with ⟨za, zb⟩
  simp only [mul_mk]; congr 1 <;> grind

theorem one_mul (x : ZOmega) : 1 * x = x := by
  rcases x with ⟨xa, xb⟩; simp only [one_eq, mul_mk]; congr 1 <;> grind

theorem mul_one (x : ZOmega) : x * 1 = x := by rw [mul_comm, one_mul]

theorem zero_mul (x : ZOmega) : 0 * x = 0 := by
  rcases x with ⟨xa, xb⟩; simp only [zero_eq, mul_mk]; congr 1 <;> grind

theorem mul_zero (x : ZOmega) : x * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (x y z : ZOmega) : x * (y + z) = x * y + x * z := by
  rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩; rcases z with ⟨za, zb⟩
  simp only [mul_mk, add_mk]; congr 1 <;> grind

theorem right_distrib (x y z : ZOmega) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem omega_rel : omega * omega - omega + 1 = 0 := by decide

/-- The 6 Eisenstein units `{±1, ±ω, ±(1 - ω)}` (exact match to v86 `B2` and `Be`). -/
def isUnit (u : ZOmega) : Bool :=
  u == ⟨1, 0⟩ || u == ⟨0, 1⟩ || u == ⟨-1, 1⟩ ||
  u == ⟨-1, 0⟩ || u == ⟨0, -1⟩ || u == ⟨1, -1⟩

/-- Inverse map on the 6 Eisenstein units (exact match to v86 `Be`). -/
def invUnit (u : ZOmega) : ZOmega :=
  if u == ⟨1, 0⟩ then ⟨1, 0⟩
  else if u == ⟨0, 1⟩ then ⟨1, -1⟩
  else if u == ⟨-1, 1⟩ then ⟨0, -1⟩
  else if u == ⟨-1, 0⟩ then ⟨-1, 0⟩
  else if u == ⟨0, -1⟩ then ⟨-1, 1⟩
  else if u == ⟨1, -1⟩ then ⟨0, 1⟩
  else 0

theorem mul_invUnit_of_isUnit {u : ZOmega} (hu : u.isUnit = true) : u * u.invUnit = 1 := by
  unfold isUnit at hu
  rcases u with ⟨a, b⟩
  simp only [Bool.or_eq_true, beq_iff_eq] at hu
  rcases hu with (((((h | h) | h) | h) | h) | h) <;>
    (injection h with ha hb; subst ha; subst hb; decide)

theorem invUnit_mul_of_isUnit {u : ZOmega} (hu : u.isUnit = true) : u.invUnit * u = 1 := by
  rw [mul_comm]; exact mul_invUnit_of_isUnit hu

theorem isUnit_ne_zero {u : ZOmega} (hu : u.isUnit = true) : u ≠ 0 := by
  intro hz; subst hz; rw [zero_eq] at hu; revert hu; decide

/-- Ring homomorphism `φ_χ : Z[ω] → Z/rZ`, `a + bω ↦ (a + bχ) mod r`. -/
def phiChi (r chi : Int) (z : ZOmega) : Int := (z.a + z.b * chi) % r

theorem phiChi_zero (r chi : Int) : phiChi r chi 0 = 0 := by
  show (0 + 0 * chi) % r = 0
  rw [Int.zero_mul, Int.add_zero, Int.zero_emod]

theorem phiChi_one (r chi : Int) : phiChi r chi 1 = 1 % r := by
  show (1 + 0 * chi) % r = 1 % r
  rw [Int.zero_mul, Int.add_zero]

theorem phiChi_add (r chi : Int) (x y : ZOmega) :
    phiChi r chi (x + y) = (phiChi r chi x + phiChi r chi y) % r := by
  rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩
  simp only [add_mk, phiChi]
  have hre : xa + ya + (xb + yb) * chi = (xa + xb * chi) + (ya + yb * chi) := by grind
  rw [hre, Int.add_emod]

theorem phiChi_sub (r chi : Int) (x y : ZOmega) :
    phiChi r chi (x - y) = (phiChi r chi x - phiChi r chi y) % r := by
  rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩
  simp only [sub_mk, phiChi]
  have hre : xa - ya + (xb - yb) * chi = (xa + xb * chi) - (ya + yb * chi) := by grind
  rw [hre, Int.sub_emod]

theorem phiChi_mul {r chi : Int} (hchi : (chi * chi - chi + 1) % r = 0) (x y : ZOmega) :
    phiChi r chi (x * y) = (phiChi r chi x * phiChi r chi y) % r := by
  rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩
  simp only [mul_mk, phiChi]
  rw [← Int.mul_emod]
  have hdvd : r ∣ (chi * chi - chi + 1) := Int.dvd_of_emod_eq_zero hchi
  rcases hdvd with ⟨q, hq⟩
  have hdiff : (xa + xb * chi) * (ya + yb * chi) =
      (xa * ya - xb * yb + (xa * yb + xb * ya + xb * yb) * chi) +
      (xb * yb) * (chi * chi - chi + 1) := by grind
  rw [hdiff, hq, ← Int.mul_assoc, Int.mul_comm (xb * yb) r, Int.mul_assoc, Int.add_mul_emod_self_left]

/-- Every Eisenstein unit maps to a unit modulo `r` under `φ_χ`. -/
theorem phiChi_unit_inv {r chi : Int} (hchi : (chi * chi - chi + 1) % r = 0)
    {u : ZOmega} (hu : u.isUnit = true) :
    (phiChi r chi u * phiChi r chi u.invUnit) % r = 1 % r := by
  rw [← phiChi_mul hchi, mul_invUnit_of_isUnit hu, phiChi_one]

/-- Instantiation for Ethereum BN254: `χ = p^10 mod r` satisfies `χ^2 - χ + 1 ≡ 0 (mod r)`. -/
theorem bn254_chi_eisenstein_hom :
    ((H3Lean.ClassNumber.CHI_BN254 : Int) * (H3Lean.ClassNumber.CHI_BN254 : Int) -
      (H3Lean.ClassNumber.CHI_BN254 : Int) + 1) % (H3Lean.ClassNumber.R_BN254 : Int) = 0 := by
  decide

end ZOmega

/-! ## Section 2: Finite Sums & Counts over `Fin n` -/

private theorem mul_emod_left (a b r : Int) : ((a % r) * b) % r = (a * b) % r := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem mul_emod_right (a b r : Int) : (a * (b % r)) % r = (a * b) % r := by
  rw [Int.mul_comm, mul_emod_left, Int.mul_comm]

private theorem neg_mul_emod_left (a b r : Int) : ((-(a % r)) * b) % r = ((-a) * b) % r := by
  have hd : r ∣ (a - a % r) := Int.dvd_of_emod_eq_zero (by
    rw [Int.sub_emod, Int.emod_emod, Int.sub_self, Int.zero_emod])
  rcases hd with ⟨q, hq⟩
  have h : (-a) * b = (-(a % r)) * b + r * ((-q) * b) := by grind
  rw [h, Int.add_mul_emod_self_left]

def finSumInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumInt (fun i : Fin n => f ⟨i.val, by omega⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSumInt_ext : ∀ {n : Nat} {f g : Fin n → Int}, (∀ i, f i = g i) → finSumInt f = finSumInt g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by simp only [finSumInt, h]

theorem finSumInt_zero : ∀ (n : Nat), finSumInt (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by simp [finSumInt, finSumInt_zero n]

theorem finSumInt_add : ∀ {n : Nat} (f g : Fin n → Int),
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by simp only [finSumInt, finSumInt_add]; omega

theorem finSumInt_sub : ∀ {n : Nat} (f g : Fin n → Int),
    finSumInt (fun i => f i - g i) = finSumInt f - finSumInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by simp only [finSumInt, finSumInt_sub]; omega

theorem finSumInt_mul_left : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    finSumInt (fun i => c * f i) = c * finSumInt f
  | 0, _, _ => by simp [finSumInt]
  | _ + 1, c, f => by simp only [finSumInt, finSumInt_mul_left, Int.mul_add]

theorem finSumInt_mod_congr : ∀ {n : Nat} {r : Int} {f g : Fin n → Int},
    (∀ i, f i % r = g i % r) → finSumInt f % r = finSumInt g % r
  | 0, _, _, _, _ => rfl
  | _ + 1, r, f, g, h => by
    simp only [finSumInt]
    rw [Int.add_emod, finSumInt_mod_congr (fun i => h ⟨i.val, by omega⟩), h, ← Int.add_emod]

theorem finSumInt_split : ∀ {n : Nat} (f : Fin n → Int) (c : Fin n),
    finSumInt f = f c + finSumInt (fun j : Fin n => if j = c then 0 else f j)
  | 0, _, c => Fin.elim0 c
  | n + 1, f, c => by
    simp only [finSumInt]
    by_cases hlast : c.val = n
    · have hceq : c = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      subst hceq
      have hif : ∀ i : Fin n,
          (if (⟨i.val, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ then (0 : Int) else f ⟨i.val, by omega⟩) =
          f ⟨i.val, by omega⟩ := fun i => by
        have hne : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      rw [finSumInt_ext hif]; simp; omega
    · let c' : Fin n := ⟨c.val, by omega⟩
      have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ c := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hih := finSumInt_split (fun i : Fin n => f ⟨i.val, by omega⟩) c'
      have hc' : (⟨c'.val, by omega⟩ : Fin (n + 1)) = c := Fin.ext rfl
      have hif : ∀ i : Fin n,
          (if i = c' then (0 : Int) else f ⟨i.val, by omega⟩) =
          (if (⟨i.val, by omega⟩ : Fin (n + 1)) = c then (0 : Int) else f ⟨i.val, by omega⟩) := fun i => by
        by_cases hi : i = c'
        · subst hi; simp [hc']
        · have hne : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ c := by
            intro h; apply hi; exact Fin.ext (by simpa [c'] using congrArg Fin.val h)
          simp [hi, hne]
      rw [hih, finSumInt_ext hif, hc']; simp only [hne_last, ↓reduceIte]; omega

def finCount : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => finCount (fun i : Fin n => p ⟨i.val, by omega⟩) + (if p ⟨n, Nat.lt_succ_self n⟩ then 1 else 0)

theorem finCount_ext : ∀ {n : Nat} {p q : Fin n → Bool}, (∀ i, p i = q i) → finCount p = finCount q
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by simp only [finCount, h]

theorem finCount_pos_iff : ∀ {n : Nat} {p : Fin n → Bool},
    0 < finCount p ↔ ∃ i : Fin n, p i = true
  | 0, _ => ⟨fun h => by simp [finCount] at h, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | n + 1, p => by
    simp only [finCount]
    constructor
    · intro h
      by_cases hlast : p ⟨n, Nat.lt_succ_self n⟩ = true
      · exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
      · simp [hlast] at h
        rcases (finCount_pos_iff (p := fun i : Fin n => p ⟨i.val, by omega⟩)).mp h with ⟨i, hi⟩
        exact ⟨⟨i.val, by omega⟩, hi⟩
    · rintro ⟨i, hi⟩
      by_cases hlast : i.val = n
      · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast; subst heq; simp [hi]
      · have hpos : 0 < finCount (fun k : Fin n => p ⟨k.val, by omega⟩) :=
          (finCount_pos_iff (p := fun k : Fin n => p ⟨k.val, by omega⟩)).mpr ⟨⟨i.val, by omega⟩, hi⟩
        omega

theorem finCount_set_false : ∀ {n : Nat} (p : Fin n → Bool) (k : Fin n),
    p k = true →
    finCount (fun i => if i = k then false else p i) + 1 = finCount p
  | 0, _, k, _ => Fin.elim0 k
  | n + 1, p, k, hk => by
    simp only [finCount]
    by_cases hlast : k.val = n
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      subst hkeq
      have hif : ∀ i : Fin n,
          (if (⟨i.val, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ then false else p ⟨i.val, by omega⟩) =
          p ⟨i.val, by omega⟩ := fun i => by
        have hne : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      rw [finCount_ext hif]; simp [hk]
    · let k' : Fin n := ⟨k.val, by omega⟩
      have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hih := finCount_set_false (fun i : Fin n => p ⟨i.val, by omega⟩) k' hk
      have hk' : (⟨k'.val, by omega⟩ : Fin (n + 1)) = k := Fin.ext rfl
      have hif : ∀ i : Fin n,
          (if i = k' then false else p ⟨i.val, by omega⟩) =
          (if (⟨i.val, by omega⟩ : Fin (n + 1)) = k then false else p ⟨i.val, by omega⟩) := fun i => by
        by_cases hi : i = k'
        · subst hi; simp [hk']
        · have hne : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ k := by
            intro h; apply hi; exact Fin.ext (by simpa [k'] using congrArg Fin.val h)
          simp [hi, hne]
      rw [← finCount_ext hif]; simp only [hne_last, ↓reduceIte]; omega

theorem finCount_eq_one_iff {n : Nat} {p : Fin n → Bool} {k : Fin n} (hk : p k = true) :
    finCount p = 1 ↔ ∀ i : Fin n, i ≠ k → p i = false := by
  have hdec := finCount_set_false p k hk
  constructor
  · intro h1 i hi
    have h0 : finCount (fun j => if j = k then false else p j) = 0 := by omega
    by_cases hpi : p i = true
    · exfalso
      have hpos : 0 < finCount (fun j => if j = k then false else p j) :=
        finCount_pos_iff.mpr ⟨i, by simp [hi, hpi]⟩
      omega
    · cases h : p i <;> simp_all
  · intro hall
    have hz : finCount (fun j => if j = k then false else p j) = 0 := by
      apply Classical.byContradiction
      intro hne
      rcases finCount_pos_iff.mp (Nat.pos_of_ne_zero hne) with ⟨i, hi⟩
      by_cases hik : i = k
      · simp [hik] at hi
      · simp [hik, hall i hik] at hi
    omega

theorem finCount_ge_two_iff {n : Nat} {p : Fin n → Bool} {k : Fin n} (hk : p k = true) :
    2 ≤ finCount p ↔ ∃ i : Fin n, i ≠ k ∧ p i = true := by
  have hdec := finCount_set_false p k hk
  constructor
  · intro h2
    have hpos : 0 < finCount (fun j => if j = k then false else p j) := by omega
    rcases finCount_pos_iff.mp hpos with ⟨i, hi⟩
    by_cases hik : i = k
    · simp [hik] at hi
    · exact ⟨i, hik, by simpa [hik] using hi⟩
  · rintro ⟨i, hik, hpi⟩
    have hpos : 0 < finCount (fun j => if j = k then false else p j) :=
      finCount_pos_iff.mpr ⟨i, by simp [hik, hpi]⟩
    omega

/-! ## Section 3: Dynamic H3 Filtering State Machine over `Z[ω]` (Algorithm 3 & v86) -/

/-- A LIFO back-substitution record pushed by Safe-Peel or Guarded Markowitz Merge. -/
structure PivotRec (C : Nat) where
  col : Fin C
  row : Fin C → ZOmega
  unitPivot : (row col).isUnit = true

/-- State of the H3 zero-column-loss filtering machine on an `R × C` matrix over `Z[ω]`. -/
structure FiltState (R C : Nat) where
  mat : Fin R → Fin C → ZOmega
  aliveRow : Fin R → Bool
  activeCol : Fin C → Bool
  stack : List (PivotRec C)

namespace FiltState

def rowAliveCount {R C : Nat} (s : FiltState R C) : Nat := finCount s.aliveRow
def colActiveCount {R C : Nat} (s : FiltState R C) : Nat := finCount s.activeCol

def colDeg {R C : Nat} (s : FiltState R C) (j : Fin C) : Nat :=
  finCount (fun i => s.aliveRow i && decide (s.mat i j ≠ 0))

def inStack {R C : Nat} (s : FiltState R C) (j : Fin C) : Prop :=
  ∃ rec ∈ s.stack, rec.col = j

/-- LIFO chronological stack well-orderedness: the head (most recently eliminated pivot)
    only references columns currently in `active`, and removing it restores the active set
    for the tail. -/
def stackWellOrdered {C : Nat} : (Fin C → Bool) → List (PivotRec C) → Prop
  | _, [] => True
  | active, rec :: rest =>
    active rec.col = false ∧
    (∀ j, j ≠ rec.col → rec.row j ≠ 0 → active j = true) ∧
    stackWellOrdered (fun j => if j = rec.col then true else active j) rest

/-- **Zero-Column-Loss Invariant (`n_lost_cols = 0`)** relative to observed columns `obs`:
    1. Every observed column is either active or on the LIFO reconstruction stack.
    2. Active and stacked columns are disjoint.
    3. Every active column has degree ≥ 1 in the alive rows.
    4. Every nonzero entry in an alive row lies in an active column.
    5. The LIFO stack is chronologically well-ordered for exact back-substitution. -/
def ZeroLossInv {R C : Nat} (s : FiltState R C) (obs : Fin C → Prop) : Prop :=
  (∀ j, (s.activeCol j = true ∨ s.inStack j) ↔ obs j) ∧
  (∀ j, s.activeCol j = true → ¬ s.inStack j) ∧
  (∀ j, s.activeCol j = true → 1 ≤ s.colDeg j) ∧
  (∀ i j, s.aliveRow i = true → s.mat i j ≠ 0 → s.activeCol j = true) ∧
  stackWellOrdered s.activeCol s.stack

/-- Row inner product modulo `r` via `φ_χ : Z[ω] → Z/rZ`. -/
def rowDot {C : Nat} (r chi : Int) (row : Fin C → ZOmega) (w : Fin C → Int) : Int :=
  finSumInt (fun j => ZOmega.phiChi r chi (row j) * w j)

/-- Kernel predicate on the alive rows of `s` modulo `r`. -/
def InKernel {R C : Nat} (r chi : Int) (s : FiltState R C) (w : Fin C → Int) : Prop :=
  ∀ i : Fin R, s.aliveRow i = true → rowDot r chi (s.mat i) w % r = 0

/-- Single-record back-substitution step. -/
def solveRec {C : Nat} (r chi : Int) (rec : PivotRec C) (w : Fin C → Int) : Fin C → Int :=
  let uInv := ZOmega.phiChi r chi (rec.row rec.col).invUnit
  let offSum := finSumInt (fun j => if j = rec.col then 0 else ZOmega.phiChi r chi (rec.row j) * w j)
  fun j => if j = rec.col then ((-uInv) * offSum) % r else w j

/-- Exact LIFO back-substitution: pops the head (last-eliminated column) first, then tail! -/
def backSub {C : Nat} (r chi : Int) : List (PivotRec C) → (Fin C → Int) → (Fin C → Int)
  | [], w => w
  | rec :: rest, w => backSub r chi rest (solveRec r chi rec w)

theorem rowDot_mod_congr {C : Nat} {r chi : Int} {row : Fin C → ZOmega} {w1 w2 : Fin C → Int}
    (h : ∀ j, row j ≠ 0 → w1 j % r = w2 j % r) :
    rowDot r chi row w1 % r = rowDot r chi row w2 % r := by
  apply finSumInt_mod_congr
  intro j
  by_cases hj : row j = 0
  · simp [hj, ZOmega.phiChi_zero]
  · rw [Int.mul_emod, h j hj, ← Int.mul_emod]

/-- Single back-substitution step satisfies `rec.row · (solveRec rec w) ≡ 0 (mod r)`! -/
theorem solveRec_satisfies {C : Nat} {r chi : Int} (hchi : (chi * chi - chi + 1) % r = 0)
    (rec : PivotRec C) (w : Fin C → Int) :
    rowDot r chi rec.row (solveRec r chi rec w) % r = 0 := by
  unfold rowDot solveRec
  let uInv := ZOmega.phiChi r chi (rec.row rec.col).invUnit
  let offSum := finSumInt (fun j => if j = rec.col then 0 else ZOmega.phiChi r chi (rec.row j) * w j)
  rw [finSumInt_split _ rec.col]
  have hoff : finSumInt (fun j =>
      if j = rec.col then 0
      else ZOmega.phiChi r chi (rec.row j) * (if j = rec.col then (-uInv * offSum) % r else w j)) = offSum := by
    apply finSumInt_ext; intro j
    by_cases hj : j = rec.col <;> simp [hj]
  rw [hoff]
  simp only [↓reduceIte]
  have hunit : (ZOmega.phiChi r chi (rec.row rec.col) * uInv) % r = 1 % r :=
    ZOmega.phiChi_unit_inv hchi rec.unitPivot
  calc
    (ZOmega.phiChi r chi (rec.row rec.col) * ((-uInv * offSum) % r) + offSum) % r
        = ((ZOmega.phiChi r chi (rec.row rec.col) * ((-uInv * offSum) % r)) % r + offSum % r) % r :=
          Int.add_emod ..
    _ = ((ZOmega.phiChi r chi (rec.row rec.col) * (-uInv * offSum)) % r + offSum % r) % r := by
          rw [mul_emod_right]
    _ = ((-(ZOmega.phiChi r chi (rec.row rec.col) * uInv) * offSum) % r + offSum % r) % r := by
          have hre : ZOmega.phiChi r chi (rec.row rec.col) * (-uInv * offSum) =
              -(ZOmega.phiChi r chi (rec.row rec.col) * uInv) * offSum := by grind
          rw [hre]
    _ = (((-((ZOmega.phiChi r chi (rec.row rec.col) * uInv) % r)) * offSum) % r + offSum % r) % r := by
          rw [neg_mul_emod_left]
    _ = (((-(1 % r)) * offSum) % r + offSum % r) % r := by rw [hunit]
    _ = (((-1) * offSum) % r + offSum % r) % r := by
          rw [neg_mul_emod_left]
    _ = ((-offSum) + offSum) % r := by
          rw [← Int.add_emod]; have h1 : (-1 : Int) * offSum = -offSum := by omega
          rw [h1]
    _ = 0 := by
          have h0 : -offSum + offSum = 0 := by omega
          rw [h0, Int.zero_emod]

/-- Uniqueness of the eliminated coordinate modulo `r`: any `w` satisfying `rec.row · w ≡ 0 (mod r)`
    must agree with `solveRec r chi rec w` modulo `r` on every coordinate! -/
theorem solveRec_unique {C : Nat} {r chi : Int} (hchi : (chi * chi - chi + 1) % r = 0)
    (rec : PivotRec C) (w : Fin C → Int) (heq : rowDot r chi rec.row w % r = 0) :
    ∀ j : Fin C, w j % r = solveRec r chi rec w j % r := by
  intro j
  by_cases hj : j = rec.col
  · subst hj
    unfold solveRec
    simp only [↓reduceIte, Int.emod_emod]
    unfold rowDot at heq
    rw [finSumInt_split _ rec.col] at heq
    let uInv := ZOmega.phiChi r chi (rec.row rec.col).invUnit
    let offSum := finSumInt (fun k => if k = rec.col then 0 else ZOmega.phiChi r chi (rec.row k) * w k)
    have hunit : (ZOmega.phiChi r chi (rec.row rec.col) * uInv) % r = 1 % r :=
      ZOmega.phiChi_unit_inv hchi rec.unitPivot
    have hmul0 : (uInv * (ZOmega.phiChi r chi (rec.row rec.col) * w rec.col + offSum)) % r = 0 := by
      rw [Int.mul_emod, heq, Int.mul_zero, Int.zero_emod]
    have hstep : (w rec.col + uInv * offSum) % r = 0 := by
      calc
        (w rec.col + uInv * offSum) % r
            = ((1 * w rec.col) % r + (uInv * offSum) % r) % r := by rw [Int.one_mul, ← Int.add_emod]
        _ = (((1 % r) * w rec.col) % r + (uInv * offSum) % r) % r := by
              rw [Int.mul_emod (1 % r), Int.emod_emod, ← Int.mul_emod]
        _ = (((ZOmega.phiChi r chi (rec.row rec.col) * uInv % r) * w rec.col) % r + (uInv * offSum) % r) % r := by
              rw [hunit]
        _ = ((uInv * (ZOmega.phiChi r chi (rec.row rec.col) * w rec.col)) % r + (uInv * offSum) % r) % r := by
              rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
              have hre : ZOmega.phiChi r chi (rec.row rec.col) * uInv * w rec.col =
                  uInv * (ZOmega.phiChi r chi (rec.row rec.col) * w rec.col) := by grind
              rw [hre]
        _ = (uInv * (ZOmega.phiChi r chi (rec.row rec.col) * w rec.col + offSum)) % r := by
              rw [← Int.add_emod, ← Int.mul_add]
        _ = 0 := hmul0
    rcases Int.dvd_of_emod_eq_zero hstep with ⟨q, hq⟩
    have hre : w rec.col = (-uInv) * offSum + r * q := by grind
    rw [hre, Int.add_mul_emod_self_left]
  · simp [solveRec, hj]

/-- LIFO back-substitution preserves all active coordinates and satisfies every popped equation! -/
theorem backSub_sound {C : Nat} {r chi : Int} (hchi : (chi * chi - chi + 1) % r = 0) :
    ∀ (st : List (PivotRec C)) (active : Fin C → Bool) (w : Fin C → Int),
      stackWellOrdered active st →
      (∀ j, active j = true → backSub r chi st w j = w j) ∧
      (∀ rec ∈ st, rowDot r chi rec.row (backSub r chi st w) % r = 0)
  | [], _, _, _ => ⟨fun _ _ => rfl, fun _ h => by cases h⟩
  | rec :: rest, active, w, ⟨hact_false, hrow_act, hwo_rest⟩ => by
    let active' : Fin C → Bool := fun j => if j = rec.col then true else active j
    let w1 := solveRec r chi rec w
    have ⟨hpres_rest, hsat_rest⟩ := backSub_sound hchi rest active' w1 hwo_rest
    constructor
    · intro j hj
      have hjne : j ≠ rec.col := by intro heq; subst heq; rw [hact_false] at hj; cases hj
      have hact' : active' j = true := by simp [active', hjne, hj]
      change backSub r chi rest w1 j = w j
      rw [hpres_rest j hact']
      simp [w1, solveRec, hjne]
    · intro r' hr'
      cases hr' with
      | head =>
        change rowDot r chi rec.row (backSub r chi rest w1) % r = 0
        have hcongr : rowDot r chi rec.row (backSub r chi rest w1) % r = rowDot r chi rec.row w1 % r := by
          apply rowDot_mod_congr
          intro j hnz
          by_cases hj : j = rec.col
          · subst hj
            have hact' : active' rec.col = true := by simp [active']
            rw [hpres_rest rec.col hact']
          · have hact' : active' j = true := by simp [active', hj, hrow_act j hj hnz]
            rw [hpres_rest j hact']
        rw [hcongr]
        exact solveRec_satisfies hchi rec w
      | tail _ hmem => exact hsat_rest r' hmem

/-! ### 3.1 Transition 1: Guarded Safe-Peel (Algorithm 3 Step 4) -/

structure SafePeelGuard {R C : Nat} (s : FiltState R C) (i : Fin R) (c : Fin C) : Prop where
  row_alive : s.aliveRow i = true
  col_active : s.activeCol c = true
  pivot_unit : (s.mat i c).isUnit = true
  deg_one : ∀ i' : Fin R, i' ≠ i → s.aliveRow i' = true → s.mat i' c = 0
  co_cols_deg_ge2 : ∀ j : Fin C, j ≠ c → s.mat i j ≠ 0 → 2 ≤ s.colDeg j

def safePeelStep {R C : Nat} (s : FiltState R C) (i : Fin R) (c : Fin C)
    (g : SafePeelGuard s i c) : FiltState R C where
  mat := s.mat
  aliveRow := fun k => if k = i then false else s.aliveRow k
  activeCol := fun j => if j = c then false else s.activeCol j
  stack := ⟨c, s.mat i, g.pivot_unit⟩ :: s.stack

theorem safePeel_decreases_rows {R C : Nat} (s : FiltState R C) (i : Fin R) (c : Fin C)
    (g : SafePeelGuard s i c) :
    (s.safePeelStep i c g).rowAliveCount + 1 = s.rowAliveCount :=
  finCount_set_false s.aliveRow i g.row_alive

theorem safePeel_decreases_cols {R C : Nat} (s : FiltState R C) (i : Fin R) (c : Fin C)
    (g : SafePeelGuard s i c) :
    (s.safePeelStep i c g).colActiveCount + 1 = s.colActiveCount :=
  finCount_set_false s.activeCol c g.col_active

theorem safePeel_preserves_surplus {R C : Nat} (s : FiltState R C) (i : Fin R) (c : Fin C)
    (g : SafePeelGuard s i c) (h_omit : Nat) :
    (s.safePeelStep i c g).rowAliveCount - ((s.safePeelStep i c g).colActiveCount + h_omit) =
      s.rowAliveCount - (s.colActiveCount + h_omit) := by
  have hr := safePeel_decreases_rows s i c g
  have hc := safePeel_decreases_cols s i c g
  omega

theorem safePeel_preserves_zeroLoss {R C : Nat} {obs : Fin C → Prop}
    (s : FiltState R C) (i : Fin R) (c : Fin C) (g : SafePeelGuard s i c)
    (hinv : s.ZeroLossInv obs) :
    (s.safePeelStep i c g).ZeroLossInv obs := by
  rcases hinv with ⟨hcov, hdisj, hdeg, hsupp, hwo⟩
  let s' := s.safePeelStep i c g
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j; rw [← hcov j]
    constructor
    · rintro (ha | ⟨rec, hmem, hcol⟩)
      · by_cases hjc : j = c
        · subst hjc; simp [safePeelStep] at ha
        · exact Or.inl (by simpa [safePeelStep, hjc] using ha)
      · cases hmem with
        | head => subst hcol; exact Or.inl g.col_active
        | tail _ hm => exact Or.inr ⟨rec, hm, hcol⟩
    · rintro (ha | ⟨rec, hmem, hcol⟩)
      · by_cases hjc : j = c
        · subst hjc; exact Or.inr ⟨⟨j, s.mat i, g.pivot_unit⟩, List.Mem.head _, rfl⟩
        · exact Or.inl (by simp [safePeelStep, hjc, ha])
      · exact Or.inr ⟨rec, List.Mem.tail _ hmem, hcol⟩
  · intro j ha ⟨rec, hmem, hcol⟩
    by_cases hjc : j = c
    · subst hjc; simp [safePeelStep] at ha
    · have ha0 : s.activeCol j = true := by simpa [safePeelStep, hjc] using ha
      cases hmem with
      | head => exact hjc hcol.symm
      | tail _ hm => exact hdisj j ha0 ⟨rec, hm, hcol⟩
  · intro j ha
    by_cases hjc : j = c
    · subst hjc; simp [safePeelStep] at ha
    · have ha0 : s.activeCol j = true := by simpa [safePeelStep, hjc] using ha
      by_cases hnz : s.mat i j ≠ 0
      · have h2 : 2 ≤ s.colDeg j := g.co_cols_deg_ge2 j hjc hnz
        have htrue : (s.aliveRow i && decide (s.mat i j ≠ 0)) = true := by simp [g.row_alive, hnz]
        rcases (finCount_ge_two_iff htrue).mp h2 with ⟨i', hi'ne, hi't⟩
        exact finCount_pos_iff.mpr ⟨i', by
          simp only [safePeelStep, hi'ne, ↓reduceIte]; exact hi't⟩
      · have hz : s.mat i j = 0 := Classical.byContradiction hnz
        have h1 : 1 ≤ s.colDeg j := hdeg j ha0
        rcases finCount_pos_iff.mp (by omega : 0 < s.colDeg j) with ⟨i', hi't⟩
        have hi'ne : i' ≠ i := by intro heq; subst heq; simp [hz] at hi't
        exact finCount_pos_iff.mpr ⟨i', by
          simp only [safePeelStep, hi'ne, ↓reduceIte]; exact hi't⟩
  · intro i' j ha' hnz
    by_cases hi'i : i' = i
    · subst hi'i; simp [safePeelStep] at ha'
    · have ha0 : s.aliveRow i' = true := by simpa [safePeelStep, hi'i] using ha'
      have hjc : j ≠ c := by intro heq; subst heq; exact hnz (g.deg_one i' hi'i ha0)
      simp [safePeelStep, hjc, hsupp i' j ha0 hnz]
  · refine ⟨by simp [safePeelStep], ?_, ?_⟩
    · intro j hjc hnz
      simp [safePeelStep, hjc, hsupp i j g.row_alive hnz]
    · have hact_eq : (fun j => if j = c then true else s'.activeCol j) = s.activeCol := by
        funext j; by_cases hjc : j = c
        · subst hjc; simp [g.col_active]
        · simp [s', safePeelStep, hjc]
      rw [hact_eq]; exact hwo

/-- **Exact Kernel Bijection under Safe-Peel:**
    1. Restriction: every `w ∈ ker(s)` lies in `ker(s')` and agrees mod `r` with `solveRec` on `c`.
    2. Unique Lift: every `w ∈ ker(s')` lifts via `solveRec` to `w' ∈ ker(s)` agreeing on all `j ≠ c`. -/
theorem safePeel_kernel_bijection {R C : Nat} {r chi : Int}
    (hchi : (chi * chi - chi + 1) % r = 0)
    (s : FiltState R C) (i : Fin R) (c : Fin C) (g : SafePeelGuard s i c) :
    let prec : PivotRec C := ⟨c, s.mat i, g.pivot_unit⟩
    let s' := s.safePeelStep i c g
    (∀ w, s.InKernel r chi w → s'.InKernel r chi w ∧ ∀ j, w j % r = solveRec r chi prec w j % r) ∧
    (∀ w, s'.InKernel r chi w →
      s.InKernel r chi (solveRec r chi prec w) ∧ ∀ j, j ≠ c → solveRec r chi prec w j = w j) := by
  intro prec s'
  constructor
  · intro w hw
    refine ⟨fun i' hi' => ?_, solveRec_unique hchi prec w (hw i g.row_alive)⟩
    by_cases hi'i : i' = i
    · subst hi'i; simp [s', safePeelStep] at hi'
    · exact hw i' (by simpa [s', safePeelStep, hi'i] using hi')
  · intro w hw
    refine ⟨fun i' hi' => ?_, fun j hjc => by simp [solveRec, prec, hjc]⟩
    by_cases hi'i : i' = i
    · subst hi'i; exact solveRec_satisfies hchi prec w
    · have hdot : rowDot r chi (s.mat i') (solveRec r chi prec w) % r =
          rowDot r chi (s.mat i') w % r := by
        apply rowDot_mod_congr
        intro j hnz
        have hjc : j ≠ c := by intro heq; subst heq; exact hnz (g.deg_one i' hi'i hi')
        simp [solveRec, prec, hjc]
      rw [hdot]
      exact hw i' (by simp [s', safePeelStep, hi'i, hi'])

/-! ### 3.2 Transition 2: Degree-Preserving Excess Trim (Algorithm 3 Step 5) & Formal H-R Separation -/

structure ExcessTrimGuard {R C : Nat} (s : FiltState R C) (i : Fin R) : Prop where
  row_alive : s.aliveRow i = true
  all_cols_deg_ge2 : ∀ j : Fin C, s.mat i j ≠ 0 → 2 ≤ s.colDeg j

def excessTrimStep {R C : Nat} (s : FiltState R C) (i : Fin R)
    (_g : ExcessTrimGuard s i) : FiltState R C where
  mat := s.mat
  aliveRow := fun k => if k = i then false else s.aliveRow k
  activeCol := s.activeCol
  stack := s.stack

theorem excessTrim_decreases_rows {R C : Nat} (s : FiltState R C) (i : Fin R)
    (g : ExcessTrimGuard s i) :
    (s.excessTrimStep i g).rowAliveCount + 1 = s.rowAliveCount :=
  finCount_set_false s.aliveRow i g.row_alive

theorem excessTrim_preserves_cols {R C : Nat} (s : FiltState R C) (i : Fin R)
    (g : ExcessTrimGuard s i) :
    (s.excessTrimStep i g).colActiveCount = s.colActiveCount := rfl

theorem excessTrim_preserves_zeroLoss {R C : Nat} {obs : Fin C → Prop}
    (s : FiltState R C) (i : Fin R) (g : ExcessTrimGuard s i)
    (hinv : s.ZeroLossInv obs) :
    (s.excessTrimStep i g).ZeroLossInv obs := by
  rcases hinv with ⟨hcov, hdisj, hdeg, hsupp, hwo⟩
  let s' := s.excessTrimStep i g
  refine ⟨hcov, hdisj, ?_, ?_, hwo⟩
  · intro j ha
    by_cases hnz : s.mat i j ≠ 0
    · have h2 : 2 ≤ s.colDeg j := g.all_cols_deg_ge2 j hnz
      have htrue : (s.aliveRow i && decide (s.mat i j ≠ 0)) = true := by simp [g.row_alive, hnz]
      rcases (finCount_ge_two_iff htrue).mp h2 with ⟨i', hi'ne, hi't⟩
      exact finCount_pos_iff.mpr ⟨i', by
        simp only [excessTrimStep, hi'ne, ↓reduceIte]; exact hi't⟩
    · have hz : s.mat i j = 0 := Classical.byContradiction hnz
      have h1 : 1 ≤ s.colDeg j := hdeg j ha
      rcases finCount_pos_iff.mp (by omega : 0 < s.colDeg j) with ⟨i', hi't⟩
      have hi'ne : i' ≠ i := by intro heq; subst heq; simp [hz] at hi't
      exact finCount_pos_iff.mpr ⟨i', by
        simp only [excessTrimStep, hi'ne, ↓reduceIte]; exact hi't⟩
  · intro i' j ha' hnz
    by_cases hi'i : i' = i
    · subst hi'i; simp [excessTrimStep] at ha'
    · exact hsupp i' j (by simpa [excessTrimStep, hi'i] using ha') hnz

theorem excessTrim_kernel_inclusion {R C : Nat} {r chi : Int}
    (s : FiltState R C) (i : Fin R) (g : ExcessTrimGuard s i) (w : Fin C → Int)
    (hw : s.InKernel r chi w) :
    (s.excessTrimStep i g).InKernel r chi w := by
  intro i' hi'
  by_cases hi'i : i' = i
  · subst hi'i; simp [excessTrimStep] at hi'
  · exact hw i' (by simpa [excessTrimStep, hi'i] using hi')

/-- **Formal Counterexample (Zero-Column-Loss Excess Trim CAN Strictly Enlarge the Kernel):**
    Over `Z[ω]` modulo `r = 7` with `χ = 3` (`3^2 - 3 + 1 = 7 ≡ 0 mod 7`):
      Row 0: [1, 1]
      Row 1: [1, 1]
      Row 2: [1, 2]
    All columns have degree 3 ≥ 2, so trimming Row 2 satisfies `ExcessTrimGuard` with 0 lost columns.
    Before trim: `ker = {0}` (full column rank 2).
    After trim: `[1, -1] = [1, 6]` is a NONZERO kernel vector!
    This formally separates H3 zero-column-loss from H-R (full rank). -/
theorem excessTrim_can_enlarge_kernel :
    let r : Int := 7
    let chi : Int := 3
    let mat : Fin 3 → Fin 2 → ZOmega := fun i j =>
      match i.val, j.val with
      | 0, 0 => ⟨1, 0⟩ | 0, 1 => ⟨1, 0⟩
      | 1, 0 => ⟨1, 0⟩ | 1, 1 => ⟨1, 0⟩
      | 2, 0 => ⟨1, 0⟩ | 2, 1 => ⟨2, 0⟩
      | _, _ => 0
    let s : FiltState 3 2 := ⟨mat, fun _ => true, fun _ => true, []⟩
    (chi * chi - chi + 1) % r = 0 ∧
    ∃ (g : ExcessTrimGuard s ⟨2, by decide⟩),
      (∀ w, s.InKernel r chi w → w ⟨0, by decide⟩ % r = 0 ∧ w ⟨1, by decide⟩ % r = 0) ∧
      (∃ w, (s.excessTrimStep ⟨2, by decide⟩ g).InKernel r chi w ∧ w ⟨0, by decide⟩ % r ≠ 0) := by
  intro r chi mat s
  refine ⟨by decide, ?_⟩
  have hg : ExcessTrimGuard s ⟨2, by decide⟩ := ⟨rfl, fun j _ => by
    rcases j with ⟨jv, hjv⟩
    cases jv with
    | zero => show 2 ≤ s.colDeg ⟨0, by decide⟩; decide
    | succ jv' =>
      cases jv' with
      | zero => show 2 ≤ s.colDeg ⟨1, by decide⟩; decide
      | succ _ => omega⟩
  refine ⟨hg, ?_, ?_⟩
  · intro w hw
    have h0 := hw ⟨0, by decide⟩ rfl
    have h2 := hw ⟨2, by decide⟩ rfl
    have h0' : (w ⟨0, by decide⟩ + w ⟨1, by decide⟩) % 7 = 0 := by
      have htmp : (0 + 1 * w ⟨0, by decide⟩ + 1 * w ⟨1, by decide⟩) % 7 = 0 := h0
      omega
    have h2' : (w ⟨0, by decide⟩ + 2 * w ⟨1, by decide⟩) % 7 = 0 := by
      have htmp : (0 + 1 * w ⟨0, by decide⟩ + 2 * w ⟨1, by decide⟩) % 7 = 0 := h2
      omega
    dsimp only [r]
    omega
  · refine ⟨fun j => if j.val = 0 then 1 else 6, ?_, by decide⟩
    intro i hi
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero => show rowDot r chi (s.mat ⟨0, by decide⟩) (fun j => if j.val = 0 then 1 else 6) % r = 0; decide
    | succ iv' =>
      cases iv' with
      | zero => show rowDot r chi (s.mat ⟨1, by decide⟩) (fun j => if j.val = 0 then 1 else 6) % r = 0; decide
      | succ iv'' =>
        cases iv'' with
        | zero => simp [excessTrimStep] at hi
        | succ _ => omega

/-! ### 3.3 Transition 3: Guarded Markowitz Merge over `Z[ω]` (Algorithm 3 Step 6) -/

/-- Matrix after eliminating column `c` from all alive rows `k ≠ i` using pivot row `i`. -/
def mergeMat {R C : Nat} (s : FiltState R C) (i : Fin R) (c : Fin C) : Fin R → Fin C → ZOmega :=
  fun k j =>
    if k = i then s.mat k j
    else if s.aliveRow k && decide (s.mat k c ≠ 0) then
      s.mat k j - (s.mat k c * (s.mat i c).invUnit) * s.mat i j
    else s.mat k j

/-- Guard for Guarded Markowitz Merge over `Z[ω]`: pivot is an Eisenstein unit and NO active
    co-column `j ≠ c` cancels to degree 0 after elimination. -/
structure GuardedMergeGuard {R C : Nat} (s : FiltState R C) (i : Fin R) (c : Fin C) : Prop where
  row_alive : s.aliveRow i = true
  col_active : s.activeCol c = true
  pivot_unit : (s.mat i c).isUnit = true
  no_col_cancelled : ∀ j : Fin C, j ≠ c → s.activeCol j = true →
    ∃ k : Fin R, k ≠ i ∧ s.aliveRow k = true ∧ mergeMat s i c k j ≠ 0

def guardedMergeStep {R C : Nat} (s : FiltState R C) (i : Fin R) (c : Fin C)
    (g : GuardedMergeGuard s i c) : FiltState R C where
  mat := mergeMat s i c
  aliveRow := fun k => if k = i then false else s.aliveRow k
  activeCol := fun j => if j = c then false else s.activeCol j
  stack := ⟨c, s.mat i, g.pivot_unit⟩ :: s.stack

theorem guardedMerge_decreases_rows {R C : Nat} (s : FiltState R C) (i : Fin R) (c : Fin C)
    (g : GuardedMergeGuard s i c) :
    (s.guardedMergeStep i c g).rowAliveCount + 1 = s.rowAliveCount :=
  finCount_set_false s.aliveRow i g.row_alive

theorem guardedMerge_decreases_cols {R C : Nat} (s : FiltState R C) (i : Fin R) (c : Fin C)
    (g : GuardedMergeGuard s i c) :
    (s.guardedMergeStep i c g).colActiveCount + 1 = s.colActiveCount :=
  finCount_set_false s.activeCol c g.col_active

theorem guardedMerge_preserves_surplus {R C : Nat} (s : FiltState R C) (i : Fin R) (c : Fin C)
    (g : GuardedMergeGuard s i c) (h_omit : Nat) :
    (s.guardedMergeStep i c g).rowAliveCount - ((s.guardedMergeStep i c g).colActiveCount + h_omit) =
      s.rowAliveCount - (s.colActiveCount + h_omit) := by
  have hr := guardedMerge_decreases_rows s i c g
  have hc := guardedMerge_decreases_cols s i c g
  omega

/-- Eliminating column `c` zeroes out `(mergeMat s i c) k c` for every alive `k ≠ i`! -/
theorem mergeMat_pivot_col_zero {R C : Nat} (s : FiltState R C) (i : Fin R) (c : Fin C)
    (hu : (s.mat i c).isUnit = true) (k : Fin R) (hki : k ≠ i) (hk : s.aliveRow k = true) :
    mergeMat s i c k c = 0 := by
  by_cases hnz : s.mat k c ≠ 0
  · have hrow : mergeMat s i c k c = s.mat k c - (s.mat k c * (s.mat i c).invUnit) * s.mat i c := by
      simp [mergeMat, hki, hk, hnz]
    rw [hrow, ZOmega.mul_assoc, ZOmega.invUnit_mul_of_isUnit hu, ZOmega.mul_one, ZOmega.sub_self]
  · have hrow : mergeMat s i c k c = s.mat k c := by simp [mergeMat, hki, hk, hnz]
    rw [hrow]; exact Classical.byContradiction hnz

theorem guardedMerge_preserves_zeroLoss {R C : Nat} {obs : Fin C → Prop}
    (s : FiltState R C) (i : Fin R) (c : Fin C) (g : GuardedMergeGuard s i c)
    (hinv : s.ZeroLossInv obs) :
    (s.guardedMergeStep i c g).ZeroLossInv obs := by
  rcases hinv with ⟨hcov, hdisj, _, hsupp, hwo⟩
  let s' := s.guardedMergeStep i c g
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j; rw [← hcov j]
    constructor
    · rintro (ha | ⟨rec, hmem, hcol⟩)
      · by_cases hjc : j = c
        · subst hjc; simp [guardedMergeStep] at ha
        · exact Or.inl (by simpa [guardedMergeStep, hjc] using ha)
      · cases hmem with
        | head => subst hcol; exact Or.inl g.col_active
        | tail _ hm => exact Or.inr ⟨rec, hm, hcol⟩
    · rintro (ha | ⟨rec, hmem, hcol⟩)
      · by_cases hjc : j = c
        · subst hjc; exact Or.inr ⟨⟨j, s.mat i, g.pivot_unit⟩, List.Mem.head _, rfl⟩
        · exact Or.inl (by simp [guardedMergeStep, hjc, ha])
      · exact Or.inr ⟨rec, List.Mem.tail _ hmem, hcol⟩
  · intro j ha ⟨rec, hmem, hcol⟩
    by_cases hjc : j = c
    · subst hjc; simp [guardedMergeStep] at ha
    · have ha0 : s.activeCol j = true := by simpa [guardedMergeStep, hjc] using ha
      cases hmem with
      | head => exact hjc hcol.symm
      | tail _ hm => exact hdisj j ha0 ⟨rec, hm, hcol⟩
  · intro j ha
    by_cases hjc : j = c
    · subst hjc; simp [guardedMergeStep] at ha
    · have ha0 : s.activeCol j = true := by simpa [guardedMergeStep, hjc] using ha
      rcases g.no_col_cancelled j hjc ha0 with ⟨k, hki, hka, hnz⟩
      exact finCount_pos_iff.mpr ⟨k, by
        simp [guardedMergeStep, hki, hka, hnz]⟩
  · intro k j hk hnz
    by_cases hki : k = i
    · subst hki; simp [guardedMergeStep] at hk
    · have hka : s.aliveRow k = true := by simpa [guardedMergeStep, hki] using hk
      have hjc : j ≠ c := by
        intro heq; rw [heq] at hnz
        exact hnz (mergeMat_pivot_col_zero s i c g.pivot_unit k hki hka)
      have hj_act : s.activeCol j = true := by
        apply Classical.byContradiction
        intro hna
        have hkz : s.mat k j = 0 := by
          apply Classical.byContradiction; intro hknz
          exact hna (hsupp k j hka hknz)
        have hiz : s.mat i j = 0 := by
          apply Classical.byContradiction; intro hinz
          exact hna (hsupp i j g.row_alive hinz)
        apply hnz
        show mergeMat s i c k j = 0
        unfold mergeMat
        simp only [hki, ↓reduceIte, hka, Bool.true_and]
        split
        · rw [hkz, hiz, ZOmega.mul_zero, ZOmega.sub_zero]
        · exact hkz
      simp [guardedMergeStep, hjc, hj_act]
  · refine ⟨by simp [guardedMergeStep], ?_, ?_⟩
    · intro j hjc hnz
      simp [guardedMergeStep, hjc, hsupp i j g.row_alive hnz]
    · have hact_eq : (fun j => if j = c then true else s'.activeCol j) = s.activeCol := by
        funext j; by_cases hjc : j = c
        · subst hjc; simp [g.col_active]
        · simp [s', guardedMergeStep, hjc]
      rw [hact_eq]; exact hwo

/-- Key linear-algebraic identity for Markowitz merge over `Z[ω]`:
    for any `k ≠ i` with `aliveRow k = true`, `mergeRow(k) · w ≡ row(k) · w - mult · (row(i) · w) (mod r)`! -/
private theorem mergeMat_rowDot_mod {R C : Nat} {r chi : Int}
    (hchi : (chi * chi - chi + 1) % r = 0)
    (s : FiltState R C) (i k : Fin R) (c : Fin C) (hki : k ≠ i) (hk : s.aliveRow k = true)
    (w : Fin C → Int) :
    let mult := if s.mat k c ≠ 0 then ZOmega.phiChi r chi (s.mat k c * (s.mat i c).invUnit) else 0
    rowDot r chi (mergeMat s i c k) w % r =
      (rowDot r chi (s.mat k) w - mult * rowDot r chi (s.mat i) w) % r := by
  intro mult
  by_cases hnz : s.mat k c ≠ 0
  · have hmult : mult = ZOmega.phiChi r chi (s.mat k c * (s.mat i c).invUnit) := by simp [mult, hnz]
    rw [hmult]
    unfold rowDot
    rw [← finSumInt_mul_left, ← finSumInt_sub]
    apply finSumInt_mod_congr
    intro j
    have hrow : mergeMat s i c k j =
        s.mat k j - (s.mat k c * (s.mat i c).invUnit) * s.mat i j := by
      simp [mergeMat, hki, hk, hnz]
    rw [hrow, ZOmega.phiChi_sub, ZOmega.phiChi_mul hchi]
    calc
      ((ZOmega.phiChi r chi (s.mat k j) -
        (ZOmega.phiChi r chi (s.mat k c * (s.mat i c).invUnit) *
         ZOmega.phiChi r chi (s.mat i j)) % r) % r * w j) % r
          = ((ZOmega.phiChi r chi (s.mat k j) -
              (ZOmega.phiChi r chi (s.mat k c * (s.mat i c).invUnit) *
               ZOmega.phiChi r chi (s.mat i j)) % r) * w j) % r := by
            rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      _ = (ZOmega.phiChi r chi (s.mat k j) * w j -
           ((ZOmega.phiChi r chi (s.mat k c * (s.mat i c).invUnit) *
             ZOmega.phiChi r chi (s.mat i j)) % r) * w j) % r := by rw [Int.sub_mul]
      _ = (ZOmega.phiChi r chi (s.mat k j) * w j % r -
           (((ZOmega.phiChi r chi (s.mat k c * (s.mat i c).invUnit) *
              ZOmega.phiChi r chi (s.mat i j)) % r) * w j) % r) % r := Int.sub_emod ..
      _ = (ZOmega.phiChi r chi (s.mat k j) * w j % r -
           (ZOmega.phiChi r chi (s.mat k c * (s.mat i c).invUnit) *
            (ZOmega.phiChi r chi (s.mat i j) * w j)) % r) % r := by
            rw [Int.mul_emod ((_ * _) % r), Int.emod_emod, ← Int.mul_emod, Int.mul_assoc]
      _ = (ZOmega.phiChi r chi (s.mat k j) * w j -
           ZOmega.phiChi r chi (s.mat k c * (s.mat i c).invUnit) *
           (ZOmega.phiChi r chi (s.mat i j) * w j)) % r := (Int.sub_emod ..).symm
  · have hmult : mult = 0 := by simp [mult, hnz]
    rw [hmult, Int.zero_mul, Int.sub_zero]
    apply finSumInt_mod_congr
    intro j
    have hrow : mergeMat s i c k j = s.mat k j := by simp [mergeMat, hki, hk, hnz]
    rw [hrow]

/-- **Exact Kernel Bijection under Guarded Markowitz Merge over `Z[ω]`:**
    1. Restriction: every `w ∈ ker(s)` lies in `ker(s')` and agrees mod `r` with `solveRec` on `c`.
    2. Unique Lift: every `w ∈ ker(s')` lifts via `solveRec` to `w' ∈ ker(s)` agreeing on all `j ≠ c`. -/
theorem guardedMerge_kernel_bijection {R C : Nat} {r chi : Int}
    (hchi : (chi * chi - chi + 1) % r = 0)
    (s : FiltState R C) (i : Fin R) (c : Fin C) (g : GuardedMergeGuard s i c) :
    let prec : PivotRec C := ⟨c, s.mat i, g.pivot_unit⟩
    let s' := s.guardedMergeStep i c g
    (∀ w, s.InKernel r chi w → s'.InKernel r chi w ∧ ∀ j, w j % r = solveRec r chi prec w j % r) ∧
    (∀ w, s'.InKernel r chi w →
      s.InKernel r chi (solveRec r chi prec w) ∧ ∀ j, j ≠ c → solveRec r chi prec w j = w j) := by
  intro prec s'
  constructor
  · intro w hw
    refine ⟨fun k hk => ?_, solveRec_unique hchi prec w (hw i g.row_alive)⟩
    by_cases hki : k = i
    · subst hki; simp [s', guardedMergeStep] at hk
    · have hka : s.aliveRow k = true := by simpa [s', guardedMergeStep, hki] using hk
      have hmd := mergeMat_rowDot_mod hchi s i k c hki hka w
      change rowDot r chi (mergeMat s i c k) w % r = 0
      rw [hmd, Int.sub_emod, hw k hka, Int.mul_emod, hw i g.row_alive, Int.mul_zero, Int.zero_emod]
      simp
  · intro w hw
    let w' := solveRec r chi prec w
    refine ⟨fun k hk => ?_, fun j hjc => by simp [solveRec, prec, hjc]⟩
    by_cases hki : k = i
    · subst hki; exact solveRec_satisfies hchi prec w
    · have hsat_i : rowDot r chi (s.mat i) w' % r = 0 := solveRec_satisfies hchi prec w
      have hmd := mergeMat_rowDot_mod hchi s i k c hki hk w'
      have hcongr_k : rowDot r chi (mergeMat s i c k) w' % r =
          rowDot r chi (mergeMat s i c k) w % r := by
        apply rowDot_mod_congr
        intro j hnz
        have hjc : j ≠ c := by
          intro heq; rw [heq] at hnz
          exact hnz (mergeMat_pivot_col_zero s i c g.pivot_unit k hki hk)
        simp [w', solveRec, prec, hjc]
      have hzero_k : rowDot r chi (mergeMat s i c k) w' % r = 0 := by
        rw [hcongr_k]; exact hw k (by simp [s', guardedMergeStep, hki, hk])
      dsimp only at hmd
      rw [hzero_k] at hmd
      rw [Int.sub_emod, Int.mul_emod _ (rowDot r chi (s.mat i) w'), hsat_i, Int.mul_zero,
          Int.zero_emod, Int.sub_zero, Int.emod_emod] at hmd
      exact hmd.symm

/-! ### 3.4 Multi-Step Filtering Trace: Termination & Full Pipeline Soundness -/

/-- One legal H3 guarded filtering transition (Safe-Peel, Excess-Trim, or Guarded-Merge). -/
inductive FiltStep {R C : Nat} : FiltState R C → FiltState R C → Prop
  | peel (s : FiltState R C) (i : Fin R) (c : Fin C) (g : SafePeelGuard s i c) :
      FiltStep s (s.safePeelStep i c g)
  | trim (s : FiltState R C) (i : Fin R) (g : ExcessTrimGuard s i) :
      FiltStep s (s.excessTrimStep i g)
  | merge (s : FiltState R C) (i : Fin R) (c : Fin C) (g : GuardedMergeGuard s i c) :
      FiltStep s (s.guardedMergeStep i c g)

/-- Multi-step filtering trace with explicit step count `steps`. -/
inductive FiltTrace {R C : Nat} : Nat → FiltState R C → FiltState R C → Prop
  | refl (s : FiltState R C) : FiltTrace 0 s s
  | cons {n : Nat} {s1 s2 s3 : FiltState R C} :
      FiltStep s1 s2 → FiltTrace n s2 s3 → FiltTrace (n + 1) s1 s3

theorem filtStep_decreases_rows {R C : Nat} {s1 s2 : FiltState R C} (h : FiltStep s1 s2) :
    s2.rowAliveCount + 1 = s1.rowAliveCount := by
  cases h with
  | peel i c g => exact safePeel_decreases_rows s1 i c g
  | trim i g => exact excessTrim_decreases_rows s1 i g
  | merge i c g => exact guardedMerge_decreases_rows s1 i c g

theorem filtStep_preserves_zeroLoss {R C : Nat} {obs : Fin C → Prop} {s1 s2 : FiltState R C}
    (h : FiltStep s1 s2) (hinv : s1.ZeroLossInv obs) : s2.ZeroLossInv obs := by
  cases h with
  | peel i c g => exact safePeel_preserves_zeroLoss s1 i c g hinv
  | trim i g => exact excessTrim_preserves_zeroLoss s1 i g hinv
  | merge i c g => exact guardedMerge_preserves_zeroLoss s1 i c g hinv

theorem filtStep_preserves_kernel {R C : Nat} {r chi : Int}
    (hchi : (chi * chi - chi + 1) % r = 0)
    {s1 s2 : FiltState R C} (h : FiltStep s1 s2) {w : Fin C → Int} (hw : s1.InKernel r chi w) :
    s2.InKernel r chi w := by
  cases h with
  | peel i c g => exact ((safePeel_kernel_bijection hchi s1 i c g).1 w hw).1
  | trim i g => exact excessTrim_kernel_inclusion s1 i g w hw
  | merge i c g => exact ((guardedMerge_kernel_bijection hchi s1 i c g).1 w hw).1

/-- **MAIN DETERMINISTIC H3 FILTERING THEOREM (Termination + Zero-Loss + Kernel & LIFO Soundness):**
    For EVERY finite trace of `steps` guarded filtering operations (`SafePeel`, `ExcessTrim`,
    `GuardedMerge`) from initial state `s0` to residual state `sf`:
    1. **Termination bound:** `steps + sf.rowAliveCount = s0.rowAliveCount` (hence `steps ≤ s0.rowAliveCount`,
       so NO infinite execution is possible).
    2. **Zero-column-loss conservation:** `ZeroLossInv s0 obs → ZeroLossInv sf obs` (`n_lost_cols = 0`).
    3. **Forward kernel soundness:** every true virtual-log vector `w ∈ ker(s0)` remains in `ker(sf)`.
    4. **LIFO back-substitution soundness:** any core solution `w_core ∈ ker(sf)` extended by
       `backSub r chi sf.stack w_core` preserves all active columns and satisfies EVERY stacked
       pivot equation mod `r`! -/
theorem H3_filtering_pipeline_theorem {R C : Nat} {r chi : Int} {obs : Fin C → Prop}
    (hchi : (chi * chi - chi + 1) % r = 0)
    {steps : Nat} {s0 sf : FiltState R C}
    (htr : FiltTrace steps s0 sf) (hinv0 : s0.ZeroLossInv obs) :
    steps + sf.rowAliveCount = s0.rowAliveCount ∧
    sf.ZeroLossInv obs ∧
    (∀ w, s0.InKernel r chi w → sf.InKernel r chi w) ∧
    (∀ w_core,
      (∀ j, sf.activeCol j = true → backSub r chi sf.stack w_core j = w_core j) ∧
      (∀ rec ∈ sf.stack, rowDot r chi rec.row (backSub r chi sf.stack w_core) % r = 0)) := by
  have hrec : ∀ {n : Nat} {a b : FiltState R C}, FiltTrace n a b → a.ZeroLossInv obs →
      n + b.rowAliveCount = a.rowAliveCount ∧ b.ZeroLossInv obs ∧
      (∀ w, a.InKernel r chi w → b.InKernel r chi w) := by
    intro n a b h
    induction h with
    | refl s => intro hi; exact ⟨by omega, hi, fun _ hw => hw⟩
    | cons hst hrest ih =>
      intro hi
      have hdec := filtStep_decreases_rows hst
      have hi2 := filtStep_preserves_zeroLoss hst hi
      rcases ih hi2 with ⟨hcnt, hinvf, hker⟩
      exact ⟨by omega, hinvf, fun w hw => hker w (filtStep_preserves_kernel hchi hst hw)⟩
  rcases hrec htr hinv0 with ⟨hcnt, hinvf, hker⟩
  exact ⟨hcnt, hinvf, hker, fun w_core => backSub_sound hchi sf.stack sf.activeCol w_core hinvf.2.2.2.2⟩

theorem backSub_append {C : Nat} (r chi : Int) :
    ∀ (st1 st2 : List (PivotRec C)) (w : Fin C → Int),
      backSub r chi (st1 ++ st2) w = backSub r chi st2 (backSub r chi st1 w)
  | [], _, _ => rfl
  | rec :: rest, st2, w => by
    simp only [List.cons_append, backSub]
    exact backSub_append r chi rest st2 (solveRec r chi rec w)

theorem solveRec_mod_congr {C : Nat} {r chi : Int} (prec : PivotRec C) {w1 w2 : Fin C → Int}
    (h : ∀ j, w1 j % r = w2 j % r) :
    ∀ j, solveRec r chi prec w1 j % r = solveRec r chi prec w2 j % r := by
  intro j
  unfold solveRec
  by_cases hj : j = prec.col
  · subst hj
    simp only [↓reduceIte, Int.emod_emod]
    have hoff : finSumInt (fun k => if k = prec.col then 0 else ZOmega.phiChi r chi (prec.row k) * w1 k) % r =
        finSumInt (fun k => if k = prec.col then 0 else ZOmega.phiChi r chi (prec.row k) * w2 k) % r := by
      apply finSumInt_mod_congr; intro k
      by_cases hk : k = prec.col
      · simp [hk]
      · simp only [hk, ↓reduceIte]; rw [Int.mul_emod, h k, ← Int.mul_emod]
    rw [← mul_emod_right, hoff, mul_emod_right]
  · simp only [hj, ↓reduceIte]; exact h j

/-- Trim-free filtering step (`SafePeel` or `GuardedMerge` only; no row-dropping `ExcessTrim`). -/
inductive TrimFreeStep {R C : Nat} : FiltState R C → FiltState R C → Prop
  | peel (s : FiltState R C) (i : Fin R) (c : Fin C) (g : SafePeelGuard s i c) :
      TrimFreeStep s (s.safePeelStep i c g)
  | merge (s : FiltState R C) (i : Fin R) (c : Fin C) (g : GuardedMergeGuard s i c) :
      TrimFreeStep s (s.guardedMergeStep i c g)

inductive TrimFreeTrace {R C : Nat} : Nat → FiltState R C → FiltState R C → Prop
  | refl (s : FiltState R C) : TrimFreeTrace 0 s s
  | cons {n : Nat} {s1 s2 s3 : FiltState R C} :
      TrimFreeStep s1 s2 → TrimFreeTrace n s2 s3 → TrimFreeTrace (n + 1) s1 s3

/-- **MULTI-STEP EXACT KERNEL BIJECTION FOR TRIM-FREE FILTERING (`SafePeel` + `GuardedMerge`):**
    For ANY finite trace of `SafePeel` and `GuardedMerge` steps from `s0` (`s0.stack = []`) to `sf`:
    1. **Exact Restriction & LIFO Uniqueness:** every `w ∈ ker(s0)` lies in `ker(sf)` and agrees
       mod `r` with `backSub r chi sf.stack w` on EVERY coordinate `j : Fin C`.
    2. **Exact Multi-Step Backward Lift:** every `w_core ∈ ker(sf)` lifts via `backSub r chi sf.stack w_core`
       into `ker(s0)` (satisfying EVERY initial alive row of `s0` modulo `r`), agreeing identically
       with `w_core` on all active columns of `sf`! -/
theorem trimFree_trace_kernel_bijection {R C : Nat} {r chi : Int} {obs : Fin C → Prop}
    (hchi : (chi * chi - chi + 1) % r = 0)
    {steps : Nat} {s0 sf : FiltState R C}
    (htr : TrimFreeTrace steps s0 sf) (hinv0 : s0.ZeroLossInv obs) (hstk0 : s0.stack = []) :
    (∀ w, s0.InKernel r chi w →
      sf.InKernel r chi w ∧ ∀ j, w j % r = backSub r chi sf.stack w j % r) ∧
    (∀ w_core, sf.InKernel r chi w_core →
      s0.InKernel r chi (backSub r chi sf.stack w_core) ∧
      ∀ j, sf.activeCol j = true → backSub r chi sf.stack w_core j = w_core j) := by
  have hgen : ∀ {n : Nat} {a b : FiltState R C}, TrimFreeTrace n a b → a.ZeroLossInv obs →
      ∃ delta : List (PivotRec C),
        b.stack = delta ++ a.stack ∧
        b.ZeroLossInv obs ∧
        (∀ w, a.InKernel r chi w → b.InKernel r chi w ∧ ∀ j, w j % r = backSub r chi delta w j % r) ∧
        (∀ w_core, b.InKernel r chi w_core → a.InKernel r chi (backSub r chi delta w_core)) := by
    intro n a b h
    induction h with
    | refl s =>
      intro hi
      exact ⟨[], rfl, hi, fun w hw => ⟨hw, fun _ => rfl⟩, fun w hw => hw⟩
    | cons hst hrest ih =>
      rename_i m s1 s2 s3
      intro hi1
      have h1 : ∃ prec : PivotRec C,
          s2.stack = prec :: s1.stack ∧
          s2.ZeroLossInv obs ∧
          (∀ w, s1.InKernel r chi w → s2.InKernel r chi w ∧ ∀ j, w j % r = solveRec r chi prec w j % r) ∧
          (∀ w, s2.InKernel r chi w → s1.InKernel r chi (solveRec r chi prec w)) := by
        cases hst with
        | peel i c g =>
          have hbij := safePeel_kernel_bijection hchi s1 i c g
          exact ⟨⟨c, s1.mat i, g.pivot_unit⟩, rfl, safePeel_preserves_zeroLoss s1 i c g hi1,
                 hbij.1, fun w hw => (hbij.2 w hw).1⟩
        | merge i c g =>
          have hbij := guardedMerge_kernel_bijection hchi s1 i c g
          exact ⟨⟨c, s1.mat i, g.pivot_unit⟩, rfl, guardedMerge_preserves_zeroLoss s1 i c g hi1,
                 hbij.1, fun w hw => (hbij.2 w hw).1⟩
      rcases h1 with ⟨prec, hstk2, hi2, hfwd1, hbwd1⟩
      rcases ih hi2 with ⟨delta, hstk3, hi3, hfwd2, hbwd2⟩
      refine ⟨delta ++ [prec], ?_, hi3, ?_, ?_⟩
      · rw [hstk3, hstk2, List.append_assoc]; rfl
      · intro w hw1
        rcases hfwd1 w hw1 with ⟨hw2, huniq1⟩
        rcases hfwd2 w hw2 with ⟨hw3, huniq2⟩
        refine ⟨hw3, fun j => ?_⟩
        rw [backSub_append]
        change w j % r = solveRec r chi prec (backSub r chi delta w) j % r
        rw [← solveRec_mod_congr prec huniq2 j]
        exact huniq1 j
      · intro w_core hwc
        rw [backSub_append]
        exact hbwd1 (backSub r chi delta w_core) (hbwd2 w_core hwc)
  rcases hgen htr hinv0 with ⟨delta, hstk, hinvf, hfwd, hbwd⟩
  have hdeq : sf.stack = delta := by rw [hstk, hstk0, List.append_nil]
  rw [hdeq]
  refine ⟨hfwd, fun w_core hwc => ⟨hbwd w_core hwc, ?_⟩⟩
  have hwo : stackWellOrdered sf.activeCol delta := by rw [← hdeq]; exact hinvf.2.2.2.2
  exact (backSub_sound hchi delta sf.activeCol w_core hwo).1

/-! ### 3.5 Exact Safe-Peel Stall Characterization & Multi-Singleton Witness -/

/-- **Exact Safe-Peel Stall Characterization:**
    Suppose column `c` is active with `colDeg s c = 1` and unique alive incident row `i`.
    Then `SafePeelGuard s i c` FAILS (a Safe-Peel stall occurs at `(i, c)`) **if and only if**
    either `(s.mat i c)` is NOT an Eisenstein unit OR row `i` is a **multi-singleton row**
    containing another nonzero column `c' ≠ c` of degree `1`! -/
theorem safePeel_stall_iff {R C : Nat} {obs : Fin C → Prop}
    (s : FiltState R C) (i : Fin R) (c : Fin C)
    (hinv : s.ZeroLossInv obs)
    (hi : s.aliveRow i = true) (hc : s.activeCol c = true)
    (hnz : s.mat i c ≠ 0) (hdeg1 : s.colDeg c = 1) :
    (¬ Nonempty (SafePeelGuard s i c)) ↔
      ((s.mat i c).isUnit = false ∨ ∃ c' : Fin C, c' ≠ c ∧ s.mat i c' ≠ 0 ∧ s.colDeg c' = 1) := by
  have htrue : (s.aliveRow i && decide (s.mat i c ≠ 0)) = true := by simp [hi, hnz]
  have hunique : ∀ i' : Fin R, i' ≠ i → s.aliveRow i' = true → s.mat i' c = 0 := by
    intro i' hi' hia
    have hf := (finCount_eq_one_iff htrue).mp hdeg1 i' hi'
    simp [hia] at hf; exact hf
  constructor
  · intro hno
    by_cases hu : (s.mat i c).isUnit = true
    · right
      apply Classical.byContradiction
      intro hno_ms
      apply hno
      refine ⟨⟨hi, hc, hu, hunique, fun j hjc hjnz => ?_⟩⟩
      have hj_act : s.activeCol j = true := hinv.2.2.2.1 i j hi hjnz
      have hj_ge1 : 1 ≤ s.colDeg j := hinv.2.2.1 j hj_act
      by_cases hj1 : s.colDeg j = 1
      · exfalso; exact hno_ms ⟨j, hjc, hjnz, hj1⟩
      · omega
    · left; cases h : (s.mat i c).isUnit <;> simp_all
  · rintro (hnu | ⟨c', hc'ne, hc'nz, hc'deg1⟩) ⟨g⟩
    · rw [g.pivot_unit] at hnu; cases hnu
    · have := g.co_cols_deg_ge2 c' hc'ne hc'nz; omega

/-- **Explicit Multi-Singleton Safe-Peel Stall Witness:**
    Even when EVERY nonzero entry is an Eisenstein unit (`±1`), a single row containing two
    degree-1 columns stalls Safe-Peel! -/
theorem multiSingleton_stall_witness :
    let mat : Fin 1 → Fin 2 → ZOmega := fun _ _ => ⟨1, 0⟩
    let s : FiltState 1 2 := ⟨mat, fun _ => true, fun _ => true, []⟩
    s.colDeg ⟨0, by decide⟩ = 1 ∧
    s.colDeg ⟨1, by decide⟩ = 1 ∧
    (s.mat ⟨0, by decide⟩ ⟨0, by decide⟩).isUnit = true ∧
    ¬ Nonempty (SafePeelGuard s ⟨0, by decide⟩ ⟨0, by decide⟩) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨g⟩
  have h2 := g.co_cols_deg_ge2 ⟨1, by decide⟩ (by decide) (by decide)
  have h1 : (FiltState.mk (fun (_ : Fin 1) (_ : Fin 2) => (⟨1, 0⟩ : ZOmega))
      (fun _ => true) (fun _ => true) []).colDeg ⟨1, by decide⟩ = 1 := by decide
  omega

end FiltState

/-! ## Section 4: Topological Partial Triangulation (`L_rec`, `M_prod`) & Schur-Complement Bijection -/

/-- Timestamp-ordered lower-triangular system `L : Fin k → Fin k → Int` modulo `r`
    (exact formalization of Algorithm 3 Step 7 & v86 `verify_live_filtsim_z6` lines 683–695,
    where each recorded pivot column `j` has timestamp `ts j` strictly preceding every row `i`
    in which `L i j ≠ 0` for `j ≠ i`). -/
structure TopoTriangular (k : Nat) (r : Int) where
  L : Fin k → Fin k → Int
  ts : Fin k → Nat
  diagInv : Fin k → Int
  diag_unit : ∀ i : Fin k, (L i i * diagInv i) % r = 1 % r
  topo_lower : ∀ i j : Fin k, L i j % r ≠ 0 → j = i ∨ ts j < ts i

namespace TopoTriangular

/-- Recursive triangular forward-substitution solver `u = L⁻¹ b (mod r)` by strong recursion on `ts i`. -/
def solveAux {k : Nat} {r : Int} (T : TopoTriangular k r) (b : Fin k → Int) :
    (bound : Nat) → (i : Fin k) → T.ts i < bound → Int
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | bound + 1, i, hi =>
    let offSum := finSumInt (fun j : Fin k =>
      if hlt : T.ts j < T.ts i then T.L i j * solveAux T b bound j (by omega) else 0)
    (T.diagInv i * (b i - offSum)) % r

/-- `solveAux` is independent of the recursion bound `bound > T.ts i`. -/
theorem solveAux_irrel {k : Nat} {r : Int} (T : TopoTriangular k r) (b : Fin k → Int) :
    ∀ (b1 b2 : Nat) (i : Fin k) (h1 : T.ts i < b1) (h2 : T.ts i < b2),
      solveAux T b b1 i h1 = solveAux T b b2 i h2
  | 0, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, 0, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | b1 + 1, b2 + 1, i, h1, h2 => by
    unfold solveAux
    have heq : finSumInt (fun j : Fin k =>
        if hlt : T.ts j < T.ts i then T.L i j * solveAux T b b1 j (by omega) else 0) =
      finSumInt (fun j : Fin k =>
        if hlt : T.ts j < T.ts i then T.L i j * solveAux T b b2 j (by omega) else 0) := by
      apply finSumInt_ext
      intro j
      by_cases hlt : T.ts j < T.ts i
      · simp only [hlt, ↓reduceDIte]
        rw [solveAux_irrel T b b1 b2 j (by omega) (by omega)]
      · simp only [hlt, ↓reduceDIte]
    rw [heq]

/-- Top-level inverse operator `L⁻¹ b (mod r)`. -/
def invMul {k : Nat} {r : Int} (T : TopoTriangular k r) (b : Fin k → Int) (i : Fin k) : Int :=
  solveAux T b (T.ts i + 1) i (Nat.lt_succ_self _)

/-- `L · (L⁻¹ b) ≡ b (mod r)` unconditionally! -/
theorem mul_invMul {k : Nat} {r : Int} (T : TopoTriangular k r) (b : Fin k → Int) (i : Fin k) :
    finSumInt (fun j : Fin k => T.L i j * T.invMul b j) % r = b i % r := by
  rw [finSumInt_split _ i]
  let offSum := finSumInt (fun j : Fin k =>
    if hlt : T.ts j < T.ts i then T.L i j * solveAux T b (T.ts i) j hlt else 0)
  have hoff : finSumInt (fun j : Fin k => if j = i then 0 else T.L i j * T.invMul b j) % r =
      offSum % r := by
    apply finSumInt_mod_congr
    intro j
    by_cases hji : j = i
    · subst hji; simp [Nat.lt_irrefl]
    · simp only [hji, ↓reduceIte]
      by_cases hlt : T.ts j < T.ts i
      · simp only [hlt, ↓reduceDIte]
        have hir := solveAux_irrel T b (T.ts j + 1) (T.ts i) j (Nat.lt_succ_self _) hlt
        change (T.L i j * solveAux T b (T.ts j + 1) j (Nat.lt_succ_self _)) % r = _
        rw [hir]
      · simp only [hlt, ↓reduceDIte]
        have hzero : T.L i j % r = 0 := by
          apply Classical.byContradiction
          intro hnz
          rcases T.topo_lower i j hnz with heq | hts
          · exact hji heq
          · exact hlt hts
        rw [Int.mul_emod, hzero, Int.zero_mul, Int.zero_emod]
  have hdiag : T.invMul b i = (T.diagInv i * (b i - offSum)) % r := rfl
  rw [Int.add_emod, hoff, hdiag]
  have hunit := T.diag_unit i
  calc
    ((T.L i i * ((T.diagInv i * (b i - offSum)) % r)) % r + offSum % r) % r
        = ((T.L i i * (T.diagInv i * (b i - offSum))) % r + offSum % r) % r := by
          rw [mul_emod_right]
    _ = (((T.L i i * T.diagInv i) * (b i - offSum)) % r + offSum % r) % r := by
          rw [Int.mul_assoc]
    _ = (((T.L i i * T.diagInv i % r) * (b i - offSum)) % r + offSum % r) % r := by
          rw [mul_emod_left]
    _ = (((1 % r) * (b i - offSum)) % r + offSum % r) % r := by rw [hunit]
    _ = ((b i - offSum) % r + offSum % r) % r := by
          rw [mul_emod_left, Int.one_mul]
    _ = ((b i - offSum) + offSum) % r := (Int.add_emod ..).symm
    _ = b i % r := by
          have hb : (b i - offSum) + offSum = b i := by omega
          rw [hb]

/-- Uniqueness of the solution `u` to `L u ≡ b (mod r)`: any `u` satisfying `L u ≡ b (mod r)`
    must satisfy `u i % r = (L⁻¹ b) i % r` for every `i`! -/
theorem unique_solve {k : Nat} {r : Int} (T : TopoTriangular k r) (b u : Fin k → Int)
    (hu : ∀ i : Fin k, finSumInt (fun j : Fin k => T.L i j * u j) % r = b i % r) :
    ∀ i : Fin k, u i % r = T.invMul b i % r := by
  have hstr : ∀ (bound : Nat) (i : Fin k), T.ts i < bound → u i % r = T.invMul b i % r := by
    intro bound
    induction bound with
    | zero => intro _ h; exact absurd h (Nat.not_lt_zero _)
    | succ bound ih =>
      intro i hi
      have heq := hu i
      rw [finSumInt_split _ i] at heq
      let offSum := finSumInt (fun j : Fin k =>
        if hlt : T.ts j < T.ts i then T.L i j * solveAux T b (T.ts i) j hlt else 0)
      have hoff : finSumInt (fun j : Fin k => if j = i then 0 else T.L i j * u j) % r = offSum % r := by
        apply finSumInt_mod_congr
        intro j
        by_cases hji : j = i
        · subst hji; simp [Nat.lt_irrefl]
        · simp only [hji, ↓reduceIte]
          by_cases hlt : T.ts j < T.ts i
          · simp only [hlt, ↓reduceDIte]
            have huj := ih j (by omega)
            have hir := solveAux_irrel T b (T.ts j + 1) (T.ts i) j (Nat.lt_succ_self _) hlt
            rw [Int.mul_emod, huj]
            change (T.L i j % r * (solveAux T b (T.ts j + 1) j (Nat.lt_succ_self _) % r)) % r = _
            rw [hir, ← Int.mul_emod]
          · simp only [hlt, ↓reduceDIte]
            have hzero : T.L i j % r = 0 := by
              apply Classical.byContradiction
              intro hnz
              rcases T.topo_lower i j hnz with hje | hts
              · exact hji hje
              · exact hlt hts
            rw [Int.mul_emod, hzero, Int.zero_mul, Int.zero_emod]
      -- From `(L i i * u i + offSum) % r = b i % r`, multiply by `diagInv i`
      have hlin : (T.L i i * u i) % r = (b i - offSum) % r := by
        have h1 : ((T.L i i * u i) % r + offSum % r) % r = b i % r := by
          rw [← hoff, ← Int.add_emod]; exact heq
        have hd : r ∣ (T.L i i * u i + offSum - b i) := by
          apply Int.dvd_of_emod_eq_zero
          rw [Int.sub_emod, Int.add_emod, h1, Int.sub_self, Int.zero_emod]
        rcases hd with ⟨q, hq⟩
        have hre : T.L i i * u i = (b i - offSum) + r * q := by grind
        rw [hre, Int.add_mul_emod_self_left]
      have hunit := T.diag_unit i
      change u i % r = ((T.diagInv i * (b i - offSum)) % r) % r
      rw [Int.emod_emod]
      calc
        u i % r = ((1 % r) * u i) % r := by
            rw [mul_emod_left, Int.one_mul]
        _ = (((T.L i i * T.diagInv i) % r) * u i) % r := by rw [hunit]
        _ = (T.diagInv i * (T.L i i * u i)) % r := by
            rw [mul_emod_left]
            have hre : T.L i i * T.diagInv i * u i = T.diagInv i * (T.L i i * u i) := by grind
            rw [hre]
        _ = (T.diagInv i * ((T.L i i * u i) % r)) % r := by
            rw [mul_emod_right]
        _ = (T.diagInv i * ((b i - offSum) % r)) % r := by rw [hlin]
        _ = (T.diagInv i * (b i - offSum)) % r := by
            rw [mul_emod_right]
  exact fun i => hstr (T.ts i + 1) i (Nat.lt_succ_self _)

/-- **Schur-Complement Kernel Bijection Theorem (Algorithm 3 Step 7 & v86 `RANK-BRIDGE.md` §1):**
    For any block system `[L B; E M_live]` modulo `r` where `L` is timestamp-ordered triangular
    (`TopoTriangular k r`), define the Schur-complement operator:
      `(M_prod v) l := (M_live v) l - E_l · (L⁻¹ (B v))`.
    Then `(u, v) ↦ v` and `v ↦ (-L⁻¹(B v), v)` form an **EXACT BIJECTION** modulo `r` between:
      `ker_{Z/rZ}([L B; E M_live])`  and  `ker_{Z/rZ}(M_prod)`! -/
theorem schur_complement_kernel_bijection {k m n : Nat} {r : Int}
    (T : TopoTriangular k r)
    (B : Fin k → Fin n → Int)
    (E : Fin m → Fin k → Int)
    (M_live : Fin m → Fin n → Int) :
    let Bv (v : Fin n → Int) : Fin k → Int := fun i => finSumInt (fun j => B i j * v j)
    let negBv (v : Fin n → Int) : Fin k → Int := fun i => -Bv v i
    let schurRow (v : Fin n → Int) (l : Fin m) : Int :=
      finSumInt (fun j => M_live l j * v j) + finSumInt (fun i => E l i * T.invMul (negBv v) i)
    let inFullKer (u : Fin k → Int) (v : Fin n → Int) : Prop :=
      (∀ i, (finSumInt (fun j => T.L i j * u j) + Bv v i) % r = 0) ∧
      (∀ l, (finSumInt (fun i => E l i * u i) + finSumInt (fun j => M_live l j * v j)) % r = 0)
    let inSchurKer (v : Fin n → Int) : Prop :=
      ∀ l, schurRow v l % r = 0
    (∀ u v, inFullKer u v → inSchurKer v ∧ ∀ i, u i % r = T.invMul (negBv v) i % r) ∧
    (∀ v, inSchurKer v → inFullKer (T.invMul (negBv v)) v) := by
  intro Bv negBv schurRow inFullKer inSchurKer
  constructor
  · intro u v ⟨htop, hbot⟩
    have hLu : ∀ i, finSumInt (fun j => T.L i j * u j) % r = negBv v i % r := by
      intro i
      rcases Int.dvd_of_emod_eq_zero (htop i) with ⟨q, hq⟩
      have hre : finSumInt (fun j => T.L i j * u j) = negBv v i + r * q := by
        show _ = -Bv v i + r * q; grind
      rw [hre, Int.add_mul_emod_self_left]
    have hu_eq : ∀ i, u i % r = T.invMul (negBv v) i % r := T.unique_solve (negBv v) u hLu
    refine ⟨fun l => ?_, hu_eq⟩
    have hE_eq : finSumInt (fun i => E l i * T.invMul (negBv v) i) % r =
        finSumInt (fun i => E l i * u i) % r := by
      apply finSumInt_mod_congr; intro i
      rw [Int.mul_emod, ← hu_eq i, ← Int.mul_emod]
    change (finSumInt (fun j => M_live l j * v j) +
            finSumInt (fun i => E l i * T.invMul (negBv v) i)) % r = 0
    rw [Int.add_emod, hE_eq, ← Int.add_emod, Int.add_comm]
    exact hbot l
  · intro v hv
    refine ⟨fun i => ?_, fun l => ?_⟩
    · rw [Int.add_emod, T.mul_invMul (negBv v) i, ← Int.add_emod]
      show (-Bv v i + Bv v i) % r = 0
      have h0 : -Bv v i + Bv v i = 0 := by omega
      rw [h0, Int.zero_emod]
    · rw [Int.add_comm]
      exact hv l

/-- **Full-Column-Rank Equivalence Corollary (Botrel Theorem 12 / v86 `RANK-BRIDGE.md §1`):**
    The full block system `[L B; E M_live]` has trivial kernel modulo `r` **if and only if**
    the Schur complement `M_prod = M_live - E L⁻¹ B` has trivial kernel modulo `r`! -/
theorem schur_complement_trivial_kernel_iff {k m n : Nat} {r : Int}
    (T : TopoTriangular k r)
    (B : Fin k → Fin n → Int)
    (E : Fin m → Fin k → Int)
    (M_live : Fin m → Fin n → Int) :
    let Bv (v : Fin n → Int) : Fin k → Int := fun i => finSumInt (fun j => B i j * v j)
    let negBv (v : Fin n → Int) : Fin k → Int := fun i => -Bv v i
    let schurRow (v : Fin n → Int) (l : Fin m) : Int :=
      finSumInt (fun j => M_live l j * v j) + finSumInt (fun i => E l i * T.invMul (negBv v) i)
    let inFullKer (u : Fin k → Int) (v : Fin n → Int) : Prop :=
      (∀ i, (finSumInt (fun j => T.L i j * u j) + Bv v i) % r = 0) ∧
      (∀ l, (finSumInt (fun i => E l i * u i) + finSumInt (fun j => M_live l j * v j)) % r = 0)
    let inSchurKer (v : Fin n → Int) : Prop :=
      ∀ l, schurRow v l % r = 0
    (∀ u v, inFullKer u v → (∀ i, u i % r = 0) ∧ (∀ j, v j % r = 0)) ↔
    (∀ v, inSchurKer v → ∀ j, v j % r = 0) := by
  intro Bv negBv schurRow inFullKer inSchurKer
  have hbij := schur_complement_kernel_bijection T B E M_live
  constructor
  · intro hfull v hv
    exact (hfull (T.invMul (negBv v)) v (hbij.2 v hv)).2
  · intro hschur u v huv
    rcases hbij.1 u v huv with ⟨hv_ker, hu_eq⟩
    have hv0 : ∀ j, v j % r = 0 := hschur v hv_ker
    refine ⟨fun i => ?_, hv0⟩
    rw [hu_eq i]
    have hzero_b : ∀ t : Fin k, finSumInt (fun j => T.L t j * (0 : Int)) % r = negBv v t % r := by
      intro t
      have hL0 : finSumInt (fun j => T.L t j * (0 : Int)) = 0 := by
        have hext : (fun j => T.L t j * (0 : Int)) = (fun _ => (0 : Int)) := by
          funext j; exact Int.mul_zero _
        rw [hext, finSumInt_zero]
      have hBv0 : Bv v t % r = 0 := by
        dsimp only [Bv]
        have hcongr : finSumInt (fun j => B t j * v j) % r = finSumInt (fun _ : Fin n => (0 : Int)) % r := by
          apply finSumInt_mod_congr; intro j
          rw [Int.mul_emod, hv0 j, Int.mul_zero, Int.zero_emod]
        rw [hcongr, finSumInt_zero, Int.zero_emod]
      have hneg0 : negBv v t % r = 0 := by
        dsimp only [negBv]
        rcases Int.dvd_of_emod_eq_zero hBv0 with ⟨q, hq⟩
        have hre : -Bv v t = 0 + r * (-q) := by grind
        rw [hre, Int.add_mul_emod_self_left, Int.zero_emod]
      rw [hL0, Int.zero_emod, hneg0]
    have h0 := T.unique_solve (negBv v) (fun _ => 0) hzero_b i
    rw [Int.zero_emod] at h0
    exact h0.symm

end TopoTriangular

end H3Lean.FilteringCore
