-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Control.Lawful
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

@[expose] public section

/-!
# Cleared numerators at distinct labels

Cells `ι` carry labels `a : ι → F`. A **multiplicity** `m : ι → ℕ` names the rational function
`1 / Π_x (X + a x)^(m x)`. Against a common denominator `denom a k = Π_x (X + a x)^(k x)` (`m ≤ k`) it is
`cof a k m / denom a k`, the **cofactor** `cof a k m = Π_x (X + a x)^(k x − m x)` a polynomial.

At the root `−a x₀` of a label's factor (labels injective) the cofactor and its derivative read the pole's order at
`x₀` (`eval_cof_of_lt`, `eval_cof_of_eq`, `eval_derivative_cof_of_succ`, `eval_derivative_cof_of_add_two_le`):
with `k x₀ = 2`, the value sees only the double poles at `x₀`, the derivative only the simple ones, each with the
nonzero coefficient `rest a k m x₀ (-a x₀)`. These are the residue equations of `docs/membership.md` §5 at order
2 and 1.
-/

-- Would need more than three `omit … in` (unused: `[Fintype ι]`, `[DecidableEq ι]`).
set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Membership.F1

section Cleared

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The common denominator `Π_x (X + a x)^(k x)`. -/
noncomputable def denom (a : ι → F) (k : ι → ℕ) : F[X] := ∏ x, (X + C (a x)) ^ k x

/-- The cofactor `Π_x (X + a x)^(k x − m x)`: `1 / Π (X + a)^m = cof a k m / denom a k` when `m ≤ k`. -/
noncomputable def cof (a : ι → F) (k m : ι → ℕ) : F[X] := ∏ x, (X + C (a x)) ^ (k x - m x)

theorem cof_mul_denom (a : ι → F) {k m : ι → ℕ} (hm : ∀ x, m x ≤ k x) :
    cof a k m * denom a m = denom a k := by
  unfold cof denom
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  rw [← pow_add, Nat.sub_add_cancel (hm x)]

/-- Raising the common denominator multiplies every cofactor by the same polynomial. -/
theorem cof_mono (a : ι → F) {k k' m : ι → ℕ} (hm : ∀ x, m x ≤ k x) (hk : ∀ x, k x ≤ k' x) :
    cof a k' m = cof a k m * cof a k' k := by
  unfold cof
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  rw [← pow_add]
  congr 1
  have := hm x
  have := hk x
  omega

theorem eval_denom_ne_zero {a : ι → F} (k : ι → ℕ) {α : F} (hα : ∀ x, α + a x ≠ 0) :
    (denom a k).eval α ≠ 0 := by
  unfold denom
  rw [eval_prod]
  exact prod_ne_zero_iff.mpr fun x _ => by
    rw [eval_pow]
    exact pow_ne_zero _ (by simpa using hα x)

/-- Where no label is a root, the cofactor is the common denominator over the term's. -/
theorem eval_cof (a : ι → F) {k m : ι → ℕ} (hm : ∀ x, m x ≤ k x) {α : F} (hα : ∀ x, α + a x ≠ 0) :
    (cof a k m).eval α = (denom a k).eval α * ((denom a m).eval α)⁻¹ := by
  have h := congrArg (eval α) (cof_mul_denom a hm)
  rw [eval_mul] at h
  rw [← h, mul_assoc, mul_inv_cancel₀ (eval_denom_ne_zero m hα), mul_one]

/-- The cofactor's degree is at most `∑ x, k x`. -/
theorem natDegree_cof_le (a : ι → F) (k m : ι → ℕ) : (cof a k m).natDegree ≤ ∑ x, k x := by
  unfold cof
  refine (natDegree_prod_le _ _).trans (sum_le_sum fun x _ => ?_)
  refine natDegree_pow_le.trans ?_
  rw [natDegree_X_add_C, mul_one]
  omega

/-- The multiplicity of a simple pole at `x`. -/
def single (x : ι) : ι → ℕ := fun y => if y = x then 1 else 0

/-- The denominator of a single simple pole at `x` is `X + a x`. -/
theorem denom_single (a : ι → F) (x : ι) : denom a (single x) = X + C (a x) := by
  unfold denom single
  rw [prod_eq_single x (fun y _ hy => by simp [hy]) (fun h => absurd (mem_univ x) h)]
  simp

theorem prod_pow_boole_mem {M : Type*} [CommMonoid M] (s : Finset ι) (f : ι → M) :
    ∏ x, f x ^ (if x ∈ s then 1 else 0) = ∏ x ∈ s, f x := by
  rw [← prod_subset (subset_univ s) (fun x _ hx => by simp [hx])]
  exact prod_congr rfl fun x hx => by simp [hx]

/-- **The multiplicity of a term that owns the edges `c → σ c` of its cells `s`**: at `x`, one for the edge out
of `x` and one for the edge into `x`. -/
def mu {τ : Type*} (σ : Equiv.Perm ι) (own : τ → Finset ι) (t : τ) (x : ι) : ℕ :=
  (if x ∈ own t then 1 else 0) + (if σ.symm x ∈ own t then 1 else 0)

/-- A term's pole order at a label is at most `2`. -/
theorem mu_le_two {τ : Type*} (σ : Equiv.Perm ι) (own : τ → Finset ι) (t : τ) (x : ι) :
    mu σ own t x ≤ 2 := by
  unfold mu; split_ifs <;> omega

/-- A term's denominator is the product over its owned edges of both ends' factors. -/
theorem denom_mu {τ : Type*} (a : ι → F) (σ : Equiv.Perm ι) (own : τ → Finset ι) (t : τ) :
    denom a (mu σ own t) = ∏ c ∈ own t, ((X + C (a c)) * (X + C (a (σ c)))) := by
  unfold denom mu
  simp only [pow_add]
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow_boole_mem]
  congr 1
  rw [← Equiv.prod_comp σ]
  simp only [Equiv.symm_apply_apply]
  exact prod_pow_boole_mem (own t) fun c => X + C (a (σ c))

end Cleared

section Residues

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cofactor without the factor at `x₀`. -/
noncomputable def rest (a : ι → F) (k m : ι → ℕ) (x₀ : ι) : F[X] :=
  ∏ x ∈ univ.erase x₀, (X + C (a x)) ^ (k x - m x)

theorem cof_eq_mul_rest (a : ι → F) (k m : ι → ℕ) (x₀ : ι) :
    cof a k m = (X + C (a x₀)) ^ (k x₀ - m x₀) * rest a k m x₀ :=
  (mul_prod_erase _ _ (mem_univ x₀)).symm

/-- **The residue's coefficient is nonzero**: the labels are distinct. -/
theorem eval_rest_ne_zero {a : ι → F} (ha : Function.Injective a) (k m : ι → ℕ) (x₀ : ι) :
    (rest a k m x₀).eval (-a x₀) ≠ 0 := by
  unfold rest
  rw [eval_prod]
  refine prod_ne_zero_iff.mpr fun x hx => ?_
  rw [eval_pow]
  refine pow_ne_zero _ ?_
  simp only [eval_add, eval_X, eval_C]
  intro h
  exact (mem_erase.mp hx).1 (ha (neg_add_eq_zero.mp h)).symm

theorem eval_lin_self (b : F) : (X + C b).eval (-b) = 0 := by
  simp

/-- Below the full order at `x₀`, the cofactor vanishes at `−a x₀`. -/
theorem eval_cof_of_lt (a : ι → F) {k m : ι → ℕ} {x₀ : ι} (hm : m x₀ < k x₀) :
    (cof a k m).eval (-a x₀) = 0 := by
  rw [cof_eq_mul_rest a k m x₀, eval_mul, eval_pow, eval_lin_self, zero_pow (by omega), zero_mul]

/-- At the full order at `x₀`, the cofactor at `−a x₀` is the residue's coefficient. -/
theorem eval_cof_of_eq (a : ι → F) {k m : ι → ℕ} {x₀ : ι} (hm : m x₀ = k x₀) :
    (cof a k m).eval (-a x₀) = (rest a k m x₀).eval (-a x₀) := by
  rw [cof_eq_mul_rest a k m x₀, hm, Nat.sub_self, pow_zero, one_mul]

/-- One below the full order, the cofactor's derivative at `−a x₀` is the residue's coefficient. -/
theorem eval_derivative_cof_of_succ (a : ι → F) {k m : ι → ℕ} {x₀ : ι} (hm : k x₀ = m x₀ + 1) :
    (derivative (cof a k m)).eval (-a x₀) = (rest a k m x₀).eval (-a x₀) := by
  rw [cof_eq_mul_rest a k m x₀, show k x₀ - m x₀ = 1 by omega, pow_one, derivative_mul,
    derivative_X_add_C, eval_add, eval_mul, eval_mul, eval_lin_self, eval_one, one_mul, zero_mul, add_zero]

/-- Two or more below the full order, the cofactor's derivative vanishes at `−a x₀`. -/
theorem eval_derivative_cof_of_add_two_le (a : ι → F) {k m : ι → ℕ} {x₀ : ι} (hm : m x₀ + 2 ≤ k x₀) :
    (derivative (cof a k m)).eval (-a x₀) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, k x₀ - m x₀ = j + 2 := ⟨k x₀ - m x₀ - 2, by omega⟩
  rw [cof_eq_mul_rest a k m x₀, hj, derivative_mul, derivative_pow]
  simp [pow_succ]

end Residues

end Membership.F1

end
