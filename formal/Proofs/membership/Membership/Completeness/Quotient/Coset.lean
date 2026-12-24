-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.Completeness.Quotient.Novel
public import Spec.Membership.Prover
public import Base.Ntt.Novel

/-!
# The transforms as novel-basis polynomials, and the quotient's coset

* `nov_eval_K`, `nov_eval_ofK`: `nov 0 m f` at `x` (or `ofK x`) is `Σ_j X_j(x) f_j`; so `values m o c` holds
  `nov 0 m c` at the points `o + B(p)` (`values_getD_nov_K`, `values_getD_nov_E`), and `coefficients m o v`
  interpolates `v` there (`nov_coefficients_K`, `nov_coefficients_E`);
* `values_pad_K`, `values_pad_E`: on the quotient's coset `β₂₄ + B(i)` the prover's values of `2^23` coefficients
  padded to `2^24` are the `23`-digit polynomial's;
* `coset_ext24`: polynomials over `E` of degree below `2^24` agreeing on the coset are equal; `w₂₃` does not vanish
  there (`w23_coset_ne`), `w₂₄` is `1` there (`w24_coset`);
* `top_eq_sum`: the top coefficient of `2^m` coefficients is the sum of their polynomial over `span(β₀ … β_{m−1})`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Polynomial QuotientSecurity

namespace Membership.Completeness.Honest

open Base.Novel

open LeanVM.Parameters Spec.Membership
open Membership.Completeness.Novel Base.Novel
open Base.Ntt (cubeIdx)

/-! ## `ofK` -/

/-- `ofK` is the algebra map from `K` to `E`. -/
theorem ofK_eq (a : K) : ofK a = algebraMap K E a := rfl

/-- `ofK` commutes with finite sums. -/
theorem ofK_sum {ι : Type*} (s : Finset ι) (f : ι → K) : ofK (∑ i ∈ s, f i) = ∑ i ∈ s, ofK (f i) :=
  map_sum (algebraMap K E) f s

/-! ## The polynomials at points -/

/-- `getD` past the end of an array is the default. -/
theorem getD_ge {A : Type} (a : Array A) (d : A) {j : ℕ} (h : a.size ≤ j) : a.getD j d = d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]
  rfl

/-- `coefficients 23 0` over `K` interpolates at `B(p)`. -/
theorem coefficients_eval_K (v : Array K) (hv : v.size = 2 ^ 23) {p : ℕ} (hp : p < 2 ^ 23) :
    (nov 0 23 fun j => (coefficients 23 0 v).getD j 0).eval (point p) = v.getD p 0 := by
  have h := nov_coefficients_K (m := 23) (by decide) 0 v hv hp
  rwa [zero_add] at h

/-- `coefficients k 0` of the values `f j`, `k = 23`, at `B(p)`, over `E`. -/
theorem ofFn_coefficients_E (k : ℕ) (hk : k = 23) (f : ℕ → E) {p : ℕ} (hp : p < 2 ^ 23) :
    (nov 0 23 fun j => (coefficients k 0 (Array.ofFn (n := 2 ^ k) fun j ↦ f j.val)).getD j 0).eval
      (ofK (point p)) = f p := by
  subst hk
  have h := nov_coefficients_E (m := 23) (by decide) 0 _ (Array.size_ofFn (f := fun j : Fin (2 ^ 23) ↦ f j.val)) hp
  rw [zero_add, getD_ofFn _ hp] at h
  exact h

/-! ## The quotient's coset `β₂₄ + span(β₀ … β₂₃)` -/

/-- The coset's point `i`. -/
def xc (i : ℕ) : K := cosetOffset 24 + point i

/-- Flipping the low bit keeps an index below `2^n`, for `n ≥ 1`. -/
theorem xor_one_lt {i n : ℕ} (hi : i < 2 ^ n) (hn : 1 ≤ n) : i ^^^ 1 < 2 ^ n :=
  Nat.xor_lt_two_pow hi (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn))

/-- **Polynomials of degree below `2^24` agreeing on the coset are equal.** -/
theorem coset_ext24 {p q : E[X]} (hp : p.natDegree < 2 ^ 24) (hq : q.natDegree < 2 ^ 24)
    (h : ∀ i < 2 ^ 24, p.eval (ofK (xc i)) = q.eval (ofK (xc i))) : p = q := by
  rw [← sub_eq_zero]
  have hinj : Function.Injective (fun i : Fin (2 ^ 24) => (ofK (xc i) : E)) := fun a b hab => by
    have h1 : cosetOffset 24 + point a = cosetOffset 24 + point b := ofK_injective hab
    exact Fin.ext (Membership.F0.point_injOn a.2 b.2 (add_left_cancel h1))
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p - q) hinj (fun i => ?_) ?_
  · rw [Polynomial.eval_sub, h i i.2, sub_self]
  · rw [Fintype.card_fin]
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hp hq)

theorem iterate_coset {k i : ℕ} (hk : k ≤ 24) (hi : i < 2 ^ 24) :
    QuotientSecurity.sq^[k] (xc i) = betaAt (24 - k) + point (i / 2 ^ k) := by
  unfold xc cosetOffset
  rw [sq_iterate_add, ← Base.Ntt.S_eq_sq,
    Base.Ntt.iterate_betaAt (Base.Ntt.cantorUpTo (N := 25) (by decide)) (by norm_num),
    ite_eq_left hk, Base.Ntt.iterate_point (Base.Ntt.cantorUpTo (N := 24) (by decide))
      (by decide) hi hk]

/-- **`w₂₃` does not vanish on the coset.** -/
theorem w23_coset_ne {i : ℕ} (hi : i < 2 ^ 24) : QuotientSecurity.sq^[23] (xc i) ≠ 0 := by
  rw [iterate_coset (by norm_num) hi]
  have hq : i / 2 ^ 23 < 2 ^ 1 := by omega
  have e := Membership.F0.point_add_two_pow (k := 1) (by decide) hq
  intro h0
  have h1 : point (i / 2 ^ 23 + 2 ^ 1) = point 0 := by
    rw [e, Base.Ntt.point_zero, add_comm]
    exact h0
  have := Membership.F0.point_injOn (by omega) (by norm_num) h1
  omega

/-- **`w₂₄` is `1` on the coset.** -/
theorem w24_coset {i : ℕ} (hi : i < 2 ^ 24) : QuotientSecurity.sq^[24] (xc i) = 1 := by
  rw [iterate_coset le_rfl hi, Nat.div_eq_of_lt hi, Base.Ntt.point_zero, add_zero]
  exact Base.Ntt.cB.zero

/-- `digitPoly 24` is `1` on the quotient's coset. -/
theorem digit24_coset {i : ℕ} (hi : i < 2 ^ 24) : (digitPoly 24 : E[X]).eval (ofK (xc i)) = 1 := by
  rw [digitPoly_eval, ← ofK_sq_iterate, w24_coset hi, ofK_one]

/-- Flipping the low bit of a coset index adds `1` to the point. -/
theorem xc_xor_one (i : ℕ) : xc (i ^^^ 1) = xc i + 1 := by
  unfold xc; rw [point_xor_one, add_assoc]

/-! ## The coset values -/

/-- Padding an array to `N` entries leaves its `getD` below `N` unchanged. -/
theorem padTo_getD_K (a : Array K) {N j : ℕ} (hj : j < N) : (padTo a N).getD j 0 = a.getD j 0 := by
  unfold padTo
  rw [getD_ofFn _ hj]

theorem padTo_getD_E (a : Array E) {N j : ℕ} (hj : j < N) : (padTo a N).getD j 0 = a.getD j 0 := by
  unfold padTo
  rw [getD_ofFn _ hj]

/-- **The coset values of `2^23` coefficients over `K`**, padded to `2^24`. -/
theorem values_pad_K (a : Array K) (ha : a.size = 2 ^ 23) {N : ℕ} (hN : N = 2 ^ 24) {i : ℕ} (hi : i < 2 ^ 24) :
    (values 24 (cosetOffset 24) (padTo a N)).getD i 0 = (nov 0 23 fun j => a.getD j 0).eval (xc i) := by
  subst hN
  rw [values_getD_nov_K (m := 24) (by decide) (cosetOffset 24) (padTo a (2 ^ 24)) (by simp [padTo]) hi,
    nov_congr 0 24 (g := fun j => a.getD j 0) fun j hj => padTo_getD_K a hj]
  rw [show (24 : ℕ) = 23 + 1 from rfl,
    nov_extend 23 (fun j => a.getD j 0) (fun j hj => getD_ge a 0 (by omega)) 1]
  rfl

/-- **The coset values of `2^23` coefficients over `E`**, padded to `2^24`. -/
theorem values_pad_E (a : Array E) (ha : a.size = 2 ^ 23) {N : ℕ} (hN : N = 2 ^ 24) {i : ℕ} (hi : i < 2 ^ 24) :
    (values 24 (cosetOffset 24) (padTo a N)).getD i 0 = (nov 0 23 fun j => a.getD j 0).eval (ofK (xc i)) := by
  subst hN
  rw [values_getD_nov_E (m := 24) (by decide) (cosetOffset 24) (padTo a (2 ^ 24)) (by simp [padTo]) hi,
    nov_congr 0 24 (g := fun j => a.getD j 0) fun j hj => padTo_getD_E a hj]
  rw [show (24 : ℕ) = 23 + 1 from rfl,
    nov_extend 23 (fun j => a.getD j 0) (fun j hj => getD_ge a 0 (by omega)) 1]
  rfl

/-! ## The top coefficient -/

/-- **The statement's basis in `E`.** -/
noncomputable def BE : CantorBasis E basisSize where
  β k := ofK (betaAt k)
  zero := by
    show ofK (betaAt 0) = 1
    rw [show betaAt 0 = 1 from Base.Ntt.cB.zero, ofK_one]
  succ k hk := by
    show QuotientSecurity.sq (ofK (betaAt (k + 1))) = ofK (betaAt k)
    rw [← ofK_sq]
    exact congrArg ofK (Base.Ntt.cB.succ k hk)

theorem BE_point {m : ℕ} (x : Fin m → Bool) : BE.point x = ofK (Base.Ntt.cB.point x) := by
  unfold CantorBasis.point
  rw [ofK_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · exact ofK_zero.symm

theorem cubeIdx_ones (m : ℕ) : cubeIdx (fun _ : Fin m => true) = 2 ^ m - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < m
  · have h := Base.Ntt.testBit_cubeIdx (fun _ : Fin m => true) ⟨i, hi⟩
    simp only at h
    rw [h]
    simp [hi]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Base.Ntt.cubeIdx_lt _)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)))]
    simp [hi]

/-- **The top coefficient of `2^m` coefficients is the sum of their polynomial over the cube.** -/
theorem top_eq_sum {m : ℕ} (hm : m ≤ basisSize) (a : Array E) :
    a.getD (2 ^ m - 1) 0 = ∑ x : Fin m → Bool, (nov 0 m fun j => a.getD j 0).eval (BE.point x) := by
  rw [← tablePoly_getD a]
  simp_rw [tablePoly_eval]
  rw [BE.sum_cells hm, mle_ones]
  exact congrArg (fun j => a.getD j 0) (cubeIdx_ones m).symm

/-- The cube's points are `T'`'s. -/
theorem sum_T'_eq_cube (w : Membership.F1.Wiring Membership.F0.R') (q : E[X]) :
    ∑ y ∈ (Membership.Claims.params w).T', q.eval (algebraMap K E y) =
      ∑ x : Fin 23 → Bool, q.eval (BE.point x) := by
  rw [Membership.Claims.T'_eq_image, sum_image fun a _ b _ h => Membership.Claims.point_inj23 h]
  exact Finset.sum_congr rfl fun x _ => by rw [BE_point, ← ofK_eq]

end Membership.Completeness.Honest

/-! ## Axioms -/

/-- info: 'Membership.Completeness.Honest.coset_ext24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Honest.coset_ext24

/-- info: 'Membership.Completeness.Honest.top_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Honest.top_eq_sum

/-- info: 'Membership.Completeness.Honest.values_pad_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Honest.values_pad_E

end
