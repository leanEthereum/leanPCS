-- New here: the heap read at a block's point (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Reads

/-!
# The heap at a block's point

A heap block of `2^r` leaves at an aligned position `o` (`2^r ∣ o`, `o + 2^r ≤ 2^h`): the verifier reads the heap
at the point `mixed` whose first `r` coordinates are `t`'s digits shifted by `ω_o`'s and the others `ω_o`'s
(`heapBlockStepE`). **`novelE_mixed`**: the heap's novel basis there is the block's polynomial `R_b` at `t`, `R_b`
the polynomial of degree below `2^r` taking the block's leaves at `ω_0 … ω_(2^r − 1)` (`coefficientsE r 0` of the
block). Both sides are polynomials in `t` of degree below `2^r` (`mixedPoly`) taking the leaves at `ω_i`: at
`t = ω_i` the point is `ω_(o + i)`'s digits.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset Polynomial

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Core.AtT Pi1.Complete.Core.Quot
open Membership.Completeness.Novel (nov nov_congr natDegree_nov_lt)

/-- The block's point at `t`'s digits `w` (`heapBlockStepE`'s `mixed`). -/
def mixedAt (h r o : Nat) (w : List E) : List E :=
  (List.range h).map fun l ↦
    let constant := pointE (o >>> l)
    if l < r then w[l]! + constant else constant

/-- The heap's novel basis at the block's point, as a polynomial in `t`. -/
noncomputable def mixedPoly (h r o : Nat) (c : Nat → E) : E[X] :=
  ∑ j ∈ range (2 ^ h), C (c j) * ∏ l ∈ range h,
    (if j.testBit l then (if l < r then QuotientSecurity.digitPoly l + C (pointE (o >>> l)) else
      C (pointE (o >>> l))) else 1)

theorem sum_two_pow_range' (m : ℕ) : ∑ l ∈ range m, 2 ^ l + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, pow_succ]; omega

theorem natDegree_mixedPoly (h r o : Nat) (hr : r ≤ h) (c : Nat → E) : (mixedPoly h r o c).natDegree < 2 ^ r := by
  have hterm : ∀ j, (C (c j) * ∏ l ∈ range h,
      (if j.testBit l then (if l < r then QuotientSecurity.digitPoly l + C (pointE (o >>> l)) else
        C (pointE (o >>> l))) else 1) : E[X]).natDegree ≤ ∑ l ∈ range r, 2 ^ l := by
    intro j
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    have hsplit : ∑ l ∈ range h, (if j.testBit l then (if l < r then QuotientSecurity.digitPoly l +
        C (pointE (o >>> l)) else C (pointE (o >>> l))) else (1 : E[X])).natDegree ≤
        ∑ l ∈ range h, (if l < r then 2 ^ l else 0) := by
      refine sum_le_sum fun l _ ↦ ?_
      split_ifs with h1 h2 h2
      · exact (natDegree_add_le _ _).trans (max_le (QuotientSecurity.natDegree_digitPoly_le l) (by simp))
      · simp
      · simp
      · simp
    refine hsplit.trans (le_of_eq ?_)
    rw [← Finset.sum_range_add_sum_Ico _ hr]
    have h0 : ∑ l ∈ Ico r h, (if l < r then 2 ^ l else 0) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by rw [ite_eq_right (by have := (Finset.mem_Ico.mp hl).1; omega)]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun l hl ↦ by rw [ite_eq_left (Finset.mem_range.mp hl)]
  have := sum_two_pow_range' r
  exact lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun j _ ↦ hterm j) (by omega)

/-- `mixedPoly` at `t` is the novel basis at the block's point of `t`'s digits. -/
theorem eval_mixedPoly (h r o : Nat) (c : Nat → E) (t : E) {w : List E}
    (hw : ∀ l < r, w[l]! = QuotientSecurity.sq^[l] t) :
    (mixedPoly h r o c).eval t = novelE h c (mixedAt h r o w) := by
  unfold mixedPoly novelE
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.mp hl
  have hget : (mixedAt h r o w).getD l 0 = if l < r then w[l]! + pointE (o >>> l) else pointE (o >>> l) := by
    simp [mixedAt, List.getD_eq_getElem?_getD, hl']
  rw [hget]
  split_ifs with h1 h2
  · rw [Polynomial.eval_add, QuotientSecurity.digitPoly_eval, Polynomial.eval_C, hw l h2]
  · rw [Polynomial.eval_C]
  · rw [Polynomial.eval_one]

/-- `(o + i) >>> l` splits when `o` is aligned to `2^r` and `i < 2^r`. -/
theorem shift_add_low {o i r l : Nat} (ho : 2 ^ r ∣ o) (hl : l < r) :
    (o + i) >>> l = (o >>> l) + (i >>> l) := by
  simp only [Nat.shiftRight_eq_div_pow]
  exact Nat.add_div_of_dvd_right (dvd_trans (Nat.pow_dvd_pow 2 hl.le) ho)

theorem shift_add_high {o i r l : Nat} (ho : 2 ^ r ∣ o) (hi : i < 2 ^ r) (hl : r ≤ l) :
    (o + i) >>> l = o >>> l := by
  simp only [Nat.shiftRight_eq_div_pow]
  have h1 : 2 ^ l = 2 ^ r * 2 ^ (l - r) := by rw [← pow_add]; congr 1; omega
  rw [h1, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_div_of_dvd_right ho, Nat.div_eq_of_lt hi,
    add_zero]

/-- The verifier's `ω_n` is the transform's. -/
theorem pointE_eq {n : Nat} (hn : n < 2 ^ 32) : pointE n = ofK (Spec.Membership.point n) := by
  rw [pointE, Pi1.Stack.point_eq_membership hn]

/-- **The block's point at `ω_i`** is `ω_(o + i)`'s digits. -/
theorem mixed_at_point {h r o i : Nat} (hh : h ≤ 32) (ho : 2 ^ r ∣ o)
    (hoh : o + 2 ^ r ≤ 2 ^ h) (hi : i < 2 ^ r) (l : Nat) (hl : l < h) :
    (if l < r then QuotientSecurity.sq^[l] (ofK (Spec.Membership.point i)) + pointE (o >>> l)
      else pointE (o >>> l)) = QuotientSecurity.sq^[l] (ofK (Spec.Membership.point (o + i))) := by
  have hpow : 2 ^ h ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hh
  have hB : (32 : Nat) ≤ Spec.Membership.basisSize := by decide
  have hpowB : 2 ^ 32 ≤ 2 ^ Spec.Membership.basisSize := Nat.pow_le_pow_right (by norm_num) hB
  have hsq : ∀ n, n < 2 ^ 32 → QuotientSecurity.sq^[l] (ofK (Spec.Membership.point n)) =
      ofK (Spec.Membership.point (n >>> l)) := fun n hn ↦ by
    rw [← QuotientSecurity.digitPoly_eval, digitPoly_eval_ofK, iterate_pointK (by omega) (by omega)]
  have hshift : ∀ n, n < 2 ^ 32 → n >>> l < 2 ^ 32 := fun n hn ↦
    lt_of_le_of_lt (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _) hn
  rw [hsq (o + i) (by omega), pointE_eq (hshift o (by omega))]
  split_ifs with h1
  · rw [hsq i (by omega), shift_add_low ho h1]
    have hdiv : 2 ^ (r - l) ∣ o >>> l := by
      obtain ⟨q, rfl⟩ := ho
      refine ⟨q, ?_⟩
      rw [Nat.shiftRight_eq_div_pow, show 2 ^ r = 2 ^ (r - l) * 2 ^ l by rw [← pow_add]; congr 1; omega,
        Nat.mul_assoc, Nat.mul_comm (2 ^ l), ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos l)]
    have hlt : i >>> l < 2 ^ (r - l) := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; rwa [show l + (r - l) = r by omega])
    rw [point_add_of_dvd hdiv hlt, ofK_add, add_comm]
  · rw [shift_add_high ho hi (by omega)]

/-- The block's polynomial at `ω_i`: leaf `o + i`. -/
theorem block_eval {h r o : Nat} (hh : h ≤ 32) (hr : r ≤ h) (hoh : o + 2 ^ r ≤ 2 ^ h) (heap : Array E)
    (hsize : heap.size = 2 ^ h) {i : Nat} (hi : i < 2 ^ r) :
    (nov 0 r fun a ↦ (coefficientsE r 0 (heap.extract o (o + 2 ^ r))).getD a 0).eval
      (ofK (Spec.Membership.point i)) = heap.getD (o + i) 0 := by
  have hext : (heap.extract o (o + 2 ^ r)).size = 2 ^ r := by
    rw [Array.size_extract, hsize, Nat.min_eq_left hoh, Nat.add_sub_cancel_left]
  have hB : (32 : Nat) ≤ Spec.Membership.basisSize := by decide
  have hR := nov_coefficientsE (m := r) (by omega) 0 (heap.extract o (o + 2 ^ r)) hext hi
  rw [zero_add] at hR
  rw [hR]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  rw [ite_eq_left (by rw [hsize, Nat.min_eq_left hoh]; omega)]

/-- The heap's polynomial at the block's point of `ω_i`: leaf `o + i`. -/
theorem mixed_eval {h r o : Nat} (hh : h ≤ 32) (ho : 2 ^ r ∣ o) (hoh : o + 2 ^ r ≤ 2 ^ h)
    (heap : Array E) (hsize : heap.size = 2 ^ h) {i : Nat} (hi : i < 2 ^ r) :
    (mixedPoly h r o fun j ↦ (coefficientsE h 0 heap).getD j 0).eval (ofK (Spec.Membership.point i)) =
      heap.getD (o + i) 0 := by
  have hB : (32 : Nat) ≤ Spec.Membership.basisSize := by decide
  have hpow : 2 ^ h ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hh
  let w : List E := (List.range r).map fun l ↦ QuotientSecurity.sq^[l] (ofK (Spec.Membership.point i))
  have hw : ∀ l < r, w[l]! = QuotientSecurity.sq^[l] (ofK (Spec.Membership.point i)) := fun l hl ↦ by
    simp only [w, getElem!_pos, List.length_map, List.length_range, hl, List.getElem_map, List.getElem_range]
  rw [eval_mixedPoly h r o _ _ hw]
  have hpt : ∀ l < h, (mixedAt h r o w).getD l 0 = QuotientSecurity.sq^[l] (ofK (Spec.Membership.point (o + i))) :=
    fun l hl ↦ by
      rw [← mixed_at_point hh ho hoh hi l hl]
      simp only [mixedAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl, Option.map_some,
        Option.getD_some]
      split_ifs with h1
      · rw [hw l h1]
      · rfl
  rw [novelE_eval h _ hpt]
  have hT := nov_coefficientsE (m := h) (by omega) 0 heap hsize (p := o + i) (by omega)
  rw [zero_add] at hT
  exact hT

/-- **The heap at a block's point is the block's polynomial at `t`.** -/
theorem novelE_mixed {h r o : Nat} (hh : h ≤ 32) (hr : r ≤ h) (ho : 2 ^ r ∣ o) (hoh : o + 2 ^ r ≤ 2 ^ h)
    (heap : Array E) (hsize : heap.size = 2 ^ h) (t : E) {w : List E}
    (hw : ∀ l < r, w[l]! = QuotientSecurity.sq^[l] t) :
    novelE h (fun j ↦ (coefficientsE h 0 heap).getD j 0) (mixedAt h r o w) =
      (nov 0 r fun a ↦ (coefficientsE r 0 (heap.extract o (o + 2 ^ r))).getD a 0).eval t := by
  rw [← eval_mixedPoly h r o _ t hw]
  suffices hP : (mixedPoly h r o fun j ↦ (coefficientsE h 0 heap).getD j 0) =
      nov 0 r fun a ↦ (coefficientsE r 0 (heap.extract o (o + 2 ^ r))).getD a 0 by rw [hP]
  have hB : (32 : Nat) ≤ Spec.Membership.basisSize := by decide
  have hpowr : 2 ^ r ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (hr.trans hh)
  have hpowB : 2 ^ 32 ≤ 2 ^ Spec.Membership.basisSize := Nat.pow_le_pow_right (by norm_num) hB
  refine eq_of_eval_points (base := 0) (T := 2 ^ r) (natDegree_mixedPoly h r o hr _) (natDegree_nov_lt _ _)
    (by omega) fun i hi ↦ ?_
  rw [Nat.zero_add, mixed_eval hh ho hoh heap hsize hi, block_eval hh hr hoh heap hsize hi]

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.novelE_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.novelE_mixed
