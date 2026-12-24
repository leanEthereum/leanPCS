-- New here: what the leaf quotients' proofs share (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Tree
public import Pi1.Complete.Core.Rel.Quot.Public

/-!
# The leaf quotients: shared facts

A leaf quotient's numerator is a polynomial in the heap block's polynomial `R` (`blockPoly`: the novel coefficients of
the heap's `2^r` values at the block's positions) and in columns' polynomials (`memPoly`, a `K` column's over `E`):

* `ofK_valuesOnK`: `valuesOnK`'s entries are the column polynomial's values at `ω_(first + i)`;
* `blockPoly_eval`: `R(ω_i)` is the heap's value at the block's position `i`; `blockPoly_valuesOnE`: `valuesOnE`'s
  entries are `R`'s values;
* `memPoly_novelK`: a column of `novelK`'s coefficients takes its values on `V_m`;
* the degrees (`natDegree_memPoly_lt`, `natDegree_C_mul_lt`, `natDegree_blockPoly_lt`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover
open Base.Novel (nov natDegree_nov_lt digit_monic digit_natDegree)
open Base.Novel (getD_ofFn)

/-- **`valuesOnK`'s entries** as the column polynomial's over `E`. -/
theorem ofK_valuesOnK {m : ℕ} (hm : m ≤ basisSize) (c : Array K) (hc : c.size = 2 ^ m) {first p : ℕ}
    (hdiv : 2 ^ p ∣ first) (hlt : first + 2 ^ p ≤ 2 ^ basisSize) {i : ℕ} (hi : i < 2 ^ p) :
    ofK ((valuesOnK m c first p).getD i 0) = (memPoly m c).eval (ofK (point (first + i))) := by
  rw [memPoly_eval, valuesOnK_getD hm c hc hdiv hlt hi]

/-- `memPoly m c` has degree below `2^m`. -/
theorem natDegree_memPoly_lt (m : ℕ) (c : Array K) : (memPoly m c).natDegree < 2 ^ m := natDegree_nov_lt _ _

/-- **A column of `novelK`'s coefficients takes its values** on `V_m`. -/
theorem memPoly_novelK {m : ℕ} (hm : m ≤ basisSize) (values : Array K) {j : ℕ} (hj : j < 2 ^ m) :
    (memPoly m (novelK m values)).eval (ofK (point j)) = ofK (values.getD j 0) := by
  rw [memPoly_eval, novelK_eval hm values hj]

/-- Multiplying by a constant keeps the degree bound. -/
theorem natDegree_C_mul_lt {a : E} {P : E[X]} {n : ℕ} (h : P.natDegree < n) : (C a * P).natDegree < n :=
  (natDegree_C_mul_le a P).trans_lt h

/-- A constant has degree below any `n > 0`. -/
theorem natDegree_C_lt (a : E) {n : ℕ} (hn : 0 < n) : (C a).natDegree < n := by rw [natDegree_C]; exact hn

/-- **The heap block's polynomial**: the novel coefficients of the heap's `2^r` values from `pos` on. -/
noncomputable def blockPoly (r : ℕ) (heap : Array E) (pos : ℕ) : E[X] :=
  heapPoly r (coefficientsE r 0 (heap.extract pos (pos + 2 ^ r)))

theorem size_extract_block {r : ℕ} {heap : Array E} {pos : ℕ} (h : pos + 2 ^ r ≤ heap.size) :
    (heap.extract pos (pos + 2 ^ r)).size = 2 ^ r := by
  rw [Array.size_extract, Nat.min_eq_left h, Nat.add_sub_cancel_left]

/-- `blockPoly r` has degree below `2^r`. -/
theorem natDegree_blockPoly_lt (r : ℕ) (heap : Array E) (pos : ℕ) : (blockPoly r heap pos).natDegree < 2 ^ r :=
  natDegree_nov_lt _ _

/-- **`R(ω_i)` is the heap's value at the block's position `i`.** -/
theorem blockPoly_eval {r : ℕ} (hr : r ≤ basisSize) {heap : Array E} {pos : ℕ} (h : pos + 2 ^ r ≤ heap.size) {i : ℕ}
    (hi : i < 2 ^ r) : (blockPoly r heap pos).eval (ofK (point i)) = heap.getD (pos + i) 0 := by
  unfold blockPoly heapPoly
  have := nov_coefficientsE hr 0 _ (size_extract_block h) hi
  rw [zero_add] at this
  rw [this, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract,
    if_pos (by rw [Nat.min_eq_left h]; omega)]

/-- **`valuesOnE`'s entries of the block's coefficients** are `R`'s values. -/
theorem blockPoly_valuesOnE {r : ℕ} (hr : r ≤ basisSize) {heap : Array E} {pos : ℕ} (h : pos + 2 ^ r ≤ heap.size)
    {first p : ℕ} (hdiv : 2 ^ p ∣ first) (hlt : first + 2 ^ p ≤ 2 ^ basisSize) {i : ℕ} (hi : i < 2 ^ p) :
    (valuesOnE r (coefficientsE r 0 (heap.extract pos (pos + 2 ^ r))) first p).getD i 0 =
      (blockPoly r heap pos).eval (ofK (point (first + i))) := by
  rw [valuesOnE_getD hr _ (coefficientsE_size r 0 _ (size_extract_block h)) hdiv hlt hi]
  rfl

/-- `a + b = 0` when `a = b` (characteristic 2). -/
theorem add_eq_zero_of_eq {a b : E} (h : a = b) : a + b = 0 := by rw [h, CharTwo.add_self_eq_zero]

/-- A fold of additions is the start plus the sum. -/
theorem foldl_range_add {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∀ (n : ℕ) (b : M),
    (List.range n).foldl (fun acc s ↦ acc + f s) b = b + ∑ s ∈ range n, f s
  | 0, b => by simp
  | n + 1, b => by
    rw [List.range_succ, List.foldl_append, foldl_range_add f n b, Finset.sum_range_succ]
    simp [add_assoc]

end Pi1.Complete.Core.Quot

end

/-- info: 'Pi1.Complete.Core.Quot.blockPoly_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.blockPoly_eval
