module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
# The numerator of a sum of simple poles

In characteristic 2, `poleNum S a r = (∏_(k∈S)(X + a k)) · Σ_(k∈S) r k / (X + a k)` as a polynomial: it has degree at
most `|S| − 1`, and is nonzero when the poles are distinct and some residue is nonzero (evaluate at `X = a k`). So
`Σ r k / (α + a k)` vanishes at at most `|S| − 1` points `α` that are not poles (`card_poleSum_eq_zero_le`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi2.Piop

open Finset Polynomial

variable {F : Type} [Field F] [CharP F 2] [DecidableEq F] {ι : Type} [DecidableEq ι]

/-- the numerator of  (∏_{k∈S}(X + a k)) * ∑_{k∈S} r k / (X + a k) -/
noncomputable def poleNum (S : Finset ι) (a r : ι → F) : F[X] :=
  ∑ k ∈ S, C (r k) * ∏ l ∈ S.erase k, (X + C (a l))

theorem eval_poleNum (S : Finset ι) (a r : ι → F) (α : F) (hα : ∀ k ∈ S, α + a k ≠ 0) :
    (poleNum S a r).eval α = (∏ k ∈ S, (α + a k)) * ∑ k ∈ S, r k / (α + a k) := by
  unfold poleNum
  rw [eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_add, eval_X, eval_C]
  rw [← Finset.mul_prod_erase S (fun l => α + a l) hk]
  have := hα k hk
  field_simp

theorem natDegree_poleNum_le (S : Finset ι) (a r : ι → F) : (poleNum S a r).natDegree ≤ S.card - 1 := by
  unfold poleNum
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  have : ∀ l ∈ S.erase k, (X + C (a l) : F[X]).natDegree = 1 := fun l _ => natDegree_X_add_C _
  rw [Finset.sum_congr rfl this]
  simp [Finset.card_erase_of_mem hk]

theorem poleNum_ne_zero (S : Finset ι) (a r : ι → F) (hinj : Set.InjOn a (S : Set ι))
    (hr : ∃ k ∈ S, r k ≠ 0) : poleNum S a r ≠ 0 := by
  obtain ⟨k, hk, hrk⟩ := hr
  intro h
  have h0 : (poleNum S a r).eval (a k) = 0 := by rw [h]; simp
  unfold poleNum at h0
  rw [eval_finsetSum, Finset.sum_eq_single k] at h0
  · rw [eval_mul, eval_C, eval_prod] at h0
    simp only [eval_add, eval_X, eval_C] at h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact hrk h1
    · obtain ⟨l, hl, h2⟩ := Finset.prod_eq_zero_iff.mp h1
      have hlk : l = k := by
        apply hinj (Finset.mem_erase.mp hl).2 hk
        have := eq_neg_of_add_eq_zero_left h2
        rw [this, CharTwo.neg_eq]
      exact (Finset.mem_erase.mp hl).1 hlk
  · intro j hj hjk
    rw [eval_mul, eval_prod]
    have : k ∈ S.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, hk⟩
    rw [Finset.prod_eq_zero this (by simp [CharTwo.add_self_eq_zero])]
    simp
  · intro hk'; exact absurd hk hk'

theorem poleSum_eq_zero_of_residues_zero (S : Finset ι) (a r : ι → F) (h : ∀ k ∈ S, r k = 0) (α : F) :
    ∑ k ∈ S, r k / (α + a k) = 0 :=
  Finset.sum_eq_zero fun k hk => by rw [h k hk, zero_div]

/-- a rational function with a nonzero residue at some pole is nonzero except at at most |S|-1 points -/
theorem card_poleSum_eq_zero_le [Fintype F] (S : Finset ι) (a r : ι → F)
    (hinj : Set.InjOn a (S : Set ι)) (hr : ∃ k ∈ S, r k ≠ 0) :
    (Finset.univ.filter fun α : F => (∀ k ∈ S, α + a k ≠ 0) ∧ ∑ k ∈ S, r k / (α + a k) = 0).card
      ≤ S.card - 1 := by
  have hp := poleNum_ne_zero S a r hinj hr
  refine (Finset.card_le_card fun α hα => ?_).trans
    (((Multiset.toFinset_card_le _).trans (card_roots' (poleNum S a r))).trans
      (natDegree_poleNum_le S a r))
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hα).2
  rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def, eval_poleNum S a r α h1, h2, mul_zero]

end Pi2.Piop

/-- info: 'Pi2.Piop.card_poleSum_eq_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.card_poleSum_eq_zero_le

end
