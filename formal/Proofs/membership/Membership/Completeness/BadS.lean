-- New here, after b928045d:formal/legacy/Completeness5/Completeness5/BadS.lean: the degenerate challenges of the honest
-- reduction, counted.
module

public import Membership.Completeness.Claims
public import Membership.Completeness.Quotient.Novel

/-!
# The degenerate challenges of the honest reduction

The verifier's reduction (`claimsAt`) refuses its challenges when a denominator vanishes. On the honest stream, whose
`next_u, next_v` are `σ_u(s), σ_v(s)` (`sigmaUE`, `sigmaVE`), it refuses only (**`claimsAt_none`**)

* at a degenerate `α` (`alphaBadC`: `alphaBad`, and `0, γ, σ_u(0), σ_v(0)`, at most `2^24 + 6` values,
  `card_alphaBadC_le`);
* at a degenerate `s` for `α` (`SBad`): a root of `dPoly α`, the product of the denominators as polynomials in `s`:
  `1 + w_k` (`k < 23`), `1 + X w₂₃`, `X w₂₃ + D_u D_v`, `X + p` at the eleven pins' points, `X`, `w₂₃`, each nonzero off
  `alphaBadC` (`dPoly_ne`), so at most `5 · 2^23 + 12` of them (`card_sBad_le`);
* at `t = 1 + s` (the conic's `1 + t + s`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Membership.Completeness

open LeanVM.Parameters Spec.Membership QuotientSecurity

/-! ## The polynomials -/

/-- `σ_u` over `E`. -/
noncomputable def sigmaUE : E[X] := Membership.F1.mapE (tablePoly (tab (m := 23) deployedIndex.sigmaU))

/-- `σ_v` over `E`. -/
noncomputable def sigmaVE : E[X] := Membership.F1.mapE (tablePoly (tab (m := 23) deployedIndex.sigmaV))

/-- The copy slot's offset `γ₁` over `E`. -/
def gammaE : E := ofK (gamma1 (2 ^ 23))

/-- **The degenerate `α` of the reduction**: `alphaBad`, and `0, γ, σ_u(0), σ_v(0)`. -/
noncomputable def alphaBadC : Finset E := alphaBad ∪ {0, gammaE, sigmaUE.eval 0, sigmaVE.eval 0}

/-- `D_u D_v` as a polynomial in `s`. -/
noncomputable def ddPoly (α : E) : E[X] :=
  (C α + X) * (C α + sigmaUE) * ((C α + X + C gammaE) * (C α + sigmaVE))

/-- **The product of the reduction's denominators**, in `s`. -/
noncomputable def dPoly (α : E) : E[X] :=
  ((List.range 23).map fun k ↦ 1 + digitPoly k).prod * (1 + X * digitPoly 23) * (X * digitPoly 23 + ddPoly α) *
    (pinPoints.map fun p ↦ X + C (ofK p)).prod * X * digitPoly 23

/-- **A degenerate `s` at `α`.** -/
def SBad (α s : E) : Prop := α ∉ alphaBadC ∧ (dPoly α).eval s = 0

/-! ## The refused challenges -/

theorem foldl_mul_eq {M : Type} [CommMonoid M] : ∀ (l : List M) (a : M), l.foldl (· * ·) a = a * l.prod
  | [], a => by simp
  | x :: l, a => by rw [List.foldl_cons, foldl_mul_eq l, List.prod_cons, mul_assoc]

theorem chain_getD (s : E) {k : ℕ} (hk : k < 24) : (Spec.Membership.chain s 24).getD k 0 = sq^[k] s := by
  rw [chain_eq, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hk]

/-- **The honest reduction refuses only at a degenerate challenge.** -/
theorem claimsAt_none (words : List K) {α s t r x c sum : E}
    (h : claimsAt logRows words α s t r x c sum (sigmaUE.eval s) (sigmaVE.eval s) = none) :
    α ∈ alphaBadC ∨ SBad α s ∨ t = 1 + s := by
  by_cases hα : α ∈ alphaBadC
  · exact Or.inl hα
  by_cases ht : t = 1 + s
  · exact Or.inr (Or.inr ht)
  refine Or.inr (Or.inl ⟨hα, ?_⟩)
  unfold claimsAt at h
  simp only [logRows] at h
  split_ifs at h with hz
  rw [foldl_mul_eq, one_mul] at hz
  have hw : ((List.range 23).map fun k ↦ 1 + (Spec.Membership.chain s 24).getD k 0) =
      (List.range 23).map fun k ↦ 1 + sq^[k] s :=
    List.map_congr_left fun k hk ↦ by rw [chain_getD s (by simp at hk; omega)]
  have hz23 : (Spec.Membership.chain s 24).getD 23 0 = sq^[23] s := chain_getD s (by norm_num)
  simp only [show 22 + 2 - 1 = 23 from rfl, show 23 + 1 = 24 from rfl, hw, hz23, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one] at hz
  have key : (dPoly α).eval s * (1 + t + s) = 0 := by
    have e : (dPoly α).eval s = ((List.range 23).map fun k ↦ 1 + sq^[k] s).prod * (1 + sq^[23] s * s) *
        (sq^[23] s * s + (α + s) * (α + sigmaUE.eval s) * ((α + s + gammaE) * (α + sigmaVE.eval s))) *
        (pinPoints.map fun p ↦ s + ofK p).prod * s * sq^[23] s := by
      simp only [dPoly, ddPoly, eval_mul, eval_add, eval_one, eval_X, eval_C, eval_list_prod, List.map_map,
        Function.comp_def, digitPoly_eval]
      ring
    rw [e]
    unfold gammaE
    linear_combination hz
  rcases mul_eq_zero.mp key with h0 | h1
  · exact h0
  · exfalso
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    exact ht (by linear_combination h1 - (1 + s) * h2)

/-! ## Counting -/

theorem one_add_digit_ne (k : ℕ) : (1 + digitPoly k : E[X]) ≠ 0 := fun h ↦ by
  have := congrArg (Polynomial.eval 0) h
  simp [digitPoly_eval, sq_iterate_zero] at this

/-- **Off `alphaBadC`, `dPoly α` is not zero.** -/
theorem dPoly_ne {α : E} (hα : α ∉ alphaBadC) : dPoly α ≠ 0 := by
  simp only [alphaBadC, mem_union, mem_insert, mem_singleton, not_or] at hα
  obtain ⟨-, h0, hγ, hu, hv⟩ := hα
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have ne_add : ∀ a : E, α ≠ a → α + a ≠ 0 := fun a ha h ↦ ha (by linear_combination h - a * h2)
  have hd : X * digitPoly 23 + ddPoly α ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp only [ddPoly, eval_add, eval_mul, eval_X, eval_C, zero_mul, zero_add, add_zero, eval_zero] at this
    exact mul_ne_zero (mul_ne_zero h0 (ne_add _ hu)) (mul_ne_zero (ne_add _ hγ) (ne_add _ hv)) this
  have h1 : (1 + X * digitPoly 23 : E[X]) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  have hl : ((List.range 23).map fun k ↦ (1 + digitPoly k : E[X])).prod ≠ 0 :=
    List.prod_ne_zero (by simp [one_add_digit_ne])
  have hp : (pinPoints.map fun p ↦ (X + C (ofK p) : E[X])).prod ≠ 0 := List.prod_ne_zero (by simp [X_add_C_ne_zero])
  have hw : (digitPoly 23 : E[X]) ≠ 0 := (Base.Novel.digit_monic 23).ne_zero
  unfold dPoly
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hl h1) hd) hp) X_ne_zero) hw

theorem natDegree_sigma (a : Array K) :
    (Membership.F1.mapE (tablePoly (tab (m := 23) a)) : E[X]).natDegree ≤ 2 ^ 23 - 1 :=
  (natDegree_map_le).trans (Nat.le_sub_one_of_lt (natDegree_tablePoly_lt _))

/-- **`dPoly α` has degree at most `5 · 2^23 + 12`.** -/
theorem natDegree_dPoly_le (α : E) : (dPoly α).natDegree ≤ 5 * 2 ^ 23 + 12 := by
  have hdig : ∀ k, (digitPoly k : E[X]).natDegree = 2 ^ k := Base.Novel.digit_natDegree
  have hP : ((List.range 23).map fun k ↦ (1 + digitPoly k : E[X])).prod.natDegree ≤ 2 ^ 23 - 1 := by
    refine (natDegree_list_prod_le _).trans ?_
    have hle : ∀ k, (1 + digitPoly k : E[X]).natDegree ≤ 2 ^ k := fun k ↦
      (natDegree_add_le _ _).trans (max_le (by simp) (le_of_eq (hdig k)))
    calc (((List.range 23).map fun k ↦ (1 + digitPoly k : E[X])).map natDegree).sum
        ≤ ((List.range 23).map fun k ↦ 2 ^ k).sum := by
          rw [List.map_map]
          exact List.sum_le_sum fun k _ ↦ hle k
      _ = 2 ^ 23 - 1 := by decide
  have h1 : (1 + X * digitPoly 23 : E[X]).natDegree ≤ 2 ^ 23 + 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans ?_))
    rw [natDegree_X, hdig]; omega
  have hdd : (ddPoly α).natDegree ≤ 2 ^ 24 := by
    unfold ddPoly
    have a1 : (C α + X : E[X]).natDegree ≤ 1 := by compute_degree
    have a2 : (C α + X + C gammaE : E[X]).natDegree ≤ 1 := by compute_degree
    have b1 : (C α + sigmaUE).natDegree ≤ 2 ^ 23 - 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_sigma _))
    have b2 : (C α + sigmaVE).natDegree ≤ 2 ^ 23 - 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_sigma _))
    refine natDegree_mul_le.trans ?_
    refine (add_le_add (natDegree_mul_le.trans (add_le_add a1 b1)) (natDegree_mul_le.trans (add_le_add a2 b2))).trans
      ?_
    norm_num
  have h2 : (X * digitPoly 23 + ddPoly α : E[X]).natDegree ≤ 2 ^ 24 := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans ?_) hdd)
    rw [natDegree_X, hdig]; norm_num
  have hpins : (pinPoints.map fun p ↦ (X + C (ofK p) : E[X])).prod.natDegree ≤ 11 := by
    refine (natDegree_list_prod_le _).trans ?_
    have : ∀ x ∈ (pinPoints.map fun p ↦ (X + C (ofK p) : E[X])).map natDegree, x ≤ 1 := by
      simp only [List.map_map, List.mem_map, Function.comp_apply, forall_exists_index, and_imp]
      rintro _ p _ rfl
      exact (natDegree_X_add_C _).le
    refine (List.sum_le_length_nsmul _ 1 this).trans ?_
    simp [pinPoints, publicRows, publicWords]
  unfold dPoly
  refine natDegree_mul_le.trans ?_
  refine (add_le_add (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add
    (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add hP h1)) h2)) hpins))
    natDegree_X_le)) (le_of_eq (hdig 23))).trans ?_
  norm_num

open Classical in
/-- **At most `5 · 2^23 + 12` degenerate `s`** at every `α`. -/
theorem card_sBad_le (α : E) : (univ.filter (SBad α)).card ≤ 5 * 2 ^ 23 + 12 := by
  by_cases hα : α ∈ alphaBadC
  · have : univ.filter (SBad α) = ∅ := filter_eq_empty_iff.mpr fun s _ h ↦ h.1 hα
    rw [this, card_empty]
    exact Nat.zero_le _
  · calc (univ.filter (SBad α)).card ≤ (dPoly α).roots.toFinset.card :=
          card_le_card fun s hs ↦ Multiset.mem_toFinset.mpr ((mem_roots (dPoly_ne hα)).mpr (mem_filter.mp hs).2.2)
      _ ≤ (dPoly α).roots.card := Multiset.toFinset_card_le _
      _ ≤ _ := (card_roots' _).trans (natDegree_dPoly_le α)

/-- **At most `2^24 + 6` degenerate `α`.** -/
theorem card_alphaBadC_le : alphaBadC.card ≤ 2 ^ 24 + 6 := by
  have hb : bPoly.natDegree ≤ 2 := by unfold bPoly; compute_degree
  have h1 : ((range (2 ^ 24)).image fun j ↦ ofK (point j)).card ≤ 2 ^ 24 :=
    card_image_le.trans (by simp)
  have h2 : bPoly.roots.toFinset.card ≤ 2 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hb)
  have h3 : ({0, gammaE, sigmaUE.eval 0, sigmaVE.eval 0} : Finset E).card ≤ 4 := card_le_four
  unfold alphaBadC alphaBad
  refine (card_union_le _ _).trans ?_
  have := card_union_le ((range (2 ^ 24)).image fun j ↦ ofK (point j)) bPoly.roots.toFinset
  omega

end Membership.Completeness

/-- info: 'Membership.Completeness.claimsAt_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.claimsAt_none

/-- info: 'Membership.Completeness.card_sBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.card_sBad_le

/-- info: 'Membership.Completeness.card_alphaBadC_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.card_alphaBadC_le

end
