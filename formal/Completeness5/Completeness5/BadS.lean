-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q): the degenerate `s` of v5z's reduction, counted, in the style of
-- `E2ECompleteness/PcsHBad.lean` (`tPoly`).
import Completeness5.Bad
import Completeness5.HonestCells
import Soundness5.SigmaAgree

/-!
# The degenerate `s` are rare

Off `alphaBad`, a degenerate `s` (`degenerate5` at the honest `next_u = σ_u(s)`, `next_v = σ_v(s)`, with `t := s`
standing for the conic's `1 + t + s`, which is `1`) is a root of
`dPoly α`, the product of the reduction's denominators as polynomials in `s`: `1 + w_k` (`k < 23`), `1 + X w₂₃`,
`X w₂₃ + D_u D_v`, `X + p` at the eleven pins' points, `X`, `w₂₃`. Each factor is nonzero (`X w₂₃ + D_u D_v` at
`0` is `α (α + σ_u(0)) (α + γ) (α + σ_v(0)) ≠ 0`), so `dPoly α ≠ 0`, of degree at most `5 · 2^23 + 12`
(**`card_badS_le`**).
-/

open Polynomial Finset
open LeanVM.Parameters LeanVM.Protocol
open PcsQuotient PcsQuotient.Domain QuotientSecurity

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder PcsQuotient5.membership5 PcsQuotient5.circuitV5c

namespace PcsQuotient5.C5

/-- The copy slot's shifted offset `γ + 1` in `E` (`gamma5 23`). -/
def gammaE : E := gamma5 23

/-- `D_u D_v` as a polynomial in `s`. -/
noncomputable def ddPoly (α : E) : E[X] :=
  (C α + X) * (C α + Kc5.mapE sigmaU5) * ((C α + X + C gammaE) * (C α + Kc5.mapE sigmaV5))

/-- **The product of the reduction's denominators**, in `s`. -/
noncomputable def dPoly (α : E) : E[X] :=
  (∏ k ∈ range 23, (1 + digitPoly k)) * (1 + X * digitPoly 23) * (X * digitPoly 23 + ddPoly α) *
    (pinPoints5.map fun p ↦ X + C (ofK p)).prod * X * digitPoly 23

theorem wAt5_eq (s : E) {k : ℕ} (hk : k ≤ 23) : wAt5 s 23 k = (digitPoly k).eval s := by
  unfold wAt5
  rw [E2ECompleteness.Pcs.H.digitsOf_eq', digitPoly_eval, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega)]
  rfl

theorem eval_dPoly_of_degenerate (α s : E)
    (h : degenerate5 23 α s s ((Kc5.mapE sigmaU5).eval s) ((Kc5.mapE sigmaV5).eval s) = true) :
    (dPoly α).eval s = 0 := by
  unfold degenerate5 at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_append, List.mem_map,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at h
  unfold dPoly
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_list_prod, List.map_map]
  rcases h with ((⟨x, (((⟨k, hk, rfl⟩ | rfl | rfl) | ⟨p, hp, rfl⟩) | rfl), hx⟩) | hs) | hz
  · rw [Finset.prod_eq_zero (mem_range.mpr hk) (by rw [← wAt5_eq s (by omega)]; exact hx)]
    simp
  · rw [← wAt5_eq s le_rfl, mul_comm s (wAt5 s 23 23), hx]; simp
  · have : s * wAt5 s 23 23 + (ddPoly α).eval s = 0 := by
      rw [← hx]
      simp only [ddPoly, gammaE, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      ring
    rw [← wAt5_eq s le_rfl, this]; simp
  · rw [List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, by simp [hx]⟩)]; simp
  · exfalso
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    exact one_ne_zero (show (1 : E) = 0 by linear_combination hx - s * h2)
  · rw [hs]; simp
  · rw [← wAt5_eq s le_rfl, hz]; simp

theorem labels_mem (j : ℕ) (hj : j < 2 ^ 24) : ofK (point j) ∈ labelsE :=
  mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩

theorem gammaE_mem : gammaE ∈ labelsE := by
  have e : gammaE = ofK (point (2 ^ 23 + 1)) := by
    have h := Kc5Circuit.point_two_mul_add_one (2 ^ 22)
    rw [show 2 * 2 ^ 22 = 2 ^ 23 by norm_num] at h
    rw [h]
    show (ofK (point (2 ^ 23) + 1) : E) = _
    rfl
  rw [e]
  exact labels_mem _ (by norm_num)

theorem mapE_eval_zero (p : K[X]) : (Kc5.mapE p).eval 0 = ofK (p.eval 0) := by
  rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, Kc5.mapE, coeff_map, V5zCore.ofK_eq_algebraMap]

theorem dPoly_ne (α : E) (hα : α ∉ alphaBad) : dPoly α ≠ 0 := by
  simp only [alphaBad, mem_union, mem_insert, mem_singleton, not_or] at hα
  obtain ⟨⟨hl, _⟩, hu, hv⟩ := hα
  have h0 : α ≠ 0 := fun h ↦ hl (by
    rw [h]; have := labels_mem 0 (by norm_num)
    rwa [E2ECompleteness.Pcs.H.point_zero, V5zCore.ofK_eq_algebraMap, map_zero] at this)
  have hγ : α + gammaE ≠ 0 := fun h ↦ hl (by
    rw [show α = gammaE from (CharTwo.add_eq_zero).mp h]; exact gammaE_mem)
  have hu' : α + (Kc5.mapE sigmaU5).eval 0 ≠ 0 := fun h ↦ hu (by
    rw [(CharTwo.add_eq_zero).mp h, mapE_eval_zero])
  have hv' : α + (Kc5.mapE sigmaV5).eval 0 ≠ 0 := fun h ↦ hv (by
    rw [(CharTwo.add_eq_zero).mp h, mapE_eval_zero])
  have hd : X * digitPoly 23 + ddPoly α ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp only [ddPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, zero_mul, zero_add, add_zero, Polynomial.eval_zero] at this
    exact mul_ne_zero (mul_ne_zero h0 hu') (mul_ne_zero hγ hv') this
  have h1 : (1 + X * digitPoly 23 : E[X]) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    simp at this
  have hp : (pinPoints5.map fun p ↦ X + C (ofK p)).prod ≠ 0 :=
    List.prod_ne_zero (by simp [X_add_C_ne_zero])
  have hw : (digitPoly 23 : E[X]) ≠ 0 := (E2ECompleteness.Pcs.Novel.digit_monic 23).ne_zero
  unfold dPoly
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ h1) hd) hp) X_ne_zero) hw
  exact prod_ne_zero_iff.mpr fun k _ ↦ E2ECompleteness.Pcs.H.one_add_digit_ne k

theorem natDegree_dPoly_le (α : E) : (dPoly α).natDegree ≤ 5 * 2 ^ 23 + 12 := by
  have hdig : ∀ k, (digitPoly k : E[X]).natDegree = 2 ^ k := E2ECompleteness.Pcs.Novel.digit_natDegree
  have hσ : ∀ a : Array K, (Kc5.mapE (novK a) : E[X]).natDegree ≤ 2 ^ 23 - 1 := fun a ↦
    (natDegree_map_le).trans (Nat.le_sub_one_of_lt (natDegree_novK_lt a))
  have hP : (∏ k ∈ range 23, (1 + digitPoly k : E[X])).natDegree ≤ 2 ^ 23 - 1 := by
    refine (natDegree_prod_le _ _).trans ?_
    refine (sum_le_sum (g := fun k ↦ 2 ^ k) fun k _ ↦ (natDegree_add_le _ _).trans ?_).trans ?_
    · rw [natDegree_one, hdig]; exact max_le (Nat.zero_le _) le_rfl
    · simp [Finset.sum_range_succ]
  have h1 : (1 + X * digitPoly 23 : E[X]).natDegree ≤ 2 ^ 23 + 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans ?_))
    rw [natDegree_X, hdig]; omega
  have hdd : (ddPoly α).natDegree ≤ 2 ^ 24 := by
    unfold ddPoly
    have a1 : (C α + X : E[X]).natDegree ≤ 1 := by compute_degree
    have a2 : (C α + X + C gammaE : E[X]).natDegree ≤ 1 := by compute_degree
    have b1 : (C α + Kc5.mapE sigmaU5).natDegree ≤ 2 ^ 23 - 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (hσ _))
    have b2 : (C α + Kc5.mapE sigmaV5).natDegree ≤ 2 ^ 23 - 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (hσ _))
    refine natDegree_mul_le.trans ?_
    refine (add_le_add (natDegree_mul_le.trans (add_le_add a1 b1)) (natDegree_mul_le.trans (add_le_add a2 b2))).trans
      ?_
    norm_num
  have h2 : (X * digitPoly 23 + ddPoly α : E[X]).natDegree ≤ 2 ^ 24 := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans ?_) hdd)
    rw [natDegree_X, hdig]; norm_num
  have hpins : (pinPoints5.map fun p ↦ X + C (ofK p) : List E[X]).prod.natDegree ≤ 11 := by
    refine (natDegree_list_prod_le _).trans ?_
    have : ∀ x ∈ (pinPoints5.map fun p ↦ X + C (ofK p) : List E[X]).map natDegree, x ≤ 1 := by
      simp only [List.map_map, List.mem_map, Function.comp_apply, forall_exists_index, and_imp]
      rintro _ p _ rfl
      exact (natDegree_X_add_C _).le
    refine (List.sum_le_length_nsmul _ 1 this).trans ?_
    simp [pinPoints5, publicRows, publicWords]
  unfold dPoly
  refine natDegree_mul_le.trans ?_
  refine (add_le_add (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add
    (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add hP h1)) h2)) hpins))
    natDegree_X_le)) (le_of_eq (hdig 23))).trans ?_
  norm_num

/-- **At most `5 · 2^23 + 12` degenerate `s`** at every `α`. -/
theorem card_badS_le (α : E) : (badS alphaBad α).card ≤ 5 * 2 ^ 23 + 12 := by
  unfold badS
  split_ifs with hα
  · simp
  · refine (card_le_card fun s hs ↦ ?_).trans ((card_filter_eval_le _ (dPoly_ne α hα)).trans (natDegree_dPoly_le α))
    exact mem_filter.mpr ⟨mem_univ _, eval_dPoly_of_degenerate α s (mem_filter.mp hs).2⟩

/-! ## The padded wirings -/

/-- Soundness5's `PaddedSigmaAgree` (the prover's padded wiring is WP-K1's) gives `PaddedSigmaAgrees`. -/
theorem halfCircuit_of_sigma (c : Circuit) : (HalfCircuit.of c).sigma = paddedSigma c := rfl

theorem paddedSigmaAgrees_of (h : PaddedSigmaAgree) : PaddedSigmaAgrees := by
  have e0 : hc5 = HalfCircuit.of (membership5 22) := rfl
  have e : hc5.sigma = Kc5Circuit.paddedSigma (membership 22) := by
    rw [e0, halfCircuit_of_sigma]
    exact h
  intro c _
  rw [e, Kc5Circuit.sigP_def]

end PcsQuotient5.C5
