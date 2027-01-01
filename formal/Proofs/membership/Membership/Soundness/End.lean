module

public import Membership.Soundness.Core
public import PcsUse.Honest

/-!
# Membership's knowledge soundness, from the PCS layer's bounds

**`knowledgeSoundness_of_needs`**: given the circuit's and the claims' facts (`Ingredients`) and the PCS layer's three
bounds (`Needs`, for leanPCS's extractor `pcsExt`), `Security.Membership.KnowledgeSoundness` holds of the extractor
that decodes the words `pcsExt` extracts at `W`'s commitment: a break is an accepted frame from which the extractor
finds no witness, so one of `FrameMismatch`, `PcsBreak`, `ChainHit` at F1's bad sets (`extracts_of`), whose bounds add
up to `ksBound` (`bounds_eq`); from `2^160` calls on, `ksBound` is at least one (`one_le_ksBound`).
-/

open LeanPCS

@[expose] public section

namespace Membership.Soundness

open LeanPCS.Security.Membership (gameCalls frameTerm openingsTerm indexTerm chainTerm stateTerm modelTerm ksBound)

variable (ing : Ingredients) (pcsExt : Security.LeanPcs.CommitmentExtractor)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- **The three bounds add up to the knowledge-soundness bound** `ks`, the sum of its terms, at `G` game calls: the
frame's (`frame_le`), the PCS layer's and the chain's (`chain_le`) with their shares of the model's term
`2 G · 2G/2^512 + 5 G²/2^508` (v5g's `Security.Membership.ksBound`, v5p's `Plain.Model.ksBound`). -/
theorem bounds_eq (G : ℕ) (frame openings index chain state model ks : ℚ)
    (hm : model = 2 * ((G : ℚ) * (2 * G) / 2 ^ 512) + 5 * ((G : ℚ) ^ 2 / 2 ^ 508))
    (hks : ks = chain + state + frame + openings + index + model) :
    (frame + (((G : ℕ) : ℚ) * ((2 * G : ℕ) : ℚ) / 2 ^ 512 + 2 * (((G : ℕ) : ℚ) ^ 2 / 2 ^ 508))) +
      ((openings + index) + (chain + state +
        ((((G : ℕ) : ℚ) * ((2 * G : ℕ) : ℚ) / 2 ^ 512 + ((G : ℕ) : ℚ) ^ 2 / 2 ^ 508) +
          2 * (((G : ℕ) : ℚ) ^ 2 / 2 ^ 508)))) = ks := by
  subst hm hks
  push_cast
  ring

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- **From `2^160` calls on, the bound is at least one**: at `G ≥ Q` game calls the frame's term `G²/2^320` alone is,
the others nonnegative (the states' `G (6G + 2)/2^320` and the model's as in `bounds_eq`). -/
theorem one_le_bound {Q : ℕ} (G : ℕ) (hQ : ¬ Q < 2 ^ 160) (hG : Q ≤ G) {openings index chain ks : ℚ} (h1 : 0 ≤ chain)
    (h4 : 0 ≤ openings) (h5 : 0 ≤ index)
    (hks : ks = chain + (G : ℚ) * (6 * G + 2) / 2 ^ 320 + (G : ℚ) ^ 2 / 2 ^ 320 + openings + index +
      (2 * ((G : ℚ) * (2 * G) / 2 ^ 512) + 5 * ((G : ℚ) ^ 2 / 2 ^ 508))) :
    1 ≤ ks := by
  have hQ' : (2 : Rat) ^ 160 ≤ G := by exact_mod_cast (show 2 ^ 160 ≤ G by omega)
  have h3 : 1 ≤ (G : ℚ) ^ 2 / 2 ^ 320 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    calc (2 : Rat) ^ 320 ≤ (2 ^ 160) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hQ' 2
  have h2 : 0 ≤ (G : ℚ) * (6 * G + 2) / 2 ^ 320 := by positivity
  have h6 : 0 ≤ 2 * ((G : ℚ) * (2 * G) / 2 ^ 512) + 5 * ((G : ℚ) ^ 2 / 2 ^ 508) := by positivity
  subst hks
  linarith

/-- From `2^160` calls on, `ksBound` is at least one. -/
theorem one_le_ksBound {Q : Nat} (hQ : ¬ Q < 2 ^ 160) : 1 ≤ ksBound Q :=
  one_le_bound (gameCalls Q) hQ (by unfold gameCalls; omega) (by unfold chainTerm; positivity)
    (by unfold openingsTerm Security.LeanPcs.extractionBound; positivity)
    (by unfold indexTerm Security.LeanPcs.extractionBound Security.LeanPcs.completenessBound; positivity) rfl

/-- A break is one of the three events. -/
theorem break_imp {o : TraceOutcome}
    (hb : Security.Membership.BreaksKnowledgeSoundness (extractor pcsExt ing.decode) o.outcome) :
    FrameMismatch o ∨ (PcsBreak pcsExt o ∨ ChainHit pcsExt (bad₁ ing) (bad₂ ing) (bad₃t ing) (bad₃r ing) o) := by
  obtain ⟨hacc, hne⟩ := hb
  by_contra hno
  simp only [not_or] at hno
  exact hne (extracts_of ing pcsExt hacc hno.1 hno.2.1 hno.2.2)

/-- **Membership's knowledge soundness, from the PCS layer's three bounds.** -/
theorem knowledgeSoundness_of_needs (h : Needs pcsExt) :
    Security.Membership.KnowledgeSoundness (extractor pcsExt ing.decode) := by
  intro adversary Q hQ
  by_cases hQ' : Q < 2 ^ 160
  · rw [Pr_experiment adversary, ← bounds_eq (gameCalls Q) (frameTerm Q) (openingsTerm Q) (indexTerm Q) (chainTerm Q)
      (stateTerm Q) (modelTerm Q) (ksBound Q) rfl rfl]
    refine (Security.Rpm.Pr_mono _ fun o hb ↦ break_imp ing pcsExt hb).trans ?_
    refine (PcsUse.Pr_or_le _ _ _).trans ((add_le_add le_rfl (PcsUse.Pr_or_le _ _ _)).trans ?_)
    exact add_le_add (h.frame adversary Q hQ) (add_le_add (h.pcs adversary Q hQ (by omega))
      (h.chain _ _ _ _ (card_bad₁ ing) (card_bad₂ ing) (card_bad₃t ing) (card_bad₃r ing) adversary Q hQ))
  · exact (PcsUse.Honest.Pr_le_one _ _).trans (one_le_ksBound hQ')

end Membership.Soundness

end
