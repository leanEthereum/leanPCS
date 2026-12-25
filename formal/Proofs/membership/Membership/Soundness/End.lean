module

public import Membership.Soundness.Core
public import PcsUse.Honest

/-!
# Membership's knowledge soundness, from the PCS layer's bounds

**`knowledgeSoundness_of_needs`**: given the circuit's and the claims' facts (`Ingredients`) and the PCS layer's three
bounds (`Needs`, for leanPCS's extractor `pcsExt`), `Security.Membership.KnowledgeSoundness` holds of the extractor
that decodes the words `pcsExt` extracts at `W`'s commitment: a break is an accepted frame from which the extractor
finds no witness, so one of `FrameMismatch`, `PcsBreak`, `ChainHit` at F1's bad sets (`extracts_of`), whose bounds add
up to `ksBound` (`bounds_eq`); from `2^153` calls on, `ksBound` is at least one (`one_le_ksBound`).
-/

@[expose] public section

namespace Membership.Soundness

open Security.Membership (gameCalls)

variable (ing : Ingredients) (pcsExt : Security.LeanPcs.CommitmentExtractor)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- The three bounds add up to `ksBound`. -/
theorem bounds_eq (Q : Nat) :
    (Security.Membership.frameTerm Q +
        (((gameCalls Q : ℕ) : ℚ) * ((2 * gameCalls Q : ℕ) : ℚ) / 2 ^ 512 +
          2 * (((gameCalls Q : ℕ) : ℚ) ^ 2 / 2 ^ 508))) +
      ((Security.Membership.openingsTerm Q + Security.Membership.indexTerm Q) +
        (Security.Membership.chainTerm Q + Security.Membership.stateTerm Q +
          ((((gameCalls Q : ℕ) : ℚ) * ((2 * gameCalls Q : ℕ) : ℚ) / 2 ^ 512 + ((gameCalls Q : ℕ) : ℚ) ^ 2 / 2 ^ 508) +
            ((gameCalls Q : ℕ) : ℚ) ^ 2 / 2 ^ 508))) =
      Security.Membership.ksBound Q := by
  unfold Security.Membership.ksBound Security.Membership.modelTerm
  push_cast
  ring

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- From `2^153` calls on, `ksBound` is at least one: the chain's term alone is. -/
theorem one_le_ksBound {Q : Nat} (hQ : ¬ Q < 2 ^ 153) : 1 ≤ Security.Membership.ksBound Q := by
  have hQ' : (2 : Rat) ^ 153 ≤ (gameCalls Q : ℕ) := by
    have : 2 ^ 153 ≤ gameCalls Q := by unfold gameCalls; omega
    exact_mod_cast this
  have h1 : 1 ≤ Security.Membership.chainTerm Q := by
    unfold Security.Membership.chainTerm
    rw [le_div_iff₀ (by positivity)]
    have hc : (2 : Rat) ^ 39 ≤ Security.Membership.chainCount := by norm_num [Security.Membership.chainCount,
      Security.Membership.badAlpha, Security.Membership.badS, Security.Membership.badT, Security.Membership.badR,
      Security.Membership.listW, Security.Membership.listT]
    calc (1 : Rat) * 2 ^ 192 = 2 ^ 153 * 2 ^ 39 := by norm_num
      _ ≤ _ := mul_le_mul hQ' hc (by positivity) (by positivity)
  have h2 : 0 ≤ Security.Membership.stateTerm Q := by unfold Security.Membership.stateTerm; positivity
  have h3 : 0 ≤ Security.Membership.frameTerm Q := by unfold Security.Membership.frameTerm; positivity
  have h4 : 0 ≤ Security.Membership.openingsTerm Q := by
    unfold Security.Membership.openingsTerm Security.LeanPcs.extractionBound; positivity
  have h5 : 0 ≤ Security.Membership.indexTerm Q := by
    unfold Security.Membership.indexTerm Security.LeanPcs.extractionBound Security.LeanPcs.completenessBound
    positivity
  have h6 : 0 ≤ Security.Membership.modelTerm Q := by unfold Security.Membership.modelTerm; positivity
  unfold Security.Membership.ksBound
  linarith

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
  by_cases hQ' : Q < 2 ^ 153
  · rw [Pr_experiment adversary, ← bounds_eq Q]
    refine (Security.Rpm.Pr_mono _ fun o hb ↦ break_imp ing pcsExt hb).trans ?_
    refine (PcsUse.Pr_or_le _ _ _).trans ((add_le_add le_rfl (PcsUse.Pr_or_le _ _ _)).trans ?_)
    exact add_le_add (h.frame adversary Q hQ) (add_le_add (h.pcs adversary Q hQ (by omega))
      (h.chain _ _ _ _ (card_bad₁ ing) (card_bad₂ ing) (card_bad₃t ing) (card_bad₃r ing) adversary Q hQ))
  · exact (PcsUse.Honest.Pr_le_one _ _).trans (one_le_ksBound hQ')

end Membership.Soundness

end
