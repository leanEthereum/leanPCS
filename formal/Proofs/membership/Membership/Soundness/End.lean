module

public import Membership.Soundness.Core
public import PcsUse.Honest

/-!
# Membership's knowledge soundness, from the PCS layer's bounds

**`knowledgeSoundness_of_needs`**: given the circuit's and the claims' facts (`Ingredients`) and the PCS layer's three
bounds (`Needs`, for leanPCS's extractor `pcsExt`), `Security.Membership.KnowledgeSoundness` holds of the extractor
that decodes the words `pcsExt` extracts at `W`'s commitment: a break is an accepted frame from which the extractor
finds no witness, so one of `FrameMismatch`, `PcsBreak`, `ChainHit` at F1's bad sets (`extracts_of`), whose bounds add
up to at most `ksBound` (`bounds_le`); from `2^126` calls on, `ksBound` is at least one (`one_le_ksBound`).
-/

@[expose] public section

namespace Membership.Soundness

open Security.Membership (proofCalls)

variable (ing : Ingredients) (pcsExt : Security.LeanPcs.CommitmentExtractor)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- The three bounds add up to at most `ksBound`, below `2^126` calls. -/
theorem bounds_le {Q : Nat} (hQ : Q < 2 ^ 126) :
    (((Q : Rat) + proofCalls) / 2 ^ 271 + ((Q : Rat) + proofCalls) ^ 2 / 2 ^ 320) +
        ((3 * Security.LeanPcs.extractionBound (Q + proofCalls) + ((Q : Rat) + proofCalls) / 2 ^ 128) +
          (((Q : Rat) + proofCalls) / 2 ^ 127 + ((Q : Rat) + proofCalls) ^ 2 / 2 ^ 256)) ≤
      Security.Membership.ksBound Q := by
  unfold Security.Membership.ksBound
  generalize Security.LeanPcs.extractionBound (Q + proofCalls) = b
  have hT0 : (0 : Rat) ≤ (Q : Rat) + proofCalls := by positivity
  have hT : (Q : Rat) + proofCalls ≤ 2 ^ 127 := by
    have : (Q : Rat) ≤ 2 ^ 126 := by exact_mod_cast hQ.le
    unfold proofCalls
    push_cast
    linarith
  have hTT : ((Q : Rat) + proofCalls) ^ 2 ≤ 2 ^ 127 * ((Q : Rat) + proofCalls) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hT hT0
  generalize (Q : Rat) + proofCalls = T at hT0 hTT ⊢
  linarith

/-- From `2^126` calls on, `ksBound` is at least one. -/
theorem one_le_ksBound {Q : Nat} (hQ : ¬ Q < 2 ^ 126) : 1 ≤ Security.Membership.ksBound Q := by
  have hQ' : (2 : Rat) ^ 126 ≤ Q := by exact_mod_cast Nat.le_of_not_lt hQ
  unfold Security.Membership.ksBound
  have h1 : 1 ≤ ((Q : Rat) + proofCalls) / 2 ^ 126 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg proofCalls : (0 : Rat) ≤ proofCalls)]
  refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg h1 (by positivity)) ?_
  unfold Security.LeanPcs.extractionBound
  positivity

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
  by_cases hQ' : Q < 2 ^ 126
  · rw [Pr_experiment adversary]
    refine (Security.Rpm.Pr_mono _ fun o hb ↦ break_imp ing pcsExt hb).trans ?_
    refine (PcsUse.Pr_or_le _ _ _).trans ((add_le_add le_rfl (PcsUse.Pr_or_le _ _ _)).trans ?_)
    refine (add_le_add (h.frame adversary Q hQ hQ') (add_le_add (h.pcs adversary Q hQ hQ')
      (h.chain _ _ _ _ (card_bad₁ ing) (card_bad₂ ing) (card_bad₃t ing) (card_bad₃r ing) adversary Q hQ hQ'))).trans ?_
    exact bounds_le hQ'
  · exact (PcsUse.Honest.Pr_le_one _ _).trans (one_le_ksBound hQ')

end Membership.Soundness

end
