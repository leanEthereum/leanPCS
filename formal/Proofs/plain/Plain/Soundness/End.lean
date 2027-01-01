-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from
-- `Proofs/membership/Membership/Soundness/End.lean`, for v5p at `2^22` rows and any circuit.
module

public import Plain.Soundness.Core
public import Membership.Soundness.End
public import PcsUse.Honest

/-!
# v5p's knowledge soundness, from the PCS layer's bounds

**`knowledgeSoundness_of_needs`**: given the circuit's and the claims' facts (`Ingredients σ`) and the PCS layer's
three bounds (`Needs σ`, for leanPCS's extractor `pcsExt`), `Plain.Model.KnowledgeSoundness σ` holds of the extractor
that decodes the words `pcsExt` extracts at `W`'s commitment: a break is an accepted frame from which the extractor
finds no witness, so one of `FrameMismatch`, `PcsBreak`, `ChainHit` at F1's bad sets (`extracts_of`), whose bounds add
up to `ksBound` (membership's `bounds_eq`); from `2^160` calls on, `ksBound` is at least one (`one_le_ksBound`).
-/

open LeanPCS

@[expose] public section

namespace Plain.Soundness

open Plain.Model (gameCalls chainTerm stateTerm frameTerm openingsTerm indexTerm modelTerm ksBound)

variable {sigma : Array Nat} (ing : Ingredients sigma) (pcsExt : Security.LeanPcs.CommitmentExtractor)

/-- From `2^160` calls on, `ksBound` is at least one (`Membership.Soundness.one_le_bound`). -/
theorem one_le_ksBound {Q : Nat} (hQ : ¬ Q < 2 ^ 160) : 1 ≤ ksBound Q :=
  Membership.Soundness.one_le_bound (gameCalls Q) hQ (by unfold gameCalls; omega) (by unfold chainTerm; positivity)
    (by unfold openingsTerm Security.LeanPcs.extractionBound; positivity)
    (by unfold indexTerm Security.LeanPcs.extractionBound Security.LeanPcs.completenessBound; positivity) rfl

/-- A break is one of the three events. -/
theorem break_imp {o : TraceOutcome}
    (hb : Plain.Model.BreaksKnowledgeSoundness sigma (extractor pcsExt ing.decode) o.outcome) :
    FrameMismatch o ∨ (PcsBreak sigma pcsExt o ∨ ChainHit pcsExt (bad₁ ing) (bad₂ ing) (bad₃t ing) (bad₃r ing) o) := by
  obtain ⟨hacc, hne⟩ := hb
  by_contra hno
  simp only [not_or] at hno
  exact hne (extracts_of ing pcsExt hacc hno.1 hno.2.1 hno.2.2)

/-- **v5p's knowledge soundness, from the PCS layer's three bounds.** -/
theorem knowledgeSoundness_of_needs (h : Needs sigma pcsExt) :
    Plain.Model.KnowledgeSoundness sigma (extractor pcsExt ing.decode) := by
  intro adversary Q hQ
  by_cases hQ' : Q < 2 ^ 160
  · rw [Pr_experiment sigma adversary, ← Membership.Soundness.bounds_eq (gameCalls Q) (frameTerm Q) (openingsTerm Q)
      (indexTerm Q) (chainTerm Q) (stateTerm Q) (modelTerm Q) (ksBound Q) rfl rfl]
    refine (Security.Rpm.Pr_mono _ fun o hb ↦ break_imp ing pcsExt hb).trans ?_
    refine (PcsUse.Pr_or_le _ _ _).trans ((add_le_add le_rfl (PcsUse.Pr_or_le _ _ _)).trans ?_)
    exact add_le_add (h.frame adversary Q hQ) (add_le_add (h.pcs adversary Q hQ (by omega))
      (h.chain _ _ _ _ (card_bad₁ ing) (card_bad₂ ing) (card_bad₃t ing) (card_bad₃r ing) adversary Q hQ))
  · exact (PcsUse.Honest.Pr_le_one _ _).trans (one_le_ksBound hQ')

end Plain.Soundness

end
