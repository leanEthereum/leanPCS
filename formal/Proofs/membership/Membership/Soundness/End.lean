module

public import Membership.Soundness.Core

/-!
# Membership's knowledge soundness, from the PCS layer's bounds

**`knowledgeSoundness_of_needs`**: given the circuit's and the claims' facts (`Ingredients`) and the PCS layer's three
bounds (`Needs`, for leanPCS's extractor `pcsExt`), `Security.Membership.KnowledgeSoundness` holds of the extractor
that decodes the words `pcsExt` extracts at `W`'s commitment: a break is an accepted frame from which the extractor
finds no witness, so one of `FrameMismatch`, `PcsBreak`, `ChainHit` at F1's bad sets (`extracts_of`), whose bounds add
up to `ksBound`; from `2^126` calls on, `ksBound` is at least one (`one_le_ksBound`).
-/

@[expose] public section

namespace Membership.Soundness

/-- **The union bound.** -/
theorem Pr_or_le {α : Type} (c : Rpm.Coins α) (p q : α → Prop) :
    Rpm.Pr c (fun a ↦ p a ∨ q a) ≤ Rpm.Pr c p + Rpm.Pr c q := by
  induction c with
  | pure a =>
    simp only [Rpm.Pr_pure]
    split_ifs <;> simp_all
  | query n k ih =>
    rw [Rpm.Pr_query, Rpm.Pr_query, Rpm.Pr_query, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [List.sum_ofFn, List.sum_ofFn, List.sum_ofFn, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ ih i

variable (ing : Ingredients) (pcsExt : LeanPcs.CommitmentExtractor)

/-- The three bounds add up to `ksBound`. -/
theorem bounds_eq (Q : Nat) :
    (((Q : Rat) + 2 ^ 33) / 2 ^ 128 + ((Q : Rat) + 2 ^ 33) ^ 2 / 2 ^ 256) +
        ((3 * LeanPcs.extractionBound (Q + 2 ^ 33) + ((Q : Rat) + 2 ^ 33) / 2 ^ 128) +
          (((Q : Rat) + 2 ^ 33) / 2 ^ 127 + ((Q : Rat) + 2 ^ 33) ^ 2 / 2 ^ 256)) =
      Security.Membership.ksBound Q := by
  unfold Security.Membership.ksBound
  generalize LeanPcs.extractionBound (Q + 2 ^ 33) = b
  ring

/-- **A probability is at most one.** -/
theorem Pr_le_one {α : Type} (c : Rpm.Coins α) (p : α → Prop) : Rpm.Pr c p ≤ 1 := by
  induction c with
  | pure a =>
    simp only [Rpm.Pr_pure]
    split_ifs <;> norm_num
  | query n k ih =>
    rw [Rpm.Pr_query, div_le_one (by positivity), List.sum_ofFn]
    calc ∑ i, Rpm.Pr (k i) p ≤ ∑ _i : Fin (n + 1), (1 : Rat) := Finset.sum_le_sum fun i _ ↦ ih i
      _ = (n : Rat) + 1 := by simp

/-- From `2^126` calls on, `ksBound` is at least one. -/
theorem one_le_ksBound {Q : Nat} (hQ : ¬ Q < 2 ^ 126) : 1 ≤ Security.Membership.ksBound Q := by
  have hQ' : (2 : Rat) ^ 126 ≤ Q := by exact_mod_cast Nat.le_of_not_lt hQ
  unfold Security.Membership.ksBound
  have h1 : 1 ≤ ((Q : Rat) + 2 ^ 33) / 2 ^ 126 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg h1 (by positivity)) ?_
  unfold LeanPcs.extractionBound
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
  · rw [Pr_experiment adversary, ← bounds_eq Q]
    refine (Rpm.Pr_mono _ fun o hb ↦ break_imp ing pcsExt hb).trans ?_
    refine (Pr_or_le _ _ _).trans ((add_le_add le_rfl (Pr_or_le _ _ _)).trans ?_)
    exact add_le_add (h.frame adversary Q hQ hQ') (add_le_add (h.pcs adversary Q hQ hQ')
      (h.chain _ _ _ _ (card_bad₁ ing) (card_bad₂ ing) (card_bad₃t ing) (card_bad₃r ing) adversary Q hQ hQ'))
  · exact (Pr_le_one _ _).trans (one_le_ksBound hQ')

end Membership.Soundness

/-- info: 'Membership.Soundness.Pr_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.Pr_le_one

/-- info: 'Membership.Soundness.one_le_ksBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.one_le_ksBound

/-- info: 'Membership.Soundness.knowledgeSoundness_of_needs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.knowledgeSoundness_of_needs

end
