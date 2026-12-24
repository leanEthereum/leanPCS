module

public import Recursion.Complete.Zero

/-!
# The recursion's completeness, from the honest run's bound

A choice in scope whose honest frame is rejected is one of (on the traced experiment, `expT_eq`):

* π1's honest run failed on its own (`pi1Fails`), the term `Security.Recursion.Completeness` keeps apart;
* π2's proof not made, or the frame check's `α` degenerate: **`Needs`**, at most `bound Q`;
* neither, which never happens (`zero`).

**`completeness_of_needs`**: `CompletenessWith .values bound`, given `Needs bound` (below `2^200` calls, `bound` at least
`1` past it), the witness's and the algebra's facts, `Pi1Honest` and `Deployed`.
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics
open Security.Recursion

/-- **The honest run's stops and degenerate challenges**: a choice in scope, π1's honest run not failing on its own, and
π2's proof not made or the frame check's `α` degenerate. -/
def Stopped (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (o : TOut) : Prop :=
  o.choice.Valid d program ∧ o.pi1Fails = false ∧
    (o.made = false ∨ ∃ h, o.head = some h ∧ h.alpha ∈ Pi2.Complete.alphaBad o.circuit)

/-- **What the PCS layer must bound** for a fold at a bound `bound`: the honest run's stops and degenerate challenges,
below `2^200` calls of the adversary. -/
def NeedsF (F : Fold) (bound : ℕ → ℚ) : Prop :=
  ∀ d ∈ deployments F, ∀ (program : Spec.KeccakVm.Program) (adversary : Setup → Rpm.Comp CompletenessChoice)
    (Q : ℕ), (∀ st, (adversary st).QueryCostAtMost Rpm.permutationCallCost Q) → Q < 2 ^ 200 →
    Rpm.Pr (Rpm.run (expT d program adversary)) (Stopped d program) ≤ bound Q

/-- `NeedsF` at D8t. -/
abbrev Needs (bound : ℕ → ℚ) : Prop := NeedsF .values bound

/-- **The recursion's completeness of a fold, from the honest run's bound.** -/
theorem completeness_of_needsF {F : Fold} (hw : Pi2.Complete.WitnessFacts F) (ha : AlgebraClaims F)
    (hnz : WitnessNonzero F) (hp : Pi1Honest) (hd : Deployed F) {bound : ℕ → ℚ} (hn : NeedsF F bound) (hbig : ∀ Q, 2 ^ 200 ≤ Q → 1 ≤ bound Q) :
    CompletenessWith F bound := by
  intro d hdd program adversary Q hQ
  rw [expT_eq hp, PcsUse.Pr_run_map, PcsUse.Pr_run_map]
  simp only
  by_cases hQs : Q < 2 ^ 200
  · have hev : ∀ o : TOut, o.choice.Valid d program ∧ o.accepted = false →
        Stopped d program o ∨ Zero d program o ∨ (o.choice.Valid d program ∧ o.pi1Fails = true) := by
      intro o ⟨hv, hr⟩
      cases hf : o.pi1Fails
      · cases hm : o.made
        · exact Or.inl ⟨hv, hf, Or.inl hm⟩
        · by_cases ha' : ∃ h, o.head = some h ∧ h.alpha ∈ Pi2.Complete.alphaBad o.circuit
          · exact Or.inl ⟨hv, hf, Or.inr ha'⟩
          · exact Or.inr (Or.inl ⟨hv, hm, hf, fun h hh hb ↦ ha' ⟨h, hh, hb⟩, hr⟩)
      · exact Or.inr (Or.inr ⟨hv, rfl⟩)
    refine (PcsUse.Pr_run_mono _ hev).trans ((PcsUse.Pr_run_or_le _ _ _).trans ?_)
    refine add_le_add (hn d hdd program adversary Q hQ hQs) ((PcsUse.Pr_run_or_le _ _ _).trans ?_)
    rw [zero hw ha hnz hp hd hdd program adversary Q hQ hQs, zero_add]
  · refine (Membership.Completeness.Pr_run_le_one _ _).trans ?_
    have h1 := hbig Q (Nat.le_of_not_lt hQs)
    have h2 := PcsUse.Pr_run_nonneg (expT d program adversary)
      (fun o ↦ o.choice.Valid d program ∧ o.pi1Fails = true)
    linarith

/-- **The recursion's completeness at D8t, from the honest run's bound.** -/
theorem completeness_of_needs (hw : Pi2.Complete.WitnessFacts .values) (ha : Pi2.Complete.AlgebraFacts .values)
    (hp : Pi1Honest) (hd : Deployed .values) {bound : ℕ → ℚ} (hn : Needs bound) (hbig : ∀ Q, 2 ^ 200 ≤ Q → 1 ≤ bound Q) :
    CompletenessWith .values bound :=
  completeness_of_needsF hw (algebraClaims_values ha) witnessNonzero_values hp hd hn hbig

/-- Security's bound reaches `1` past `2^200` calls. -/
theorem completenessBound_big {fold : Fold} (Q : ℕ) (hQ : 2 ^ 200 ≤ Q) : 1 ≤ completenessBound fold Q := by
  unfold completenessBound
  have hq : (2 : ℚ) ^ 200 ≤ Q := by exact_mod_cast hQ
  have h1 : (1 : ℚ) ≤ ((Q : ℚ) + 2 ^ 35) / 2 ^ 160 := by
    rw [le_div_iff₀ (by positivity)]
    have : (2 : ℚ) ^ 160 ≤ 2 ^ 200 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have : (0 : ℚ) ≤ 2 ^ 35 := by positivity
    linarith
  have h2 : (0 : ℚ) ≤ ((Q : ℚ) + 2 ^ 35) ^ 2 / 2 ^ 250 := by positivity
  have h3 : (0 : ℚ) ≤ (fold.ownClaims : ℚ) * LeanPcs.completenessBound (Q + 2 ^ 35) := by
    unfold LeanPcs.completenessBound; positivity
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg h1 h2) h3

/-- **`Security.Recursion.Completeness` at D8t**, given the honest run's bound at Security's bound (`Needs`), the
witness's and the algebra's facts, `Pi1Honest` and `Deployed`. -/
theorem completeness_of (hw : Pi2.Complete.WitnessFacts .values) (ha : Pi2.Complete.AlgebraFacts .values)
    (hp : Pi1Honest) (hd : Deployed .values) (hn : Needs (completenessBound .values)) :
    Security.Recursion.Completeness .values :=
  (completeness_iff .values).2 (completeness_of_needs hw ha hp hd hn completenessBound_big)

end Recursion.Complete

/-- info: 'Recursion.Complete.completeness_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.completeness_of

/-- info: 'Recursion.Complete.completeness_of_needs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.completeness_of_needs

/-- info: 'Recursion.Complete.completeness_of_needsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.completeness_of_needsF

end
