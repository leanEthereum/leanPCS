module

public import Recursion.Complete.Needs.Staged
public import Recursion.Complete.End

/-!
# The honest run's stops, split

On the staged experiment (`expN`, `expT_eq_expN`), a choice in scope, π1's run not failing on its own, and π2's proof
not made or the frame check's `α` degenerate (`Stopped`) is one of (`stopped_split`):

* **`OpenEv`**: an opening of π2's refused (`W`'s, the setup's, `Q`'s);
* **`ChainEv`**: π2's verifier refusing the prover's own stream, or the frame check's `α` degenerate;
* **`NeverEv`**: the setup without a commitment, π1's prover making no proof (π1's run then fails), a claim not π2's,
  a commitment not made, nothing made with no stop named, for a choice in scope.

**`needs_of`**: `Needs proposedBound` from the three events' bounds (`OpenNeeds`, `ChainNeeds`, `NeverNeeds`), and
**`completeness_with`**: the recursion's completeness at D8t at `proposedBound`, the bound of membership's form.
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics
open Security.Recursion
open Membership.Completeness (mergeE)

/-- **The bound of the honest run's stops and degenerate challenges** at `Q` calls of the adversary: the chain's
degenerate challenges `(Q + 2^34) / 2^160 + (Q + 2^34)² / 2^250` and leanPCS's completeness for π2's three openings,
`2^34` bounding the setups', the provers' and the frame check's calls (membership's form, `needsBound`). -/
def proposedBound (Q : ℕ) : ℚ :=
  ((Q : ℚ) + 2 ^ 34) / 2 ^ 160 + ((Q : ℚ) + 2 ^ 34) ^ 2 / 2 ^ 250 + 3 * LeanPcs.completenessBound (Q + 2 ^ 34)

/-! ## The three events -/

/-- **An opening of π2's refused.** -/
def OpenEv (o : NOut) : Prop := o.stop = some .wProve ∨ o.stop = some .sProve ∨ o.stop = some .qProve

/-- **The chain's degenerate events**: a choice in scope, π1's run not failing, and π2's verifier refusing the
prover's own stream or the frame check's `α` degenerate. -/
def ChainEv (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (o : NOut) : Prop :=
  o.out.choice.Valid d program ∧ o.out.pi1Fails = false ∧
    (o.stop = some .verify ∨ (o.stop = none ∧ ∃ h, o.out.head = some h ∧ h.alpha ∈ Pi2.Complete.alphaBad o.out.circuit))

/-- **The stops that never happen**, for a choice in scope with π1's run not failing: the setup without a commitment,
π1's prover making no proof (it fails π1's run), a claim not π2's, a commitment not made, or nothing made with no
stop named. -/
def NeverEv (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (o : NOut) : Prop :=
  o.out.choice.Valid d program ∧ o.out.pi1Fails = false ∧
    (o.stop = some .setup ∨ o.stop = some .pi1 ∨ o.stop = some .scope ∨ o.stop = some .commit ∨
      (o.stop = none ∧ o.out.made = false))

/-- The staged experiment's outcomes. -/
abbrev gameN (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) : Rpm.Comp NOut :=
  mergeE <$> (expN d program adversary).run

/-- An adversary of at most `Q` calls, below `2^200`. -/
def Budget (adversary : Setup → Rpm.Comp CompletenessChoice) (Q : ℕ) : Prop :=
  (∀ st, (adversary st).QueryCostAtMost Rpm.permutationCallCost Q) ∧ Q < 2 ^ 200

/-- **π2's openings refused**, for a fold: at most leanPCS's completeness bound each. -/
def OpenNeedsF (F : Fold) : Prop :=
  ∀ d ∈ deployments F, ∀ (program : Spec.KeccakVm.Program) (adversary : Setup → Rpm.Comp CompletenessChoice)
    (Q : ℕ), Budget adversary Q →
    Rpm.Pr (Rpm.run (gameN d program adversary)) OpenEv ≤ 3 * LeanPcs.completenessBound (Q + 2 ^ 34)

/-- **The chain's degenerate events**, for a fold: at most `(Q + 2^34) / 2^160 + (Q + 2^34)² / 2^250`. -/
def ChainNeedsF (F : Fold) : Prop :=
  ∀ d ∈ deployments F, ∀ (program : Spec.KeccakVm.Program) (adversary : Setup → Rpm.Comp CompletenessChoice)
    (Q : ℕ), Budget adversary Q →
    Rpm.Pr (Rpm.run (gameN d program adversary)) (ChainEv d program) ≤
      ((Q : ℚ) + 2 ^ 34) / 2 ^ 160 + ((Q : ℚ) + 2 ^ 34) ^ 2 / 2 ^ 250

/-- **The stops that never happen**, for a fold, have probability zero. -/
def NeverNeedsF (F : Fold) : Prop :=
  ∀ d ∈ deployments F, ∀ (program : Spec.KeccakVm.Program) (adversary : Setup → Rpm.Comp CompletenessChoice)
    (Q : ℕ), Budget adversary Q → Rpm.Pr (Rpm.run (gameN d program adversary)) (NeverEv d program) = 0

/-- `OpenNeedsF` at D8t. -/
abbrev OpenNeeds : Prop := OpenNeedsF .values

/-- `ChainNeedsF` at D8t. -/
abbrev ChainNeeds : Prop := ChainNeedsF .values

/-- `NeverNeedsF` at D8t. -/
abbrev NeverNeeds : Prop := NeverNeedsF .values

/-- **The honest run's stops split** in the three events. -/
theorem stopped_split (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (o : NOut)
    (h : Stopped d program o.out) : OpenEv o ∨ ChainEv d program o ∨ NeverEv d program o := by
  obtain ⟨hv, hf, hm⟩ := h
  rcases hs : o.stop with _ | s
  · rcases hm with hm | hm
    · exact Or.inr (Or.inr ⟨hv, hf, Or.inr (Or.inr (Or.inr (Or.inr ⟨hs, hm⟩)))⟩)
    · exact Or.inr (Or.inl ⟨hv, hf, Or.inr ⟨hs, hm⟩⟩)
  · cases s
    · exact Or.inr (Or.inr ⟨hv, hf, Or.inl hs⟩)
    · exact Or.inr (Or.inr ⟨hv, hf, Or.inr (Or.inl hs)⟩)
    · exact Or.inr (Or.inr ⟨hv, hf, Or.inr (Or.inr (Or.inl hs))⟩)
    · exact Or.inr (Or.inr ⟨hv, hf, Or.inr (Or.inr (Or.inr (Or.inl hs)))⟩)
    · exact Or.inr (Or.inl ⟨hv, hf, Or.inl hs⟩)
    · exact Or.inl (Or.inl hs)
    · exact Or.inl (Or.inr (Or.inl hs))
    · exact Or.inl (Or.inr (Or.inr hs))

set_option maxHeartbeats 2000000 in
/-- **`NeedsF` at `proposedBound`**, from the three events' bounds. -/
theorem needs_ofF {F : Fold} (hp : Pi1Honest) (ho : OpenNeedsF F) (hc : ChainNeedsF F) (hn : NeverNeedsF F) :
    NeedsF F proposedBound := by
  intro d hd program adversary Q hQ hQs
  have hb : Budget adversary Q := ⟨hQ, hQs⟩
  rw [expT_eq_expN hp, PcsUse.Pr_run_map]
  have e : ∀ P : NOut → Prop, Rpm.Pr (Rpm.run (gameN d program adversary)) P =
      Rpm.Pr (Rpm.run (expN d program adversary).run) fun a ↦ P (mergeE a) := fun P ↦ PcsUse.Pr_run_map _ _ _
  refine (PcsUse.Pr_run_mono _ fun a h ↦ stopped_split d program (mergeE a) h).trans ?_
  have s1 := PcsUse.Pr_run_or_le (expN d program adversary).run (fun a ↦ OpenEv (mergeE a))
    (fun a ↦ ChainEv d program (mergeE a) ∨ NeverEv d program (mergeE a))
  have s2 := PcsUse.Pr_run_or_le (expN d program adversary).run (fun a ↦ ChainEv d program (mergeE a))
    (fun a ↦ NeverEv d program (mergeE a))
  beta_reduce at s1 s2
  have h0 := hn d hd program adversary Q hb
  have h1 := ho d hd program adversary Q hb
  have h2 := hc d hd program adversary Q hb
  rw [e] at h0 h1 h2
  unfold proposedBound
  generalize (((Q : ℚ) + 2 ^ 34) / 2 ^ 160 + ((Q : ℚ) + 2 ^ 34) ^ 2 / 2 ^ 250) = A at h2 ⊢
  generalize 3 * LeanPcs.completenessBound (Q + 2 ^ 34) = B at h1 ⊢
  generalize Rpm.Pr (Rpm.run (expN d program adversary).run) (fun a ↦ OpenEv (mergeE a)) = x at h1 s1
  generalize Rpm.Pr (Rpm.run (expN d program adversary).run) (fun a ↦ ChainEv d program (mergeE a)) = y at h2 s2
  generalize Rpm.Pr (Rpm.run (expN d program adversary).run) (fun a ↦ NeverEv d program (mergeE a)) = z at h0 s2
  linarith

/-- **`Needs` at `proposedBound`**, from the three events' bounds (D8t). -/
theorem needs_of (hp : Pi1Honest) (ho : OpenNeeds) (hc : ChainNeeds) (hn : NeverNeeds) : Needs proposedBound :=
  needs_ofF hp ho hc hn

/-- `proposedBound` reaches `1` past `2^200` calls. -/
theorem proposedBound_big (Q : ℕ) (hQ : 2 ^ 200 ≤ Q) : 1 ≤ proposedBound Q := by
  unfold proposedBound
  have hq : (2 : ℚ) ^ 200 ≤ Q := by exact_mod_cast hQ
  have h1 : (1 : ℚ) ≤ ((Q : ℚ) + 2 ^ 34) / 2 ^ 160 := by
    rw [le_div_iff₀ (by positivity)]
    have : (2 : ℚ) ^ 160 ≤ 2 ^ 200 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have : (0 : ℚ) ≤ 2 ^ 34 := by positivity
    linarith
  have h2 : (0 : ℚ) ≤ ((Q : ℚ) + 2 ^ 34) ^ 2 / 2 ^ 250 := by positivity
  have h3 : (0 : ℚ) ≤ 3 * LeanPcs.completenessBound (Q + 2 ^ 34) := by
    unfold LeanPcs.completenessBound; positivity
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg h1 h2) h3

/-- **`proposedBound` is Security's bound**, at either fold (π2's own claims three in both). -/
theorem proposedBound_eq (F : Fold) : proposedBound = completenessBound F := by
  funext Q
  cases F <;> simp [proposedBound, completenessBound, Fold.ownClaims]

/-- **The recursion's completeness of a fold at `proposedBound`**, from the witness's and the algebra's facts,
`Pi1Honest`, `Deployed` and the three events' bounds. -/
theorem completeness_withF {F : Fold} (hw : Pi2.Complete.WitnessFacts F) (ha : AlgebraClaims F)
    (hnz : WitnessNonzero F) (hp : Pi1Honest) (hd : Deployed F) (ho : OpenNeedsF F) (hc : ChainNeedsF F)
    (hn : NeverNeedsF F) : CompletenessWith F proposedBound :=
  completeness_of_needsF hw ha hnz hp hd (needs_ofF hp ho hc hn) proposedBound_big

/-- **The recursion's completeness at D8t at `proposedBound`**, from the witness's and the algebra's facts,
`Pi1Honest`, `Deployed` and the three events' bounds. -/
theorem completeness_with (hw : Pi2.Complete.WitnessFacts .values) (ha : Pi2.Complete.AlgebraFacts .values)
    (hp : Pi1Honest) (hd : Deployed .values) (ho : OpenNeeds) (hc : ChainNeeds) (hn : NeverNeeds) :
    CompletenessWith .values proposedBound :=
  completeness_of_needs hw ha hp hd (needs_of hp ho hc hn) proposedBound_big

end Recursion.Complete

/-- info: 'Recursion.Complete.needs_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.needs_of

/-- info: 'Recursion.Complete.completeness_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.completeness_with

/-- info: 'Recursion.Complete.completeness_withF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.completeness_withF

/-- info: 'Recursion.Complete.stopped_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.stopped_split

end
