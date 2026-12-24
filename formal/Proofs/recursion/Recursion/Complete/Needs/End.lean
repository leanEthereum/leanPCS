module

public import Recursion.Complete.Needs.Open
public import Recursion.Complete.Needs.ChainProb

/-!
# The staged experiment's calls, and the recursion's completeness

**`costN`**: the staged experiment makes at most `Q + 2^35` calls (`CostN`, what the chain's bound takes): before π2's
prover (`pre0_cost`), the label's hash, the three commitments (`2^30` each), the channel (`midWQ_cost`, `tailQ_cost`),
the verifier (`verify_cost`), the three openings (`2^31` each) and the frame check (`checkT_cost`: π2's verifier and
leanPCS's on π1's three openings and π2's three). **`completeness_holds`**: the recursion's completeness at D8t at
`proposedBound`, from the witness's and the algebra's facts, `Pi1Honest` and `Deployed`: `Needs` with its three bounds
proved (`openNeeds`, `chainNeeds_of`, `neverNeeds`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

-- π1's recording and π2's layout are data the games only name: elaboration never unfolds them.
attribute [local irreducible] Spec.Pi1.record Spec.Recursion.layoutAt

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics
open Security.Recursion
open PcsUse (Always always_bind always_pure always_map)
open PcsUse.Honest (someOr mergeE AlwaysE AlwaysOk CostE costE_bind costE_lift costE_pure costE_throw
  costE_mono costE_bind_always costE_someOr alwaysOk_bind alwaysOk_lift alwaysOk_pure alwaysOk_throw)
open PcsUse.Chain (cost_bind cost_pure cost_map cost_mono cost_bind_always)

-- The programs' predicates, kept folded: elaborating against them would unfold the programs.
attribute [local irreducible] PcsUse.Always PcsUse.Honest.AlwaysE Rpm.Free.QueryCostAtMost

variable (d : Spec.Recursion.Deployment)

/-- The frame check's calls on at most six openings. -/
abbrev checkCalls : ℕ := 2 ^ 6 + (6 * LeanPcs.verifierCallBound + 0)

/-- **The frame check's calls**: π2's verifier, then leanPCS's on each opening. -/
theorem checkT_cost {F : Fold} (hd : Deployed F) (hdd : d ∈ deployments F) (st : Setup) (att : Security.Frame.Attempt)
    (hl : att.openings.length ≤ 6) :
    (checkTWith Rpm.queryPermutation d st att).QueryCostAtMost Rpm.permutationCallCost checkCalls := by
  have hreads : (instanceAt d st).spec.reads = [.hash, .hash, .hash] := hd.reads d hdd st.pi1
  have hs : Pi2.Sound.Shaped F (instanceAt d st) := ⟨hreads, hd.fold d hdd st.pi1, hd.logRow d hdd st.pi1⟩
  unfold checkTWith
  split
  · rename_i input statement _ _
    have hv : (verifyTWith Rpm.queryPermutation (instanceAt d st) (input.take claimBytesLen)
        (input.drop claimBytesLen)).QueryCostAtMost Rpm.permutationCallCost (2 ^ 6) := by
      have e := Pi2.Sound.reduceOf_eq hs input
      unfold reduceOf at e
      rw [verifyWith_eq] at e
      have h2 : ((·.map Prod.snd) <$> verifyTWith Rpm.queryPermutation (instanceAt d st) (input.take claimBytesLen)
          (input.drop claimBytesLen)).QueryCostAtMost Rpm.permutationCallCost (2 ^ 6) := by
        rw [e]
        exact cost_map _ (Pi2.Sound.reduceF_cost _ _ _)
      exact (LeanPcs.queryCostAtMost_map _ _ _ _).1 h2
    refine cost_bind hv fun o ↦ ?_
    match o with
    | none => exact cost_pure _ _
    | some (head, reduced) =>
      dsimp only
      split
      · rw [← Nat.add_zero (6 * LeanPcs.verifierCallBound + 0)]
        refine cost_bind ?_ fun _ ↦ cost_pure _ 0
        unfold Spec.Frame.blockProvesWith
        refine cost_bind (cost_mono (PcsUse.Chain.cost_mapM _ _ fun o _ ↦
          PcsUse.verifyBytesWith_cost _ _ _) (Nat.mul_le_mul_right _ hl)) fun _ ↦ cost_pure _ _
      · exact cost_pure _ _
  · exact cost_pure _ _

/-- What the run holds before π2's prover, and π1's proof's three openings. -/
def PreOk3 (b : B0) : Prop := PreOk b ∧ b.2.2.1.openings.length = 3

theorem alwaysOk_pre0_three (hp : Pi1Honest) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) : AlwaysOk (pre0 d program adversary) PreOk3 := by
  unfold pre0
  refine alwaysOk_bind (alwaysOk_lift _ (PcsUse.Chain.always_true _)) fun s _ ↦ ?_
  match s with
  | none => exact alwaysOk_bind (alwaysOk_lift _ (PcsUse.Chain.always_true _)) fun _ _ ↦ alwaysOk_throw _ _
  | some st =>
    refine alwaysOk_bind (alwaysOk_lift _ (PcsUse.Chain.always_true _)) fun choice _ ↦ ?_
    refine alwaysOk_bind (alwaysOk_lift _ (hp.three _ _ _ _ _)) fun o ho ↦ ?_
    match o with
    | none => exact alwaysOk_throw _ _
    | some pi1 =>
      dsimp only
      split
      · exact alwaysOk_throw _ _
      · rename_i publicInput hpi
        exact alwaysOk_pure ⟨hpi, ho pi1 rfl⟩

/-- π2's prover's and the frame check's calls after π1's proof. -/
abbrev after0Calls : ℕ := LeanPcs.VCalls.blocks 124 + (commitMax +
  ((LeanPcs.VCalls.blocks (32 + (120 + 64)) + LeanPcs.VCalls.blocks 32) + (commitMax +
    (tailCalls + (2 ^ 6 + (commitMax + (openMax + (openMax + (openMax +
      (checkCalls + 0))))))))))

/-- **π2's prover and the frame check**, after π1's proof. -/
theorem after0_cost {F : Fold} (hd : Deployed F) (hdd : d ∈ deployments F) (b : B0) (hb : PreOk3 b) :
    CostE (after0 d b) after0Calls := by
  have hfold : (instOf d b).spec.fold = F := hd.fold d hdd b.1.pi1
  have hrow : (instOf d b).circuit.logRow = Pi2.Sound.foldLogRow F := hd.logRow d hdd b.1.pi1
  have hcl := (Pi2.Sound.publicInputOf_spec hb.1).1
  rw [after0_eq]
  refine costE_bind_always (costE_lift (seed_cost hb.1)) (alwaysOk_lift _ (Pi2.Sound.always_keccak _))
    fun seed hs ↦ ?_
  have hok : ChanOk 120 (chan0 seed (readsOf d b)) :=
    ⟨hs, by simp only [chan0, Chan.init]; have := readsOf_length hd hdd b; omega⟩
  unfold kW
  have hF := hd.facts d hdd b.1
  refine costE_bind (costE_someOr (commitW_cost hF _) _) fun wCom ↦ ?_
  unfold kM
  refine costE_bind_always (costE_someOr (midWQ_cost wCom.commitment 120 _ hok).1 _)
    (alwaysOk_someOr _ _ (midWQ_cost wCom.commitment 120 _ hok).2) fun r1 hr1 ↦ ?_
  unfold kQ
  refine costE_bind (costE_someOr (commitQ_cost hF _) _) fun qCom ↦ ?_
  unfold kT
  refine costE_bind (costE_someOr (tailQ_costF hfold hrow (wOf d b) _ _ _ _ qCom.commitment r1.2 hr1).1 _)
    fun r2 ↦ ?_
  unfold kV
  refine costE_bind (costE_someOr (verify_cost hd hdd b.1 hcl) _) fun reduced ↦ ?_
  unfold kS
  refine costE_bind (costE_someOr (commitS_cost hF _) _) fun sCom ↦ ?_
  unfold kPW
  refine costE_bind (costE_someOr (proveW_cost hF _ _) _) fun pw ↦ ?_
  unfold kPS
  refine costE_bind (costE_someOr (proveS_cost hF _ _) _) fun ps ↦ ?_
  unfold kPQ
  refine costE_bind (costE_someOr (proveQ_cost hF _ _) _) fun pq ↦ ?_
  unfold kF
  refine costE_bind (costE_lift (checkT_cost d hd hdd b.1 _ ?_)) fun _ ↦ costE_pure _ 0
  simp only [frameOf, List.length_append, hb.2, List.length_zip, List.length_cons, List.length_nil]
  omega

/-- **The staged experiment's calls**: at most `Q + 2^35`, given `Pi1Honest` and `Deployed`, with either fold: the
setups' two commitments and π2's three (`2^30` each), π1's prover (`2^34`), π2's three openings (`2^31` each), the
channel, the verifier and the frame check (about `2^18`). -/
theorem costNF (hp : Pi1Honest) {F : Fold} (hd : Deployed F) :
    ∀ d ∈ deployments F, ∀ (program : Spec.KeccakVm.Program) (adversary : Setup → Rpm.Comp CompletenessChoice)
      (Q : ℕ), Budget adversary Q →
      (gameN d program adversary).QueryCostAtMost Rpm.permutationCallCost (Q + 2 ^ 35) := by
  intro d hdd program adversary Q hb
  have h := costE_bind_always (pre0_cost hp d hd hdd program hb.1) (alwaysOk_pre0_three d hp program adversary)
    fun b hb' ↦ after0_cost d hd hdd b hb'
  have hle : commitMax + commitMax + (Q + (2 ^ 34 + 0)) + after0Calls ≤ Q + 2 ^ 35 := by
    simp only [after0Calls, checkCalls, LeanPcs.VCalls.blocks, LeanPcs.verifierCallBound, tailCalls, commitMax,
      openMax]
    omega
  exact cost_map _ (cost_mono h hle)

/-- **The staged experiment's calls** at D8t. -/
theorem costN (hp : Pi1Honest) (hd : Deployed .values) : CostN := costNF hp hd

/-- **The recursion's completeness at D8t at `proposedBound`**, from the witness's and the algebra's facts,
`Pi1Honest` and `Deployed`: the honest run's three bounds proved (`openNeeds`, `chainNeeds_of` with `costN`,
`neverNeeds`). -/
theorem completeness_holds (hw : Pi2.Complete.WitnessFacts .values) (ha : Pi2.Complete.AlgebraFacts .values)
    (hp : Pi1Honest) (hd : Deployed .values) : CompletenessWith .values proposedBound :=
  completeness_with hw ha hp hd (openNeeds hp hd) (chainNeeds_of hd (costN hp hd)) (neverNeeds hd)

end Recursion.Complete

/-- info: 'Recursion.Complete.costNF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.costNF

/-- info: 'Recursion.Complete.costN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.costN

/-- info: 'Recursion.Complete.completeness_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.completeness_holds

end
