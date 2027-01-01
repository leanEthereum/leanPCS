module

public import Chain.Complete.Needs.Open
public import Chain.Complete.Needs.ChainProb
import Chain.Sound.View
public import Chain.Complete.Needs.Calls
public import Chain.Complete.Needs.Cost

/-!
# The staged experiment's calls

The frame check's calls and those after M's proof (`checkCalls`, `after0Calls`). The staged experiment makes at most
`Q + 2^35` calls (`costN`), and `pre0` has the facts the bounds take (`preFacts_pre0`).
-/

open LeanPCS

@[expose] public section

open Security

namespace Chain.Complete

section

open Security

open Spec Spec.Pi2
open Security.Recursion
open PcsUse (Always always_bind always_pure always_map)
open PcsUse.Honest (someOr mergeE AlwaysE AlwaysOk CostE costE_bind costE_lift costE_pure costE_throw
  costE_mono costE_bind_always costE_someOr alwaysOk_bind alwaysOk_lift alwaysOk_pure alwaysOk_throw)
open PcsUse.Chain (cost_bind cost_pure cost_map cost_mono cost_bind_always)

-- The programs' predicates, kept folded: elaborating against them would unfold the programs.
attribute [local irreducible] PcsUse.Always PcsUse.Honest.AlwaysE Rpm.Free.QueryCostAtMost

/-- The frame check's calls on at most six openings. -/
abbrev checkCalls : ℕ := 2 ^ 6 + (6 * LeanPcs.verifierCallBound + 0)

/-- π2's prover's and the frame check's calls after M's proof. -/
abbrev after0Calls : ℕ := LeanPcs.Sound.Calls.blocks 132 + (commitMax +
  (LeanPcs.Sound.Calls.blocks (40 + (120 + 40)) + (commitMax +
    (tailCalls + (2 ^ 6 + (commitMax + (openMax + (openMax + (openMax +
      (checkCalls + 0))))))))))

end

open Spec Spec.Pi2
open Security.Middle
open LeanPCS.Security.Recursion (Setup)
open PcsUse (Always always_bind always_pure always_map)
open PcsUse.Honest (someOr mergeE AlwaysE AlwaysOk CostE costE_bind costE_lift costE_pure costE_throw
  costE_mono costE_bind_always costE_someOr alwaysOk_bind alwaysOk_lift alwaysOk_pure alwaysOk_throw)
open PcsUse.Chain (cost_bind cost_pure cost_map cost_mono cost_bind_always)

-- The programs' predicates, kept folded: elaborating against them would unfold the programs.
attribute [local irreducible] PcsUse.Always PcsUse.Honest.AlwaysE Rpm.Free.QueryCostAtMost

variable {T : Target}

/-- The frame check's calls, π2's verifier, then leanPCS's on each opening. -/
theorem checkT_cost (hd : Deployed T) (st : Setup) (att : Security.Frame.Attempt) (hl : att.openings.length ≤ 6) :
    (checkTWith Rpm.queryPermutation T st att).QueryCostAtMost Rpm.permutationCallCost checkCalls := by
  unfold checkTWith
  split
  next input statement _ _ =>
    have hv : (verifyTWith Rpm.queryPermutation (T.instanceAt st) (input.take claimBytesLen)
        (input.drop claimBytesLen)).QueryCostAtMost Rpm.permutationCallCost (2 ^ 6) := by
      have e := Target.reduceFrame_eq (shaped_of hd st) input
      unfold Security.Middle.reduceFrame at e
      rw [verifyWith_eq] at e
      have h2 : ((·.map Prod.snd) <$> verifyTWith Rpm.queryPermutation (T.instanceAt st) (input.take claimBytesLen)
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

/-- π2's prover and the frame check, after M's proof. -/
theorem after0_cost (hd : Deployed T) (b : B0) (hb : PreOk b) : CostE (after0 T b) after0Calls := by
  have hfold : (instOf T b).spec.fold = T.fold := hd.fold b.setup.fixed
  have hrow : (instOf T b).circuit.logRow = Pi2.Sound.foldLogRow T.fold := hd.logRow b.setup.fixed
  have hcl := (Pi2.Sound.publicInputOf_spec hb).1
  rw [after0_eq]
  refine costE_bind_always (costE_lift (seed_cost hb))
    (alwaysOk_lift _ (Pi2.Sound.always_chainStateWith_length _))
    fun seed hs ↦ ?_
  have hok : ChanOk 120 (chan0 seed (readsOf T b)) :=
    ⟨hs, by simp only [chan0, Chan.init]; have := readsOf_length hd b; omega⟩
  unfold kW
  have hF := hd.facts b.setup
  refine costE_bind (costE_someOr (commitW_cost hF _) _) fun wCom ↦ ?_
  unfold kM
  refine costE_bind_always (costE_someOr (midWQ_cost wCom.commitment 120 _ hok).1 _)
    (alwaysOk_someOr _ _ (midWQ_cost wCom.commitment 120 _ hok).2) fun r1 hr1 ↦ ?_
  unfold kQ
  refine costE_bind (costE_someOr (commitQ_cost hF _) _) fun qCom ↦ ?_
  unfold kT
  refine costE_bind (costE_someOr (tailQ_costF hfold hrow (wOf T b) _ _ _ _ qCom.commitment r1.2 hr1).1 _)
    fun r2 ↦ ?_
  unfold kV
  refine costE_bind (costE_someOr (verify_cost hd b.setup hcl) _) fun reduced ↦ ?_
  unfold kS
  refine costE_bind (costE_someOr (commitS_cost hF _) _) fun sCom ↦ ?_
  unfold kPW
  refine costE_bind (costE_someOr (proveW_cost hF _ _) _) fun pw ↦ ?_
  unfold kPS
  refine costE_bind (costE_someOr (proveS_cost hF _ _) _) fun ps ↦ ?_
  unfold kPQ
  refine costE_bind (costE_someOr (proveQ_cost hF _ _) _) fun pq ↦ ?_
  unfold kF
  refine costE_bind (costE_lift (checkT_cost hd b.setup _ ?_)) fun _ ↦ costE_pure _ 0
  simp only [frameOf, List.length_append, Vector.length_toList, claims_zip_length]
  omega

/-- The staged experiment's calls, at most `Q + 2^35`, given `Deployed` and a run before π2's prover with its facts. -/
theorem costN (hd : Deployed T) (pre : ExceptT NOut Rpm.Comp B0) (Q : ℕ) (hpre : PreFacts T pre Q) :
    (gameN T pre).QueryCostAtMost Rpm.permutationCallCost (Q + 2 ^ 35) := by
  have h := costE_bind_always hpre.cost hpre.ok fun b hb' ↦ after0_cost hd b hb'
  have hle : commitMax + commitMax + (Q + (2 ^ 34 + 0)) + after0Calls ≤ Q + 2 ^ 35 := by
    simp only [after0Calls, checkCalls, LeanPcs.Sound.Calls.blocks, LeanPcs.verifierCallBound, tailCalls, commitMax,
      openMax]
    omega
  exact cost_map _ (cost_mono h hle)

/-- The run before π2's prover at `pre0` has the facts the bounds take, given M's honest prover's facts, a first
shape valid at leanPCS's rate and `Deployed`. -/
theorem preFacts_pre0 {d : Deployment} (hm : MiddleHonest d)
    (hv : T.shape.Valid ∧ T.shape.logInvRate = Frame.logInvRate) (hd : Deployed T) (base : StockProver)
    (a : Setup → Rpm.Comp (Input × Execution)) (Q : ℕ) (hQ : Budget a Q) (hQs : Q < 2 ^ 200) :
    PreFacts T (pre0 d T base a) Q where
  stop := alwaysE_pre0_stop d T base a
  never := alwaysE_pre0 hv.1 hd d base a
  ok := alwaysOk_pre0 d T base a
  record := alwaysR_pre0 T d base a
  cost := pre0_cost hv hd hm base hQ
  small := hQs

end Chain.Complete

end
