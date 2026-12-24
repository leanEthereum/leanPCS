-- New here: the completeness experiment's calls (`ExpCost`), from the phases' costs.
module

public import Pi1.Complete.Bad.Reduce
public import Pi1.Complete.Phase.Facts
public import Pi1.Sound.Inst.Cost

/-!
# The experiment's calls

The staged experiment is the game of `C1`'s opening (`expS_eq1` at the phases' facts `phaseFacts`): the setup's
commitment and the adversary's choice (`pre1`), `C1`'s commitment, the prover up to the batch's point (`mid1`), `C1`'s
opening, then `C2`'s and the setup's openings and π1's check (`rest1`: the verifier, at most `2^8 + 2` calls,
`Pi1.Sound.Inst.verifierCost`, and leanPCS's verifier on the three openings, at most `verifierCallBound` each). Each
commitment makes at most `2^25` calls and each opening at most `2^31` (`shapes_facts`, `phaseFacts`'s `C2`), so the
experiment makes at most `Q + 2^34` calls for an adversary of `Q` (**`expCost : ExpCost (2 ^ 34)`**).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Bad

open OracleComp OracleSpec LeanVM.Semantics LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1
open Membership.Completeness (CostE costE_bind costE_lift costE_pure costE_throw costE_mono costE_someOr AlwaysOk
  alwaysOk_bind alwaysOk_lift alwaysOk_true alwaysOk_pure alwaysOk_throw costE_bind_always mergeE)
open LeanPcs.Zk.Masked.Calls (commitCost openCost)

/-- The setup's opening makes at most `2^31` calls. -/
theorem openCost_setup (s : Shape) (hs : s ∈ Security.Pi1.shapes) :
    openCost LeanVM.Prover.grindTries (setupShape s) ≤ 2 ^ 31 := by
  simp only [Security.Pi1.shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · rw [setupShape_reference]; exact openCost_23
  · rw [setupShape_bench8]; exact openCost_23

/-- `C2`'s shape valid and its opening within `2^31` calls on every value of the prover up to the batch's point. -/
theorem alwaysOk_mid1 (deployment : Deployment) (hd : deployment.shape ∈ shapes) (x : B1)
    (hx : TraceIn deployment.shape x.2.1.publicInput x.2.2) (c1com : LeanPcs.Commitment) :
    AlwaysOk (mid1 deployment x c1com) fun p ↦ (c2Shape deployment.shape p.1.c2).Valid ∧
      openCost LeanVM.Prover.grindTries (c2Shape deployment.shape p.1.c2) ≤ 2 ^ 31 := by
  unfold mid1
  refine alwaysOk_bind (alwaysOk_true _) fun f _ ↦ ?_
  refine alwaysOk_bind (alwaysOk_true _) fun seed _ ↦ ?_
  refine alwaysOk_bind (alwaysOk_lift _ (phaseFacts.c2Valid _ hd _ _ _ _ _ _ hx)) fun r hr ↦ ?_
  rcases r with ⟨_ | ⟨c2, alphas, beta⟩, ch⟩
  · exact alwaysOk_throw _ _
  · obtain ⟨hv, -, ho⟩ := hr c2 alphas beta rfl
    refine alwaysOk_bind (alwaysOk_true _) fun c2c _ ↦ ?_
    refine alwaysOk_bind (alwaysOk_true _) fun r' _ ↦ ?_
    rcases r' with ⟨_ | ⟨order, point⟩, ch'⟩
    · exact alwaysOk_throw _ _
    · exact alwaysOk_pure ⟨hv, ho⟩

/-- **π1's check makes at most `2^8 + 2` calls and `verifierCallBound` an opening.** -/
theorem acceptsG_cost (deployment : Deployment) (hd : deployment.shape ∈ shapes) (commitment : LeanPcs.Commitment)
    (attempt : Attempt) (hpi : attempt.publicInput.length = 32) :
    (acceptsG Rpm.queryPermutation deployment commitment attempt).QueryCostAtMost Rpm.permutationCallCost
      ((2 ^ 8 + 2) + attempt.openings.length * LeanPcs.verifierCallBound) := by
  unfold acceptsG
  refine Membership.Soundness.cost_bind (Pi1.Sound.Inst.verifierCost _ hd _ _ _ hpi) fun o ↦ ?_
  rcases o with _ | claims
  · exact trivial
  · rw [← Nat.add_zero (attempt.openings.length * _)]
    exact Membership.Soundness.cost_bind (Membership.Soundness.cost_mapM _ _ fun op _ ↦
      PcsUse.verifyBytesWith_cost _ _ _) fun _ ↦ trivial

/-- After `C1`'s opening: at most `2^31` calls for each of `C2`'s and the setup's openings and `2^8 + 2 + 3 ·
verifierCallBound` for the check. -/
theorem rest1_cost (deployment : Deployment) (hd : deployment.shape ∈ shapes) (x : B1)
    (hx : TraceIn deployment.shape x.2.1.publicInput x.2.2) (c1 : LeanPcs.Prover.Committed (shape1 x))
    (p : Mid1 deployment.shape × Vector E (shape1 x).n)
    (hp : (c2Shape deployment.shape p.1.c2).Valid ∧
      openCost LeanVM.Prover.grindTries (c2Shape deployment.shape p.1.c2) ≤ 2 ^ 31) (o : Option Bytes) :
    CostE (rest1 deployment x c1 p o) (2 ^ 31 + (2 ^ 31 + ((2 ^ 8 + 2) + 3 * LeanPcs.verifierCallBound))) := by
  unfold rest1
  refine costE_bind (costE_lift (Membership.Soundness.cost_mono (openingWith_cost hp.1 _ _) hp.2)) fun o2 ↦ ?_
  refine costE_bind (costE_lift (Membership.Soundness.cost_mono
    (openingWith_cost (shapes_facts _ hd).2.1 _ _) (openCost_setup _ hd))) fun o3 ↦ ?_
  split
  · unfold frameS
    rw [← Nat.add_zero ((2 ^ 8 + 2) + 3 * LeanPcs.verifierCallBound)]
    exact costE_bind (costE_lift (acceptsG_cost deployment hd _ _ hx.2.2.2)) fun _ ↦ costE_pure _ _
  · exact costE_throw _ _

/-- **The experiment's calls**: at most `Q + 2^34`. -/
theorem expCost : ExpCost (2 ^ 34) := by
  intro deployment hd adversary Q hQ
  have hf := shapes_facts _ hd
  have h : CostE (expS deployment adversary)
      ((commitCost (setupShape deployment.shape) + Q) + (2 ^ 25 + ((commitCost (setupShape deployment.shape) +
        (2 + (2 ^ 11 + (2 ^ 31 + (2 ^ 12 + 0))))) + (2 ^ 31 +
          (2 ^ 31 + (2 ^ 31 + ((2 ^ 8 + 2) + 3 * LeanPcs.verifierCallBound))))))) := by
    rw [expS_eq1 phaseFacts]
    unfold openingGameD
    refine costE_bind_always (pre1_cost deployment hQ) (alwaysOk_pre1 phaseFacts deployment adversary)
      fun x hx ↦ ?_
    have hv1 : (shape1 x).Valid := by simpa only [shape1, hx.1] using hf.1
    refine costE_bind (costE_mono (costE_someOr (PcsUse.commit_cost' _ _) _) (by
      simpa only [shape1, hx.1] using hf.2.2.2.1)) fun c ↦ ?_
    refine costE_bind_always (mid1_cost phaseFacts deployment hd x hx.2 c.commitment)
      (alwaysOk_mid1 deployment hd x hx.2 c.commitment) fun p hp ↦ ?_
    refine costE_bind (costE_lift (Membership.Soundness.cost_mono (PcsUse.prove_cost' hv1 c p.2) (by
      simpa only [shape1, hx.1] using hf.2.2.2.2))) fun o ↦ ?_
    exact rest1_cost deployment hd x hx.2 c p hp o
  have hc : (expI deployment adversary).QueryCostAtMost Rpm.permutationCallCost (Q + 2 ^ 34) := by
    unfold expI
    refine Membership.Soundness.cost_map _ (Membership.Soundness.cost_mono h ?_)
    have h1 := hf.2.2.1
    have h2 : LeanPcs.verifierCallBound = 2 ^ 15 - 2 := rfl
    rw [h2]
    omega
  exact (Rpm.queryCostAtMost_permutationCallCost_iff _ _).1 hc

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.expCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.expCost
