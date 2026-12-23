-- New here: the reduction of simulation-extractability to knowledge soundness in the simulator's world.
module

public import Membership.Se.Taint
public import Membership.Se.Setup
public import Membership.Se.Ideal

/-!
# The reduction to knowledge soundness in the simulator's world

A simulation-extractability adversary `A` becomes a knowledge-soundness adversary (`reduction A full`): it runs the
setup again, whose calls are all answered already, and rebuilds from its log the simulator's state `P` (when `full`;
before any proof `P` is never read); then it runs `A`, keeping `P` and the simulated proofs:

* a call from a proof (`memFromProof` for one of them, in `P`) it answers itself from `P`, with its own coins;
* another call it asks, and steps `P` by the answer (`stepW`);
* a requested proof it makes itself from `P` (`fakeProof`), with its own coins.

In the knowledge-soundness experiment in the simulator's world (`idealExperiment`), the simulator's state is the
public part of `P` (`Inv`), so every call `A` makes, and every call of the frame check that no proof programmed, is
answered as in the simulation-extractability experiment; the calls recorded are the same but for coins and the
setup's calls asked again, which leanPCS's extractor ignores (`PcsUse.pcsExtractor_insert`). So `A` wins with
probability at most the knowledge-soundness adversary's (**`se_le_ideal`**), which makes the setup's calls and `A`'s.
-/

@[expose] public section

set_option warningAsError false -- WIP

namespace Membership.Se

open OracleComp OracleSpec LeanPcs.Zk.Masked Membership.Zk.Compose
open Spec.Membership (Statement Proof)
open Security.Membership (SeQuery SeAdversary SeState SeOutcome Simulable seModel seAnswer seExperiment
  BreaksSimExtractability BreaksKnowledgeSoundness)
open Security.Frame (recorded)
open Rpm.Free (AllLeaves AllQueries)

/-! ## The reduction -/

/-- **The reduction's state**: its copy of the simulator's state, and the proofs it made, each with the states before
and after. -/
structure RState where
  world : MemWorld
  proofs : List (MemWorld × MemWorld)

/-- A call from one of the reduction's proofs, in its copy. -/
def RState.fromProofs (b : RState) (q : Rpm.PermutationQuery) : Bool :=
  b.proofs.any fun p ↦ memFromProof p.1 p.2 b.world q

open Classical in
/-- **The reduction's answers to the adversary**: a coin asked; a call from a proof answered from its copy with its
own coins; another call asked, its copy stepped by the answer; a requested proof made on its copy with its own coins,
or `none` for a statement not `Simulable`. -/
noncomputable def rAnswer : (q : SeQuery) → StateT RState Rpm.Comp q.Answer
  | .model (.coin n) => fun b ↦ (fun r ↦ (r, b)) <$> (Rpm.Free.ask (Rpm.Query.coin n) : Rpm.Comp (Fin (n + 1)))
  | .model (.permutation q) => fun b ↦
    if b.fromProofs q then
      (fun r ↦ (r.1, { b with world := r.2 })) <$> Rpm.liftCoins (simulator.answer b.world q)
    else
      (fun a ↦ (a, { b with world := stepW b.world (toLanes q) (LeanPcs.state320Equiv a) })) <$>
        (Rpm.Free.ask (Rpm.Query.permutation q) : Rpm.Comp LeanVM.Semantics.KeccakState)
  | .simulate statement => fun b ↦
    if Simulable statement then
      (fun r ↦ (r.1, ⟨r.2, b.proofs ++ [(b.world, r.2)]⟩)) <$> Rpm.liftCoins (simulator.prove b.world statement)
    else pure (none, b)

/-- **The reduction**: when `full`, the setup run again and the simulator's state rebuilt from its log; then the
adversary, answered by `rAnswer`. -/
noncomputable def reduction (adversary : SeAdversary) (full : Bool) : Security.Membership.Adversary := fun index ↦ do
  let world ← if full then (fun r ↦ replayLog MemWorld.start r.2) <$> Security.Membership.setup
    else pure MemWorld.start
  Prod.fst <$> ((adversary index).interp rAnswer).run ⟨world, []⟩

/-- **The queries the reduction answers in its run**: every one, or, when not `full`, no request for a proof. -/
def SeGood (full : Bool) : SeQuery → Prop
  | .model _ => True
  | .simulate _ => full = true

/-- **Simulation-extractability's experiment is no likelier to be won than knowledge soundness's in the simulator's
world is broken by the reduction**, when the adversary asks for proofs only if `full`. -/
theorem se_le_ideal (adversary : SeAdversary) (full : Bool)
    (hgood : ∀ index, (adversary index).AllQueries (SeGood full)) :
    Rpm.Pr (seExperiment simulator adversary) (BreaksSimExtractability Soundness.membershipExtractor) ≤
      Rpm.Pr (idealExperiment (reduction adversary full))
        (BreaksKnowledgeSoundness Soundness.membershipExtractor) := by
  sorry

/-- **The reduction's calls**: the adversary's, and the setup's when `full`. -/
theorem reduction_budget {adversary : SeAdversary} {Q : Nat}
    (hQ : ∀ index, (adversary index).QueryCostAtMost Security.Membership.SeQuery.callCost Q) (full : Bool) :
    Soundness.Budget (reduction adversary full) (Q + if full then 5 * 2 ^ 19 + 24 else 0) := by
  sorry

end Membership.Se

end
