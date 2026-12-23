-- New here: simulation-extractability's experiment against knowledge soundness's in the simulator's world.
module

public import Membership.Se.Reduction

/-!
# The two experiments coupled

The simulation-extractability experiment and knowledge soundness's in the simulator's world with the reduction
(`reduction`), run side by side: the same setup; then the adversary's queries, the reduction's copy of the
simulator's state the first experiment's own, the second experiment's simulator's state its public part (`Inv`),
coupled query by query (`PcsUse.Pr_interp_le`); then the frame check, coupled until a call reads what a proof
programmed, which the first experiment's win excludes. The recorded calls differ by coins and the setup's calls asked
again, which the extractor ignores (**`se_le_ideal`**).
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

/-- **Simulation-extractability's experiment is no likelier to be won than knowledge soundness's in the simulator's
world is broken by the reduction**, when the adversary asks for proofs only if `full`. -/
theorem se_le_ideal (adversary : SeAdversary) (full : Bool)
    (hgood : ∀ index, (adversary index).AllQueries (SeGood full)) :
    Rpm.Pr (seExperiment simulator adversary) (BreaksSimExtractability Soundness.membershipExtractor) ≤
      Rpm.Pr (idealExperiment (reduction adversary full))
        (BreaksKnowledgeSoundness Soundness.membershipExtractor) := by
  sorry

end Membership.Se

end
