-- New here: the provers' coupling at a fixed permutation.
module

public import Membership.Zk.Compose.Real.Pure

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace Membership.Zk.Compose

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked LeanPcs.Prover Spec.Membership
open LeanVM.Prover (grindTries)

theorem proverCoupling_test (σ : Equiv.Perm KeccakState) (st : Statement) (w : Witness) :
    RelTriple (atPerm σ (deployedF st w)) (atPerm σ (maskedRpm st w)) fun pb r ↦ pb.2 = true ∨ r = some pb.1 := by
  rw [atPerm_deployedF, atPerm_maskedRpm]
  unfold proveCellsHF proveCellsHFAt maskedProverWith prefixWith
  simp only [commitH_pure, proveH_pure, maskedCommitH_pure, zkProveStopH_pure, alphaWith_pure, claimsWith_pure,
    indexOpenWith_pure, initWith_pure, sampleWith_pure, verifyWith_pure, oodBad_pure, openBad_pure, pure_bind,
    bind_assoc, wMasksWith_atPerm, tMasksWith_atPerm]
  done

end Membership.Zk.Compose

end
