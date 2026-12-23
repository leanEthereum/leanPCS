module

public import Spec.Membership.Contract
public import Spec.Membership.Prover
public import Spec.Pi2.Oracle

/-!
# The contracts are the verifiers, and the model is the deployment

Each deployed PIOP contract computes its verifier's function on every input: the statement, or a revert where the
verifier rejects (`ContractIsVerifier`). And each verifier the games run over the random permutation is, with
Keccak-f[1600] itself and the deployed constants, the deployed verifier (`MembershipModelIsDeployed`,
`Pi2ModelIsDeployed`), so that the games of `Security.Membership` and `Security.Recursion` are about the contracts.
The deployed constants themselves are the honest commitments of their words with Keccak-f[1600]
(`MembershipIndexIsDeployed` for the index): facts about data, evaluated, not proved here.
-/

@[expose] public section

namespace Security.Contracts

open Spec

/-- A contract is a verifier: equal on every input. -/
def ContractIsVerifier (contract verifier : Bytes → Option Bytes) : Prop := ∀ input, contract input = verifier input

/-- Membership's contract is its verifier. -/
def MembershipContractIsVerifier : Prop :=
  ContractIsVerifier Spec.Membership.contract Spec.Membership.verifyFrame

/-- π2's contract of a fold is its verifier. -/
def Pi2ContractIsVerifier (fold : Spec.Pi2.Fold) : Prop :=
  ContractIsVerifier (Spec.Pi2.contract fold) (Spec.Pi2.verifyFrame fold)

/-- **Membership's model is its verifier**: with Keccak-f[1600] and the deployed index commitment, the verifier over a
permutation returns the claims whose `pcs_statement` the deployed verifier returns, on every input. -/
def MembershipModelIsDeployed : Prop :=
  ∀ input, Spec.Membership.verifyFrame input =
    (Id.run (Spec.Membership.verifyFrameWith Spec.Frame.keccakPermutation Spec.Membership.Data.indexCommitment
      input)).map Spec.Frame.pcsStatement

/-- **π2's model is its verifier**, of a fold: with Keccak-f[1600], the reference deployment's π1 shape and setup, the
deployed program IV and the fold's setup, the verifier over a permutation returns the reduction whose statement the
deployed verifier returns, on every input. -/
def Pi2ModelIsDeployed (fold : Spec.Pi2.Fold) : Prop :=
  ∀ input, Spec.Pi2.verifyFrame fold input =
    (Id.run (Spec.Pi2.verifyFrameWith Spec.Frame.keccakPermutation fold (Spec.Recursion.reference fold).pi1Shape
      Spec.Pi2.deployedProgramIv (Spec.Recursion.reference fold).pi1Setup fold.setup input)).map
        Spec.Pi2.Reduced.statement

/-- **The deployed index commitment is the honest one**: leanPCS's commitment of the index's words with
Keccak-f[1600]. Evaluated, not proved here. -/
def MembershipIndexIsDeployed : Prop :=
  (Id.run (LeanPcs.Prover.commit Spec.Frame.keccakPermutation Spec.Membership.indexShape
    Spec.Membership.indexWords)).map (·.commitment) = some Spec.Membership.Data.indexCommitment

end Security.Contracts

end
