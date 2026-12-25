module

public import Spec.Membership.Contract
public import Spec.Membership.Prover
public import Spec.Recursion

/-!
# The contracts are the verifiers, and the model is the deployment

Each deployed PIOP contract computes its verifier's function on every input: the statement, or a revert where the
verifier rejects (`ContractIsVerifier`). And each verifier the games run over the random permutation is, with
Keccak-f[1600] itself and the deployed constants, the deployed verifier (`MembershipModelIsDeployed`,
`Pi2ModelIsDeployed`), so that the games of `Security.Membership` and `Security.Recursion` are about the contracts.
That the deployed constants themselves are the honest commitments of their words with Keccak-f[1600]
(`MembershipIndexIsDeployed` for the index) is a fact about data in no theorem: the runners `membership-data-check`
and `pi2-setup-check` evaluate it for the index and π2's setups; π1's setup commitments are not checked against their
constants.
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

/-- **π2's model is its verifier**, of a fold: with Keccak-f[1600], π2's instance the games build
(`Spec.Recursion.instanceAt`) at the reference deployment's π1 shape, the deployed program IV, π1's deployed setup
commitment and the fold's deployed setup commitment returns, on every input, the statement the deployed verifier
returns. -/
def Pi2ModelIsDeployed (fold : Spec.Pi2.Fold) : Prop :=
  ∀ input, Spec.Pi2.verifyFrame fold input =
    Id.run ((Spec.Recursion.instanceAt fold (Spec.Recursion.reference fold).pi1Shape Spec.Pi1.Data.programIv
      Spec.Pi1.Data.setupReference (Spec.Recursion.reference fold).inst.setup).verifyFrameWith
        Spec.Frame.keccakPermutation input)

/-- **The deployed index commitment is the honest one**: leanPCS's commitment of the index's words with
Keccak-f[1600]. Evaluated, not proved here. -/
def MembershipIndexIsDeployed : Prop :=
  (Id.run (LeanPcs.Prover.commit Spec.Frame.keccakPermutation Spec.Membership.indexShape
    Spec.Membership.indexWords)).map (·.commitment) = some Spec.Membership.Data.indexCommitment

end Security.Contracts

end
