module

public import Spec.Membership.Contract
public import Spec.Pi2.Contract

/-!
# The contracts are the verifiers

Each deployed PIOP contract computes its verifier's function on every input: the statement, or a revert where the
verifier rejects.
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

end Security.Contracts

end
