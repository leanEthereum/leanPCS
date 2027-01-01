module

public import LeanPCS.Spec.Membership.Contract
public import LeanPCS.Spec.Membership.Prover
public import LeanPCS.Spec.LeanPcs.Prover
public import LeanPCS.Spec.Frame.Oracle

/-!
# The contracts are the verifiers, and the model is the deployment

Each deployed PIOP contract computes its verifier's function on every input: the statement, or a revert where the
verifier rejects (`ContractIsVerifier`). And each verifier the games run over the random permutation is, with
Keccak-f[1600] itself and the deployed constants, the deployed verifier, and each deployed constant is what the games'
honest setups commit with Keccak-f[1600] (`MembershipModelIsDeployed`; the chain's is
`Security.Middle.ModelIsDeployed`), so that the games of `Security.Membership` and `Security.Middle` are about the
contracts.
-/

@[expose] public section

namespace LeanPCS.Security.Contracts

open Spec Spec.Field

/-- A contract is a verifier: equal on every input. -/
def ContractIsVerifier (contract verifier : Bytes → Option Bytes) : Prop := ∀ input, contract input = verifier input

/-- Membership's contract is its verifier. -/
def MembershipContractIsVerifier : Prop :=
  ContractIsVerifier Spec.Membership.contract Spec.Membership.verifyFrame

/-- Commitments are equal when their roots are. (`Spec` derives none for
`Spec.LeanPcs.Commitment`; should it ever, this instance goes.) -/
instance : DecidableEq Spec.LeanPcs.Commitment := fun a b ↦
  decidable_of_iff (a.root = b.root) (by cases a; cases b; simp)

/-- **leanPCS's honest commitment with Keccak-f[1600]** of words at a shape (`Spec.LeanPcs.Prover.commit`, as the games'
setups commit over the random permutation, `Frame.honestCommitment`); none if leanPCS has no such shape. -/
def keccakCommitment (shape : Spec.LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) : Option Spec.LeanPcs.Commitment :=
  (Id.run (Spec.LeanPcs.Prover.commit Spec.Frame.keccakPermutation shape words)).map (·.commitment)

/-- **The deployed index commitment is the honest one**: leanPCS's commitment with Keccak-f[1600] of the words the
game's setup commits (`Security.Membership.setup`: the index's, `2^24` words). -/
def MembershipIndexIsDeployed : Prop :=
  keccakCommitment Spec.Membership.indexShape (Spec.Membership.indexWords ()) =
    some Spec.Membership.Data.indexCommitment

/-- `MembershipIndexIsDeployed` decided (`membershipIndexCheck_iff`), a function of `()` so that no program importing
this module evaluates it when it starts. -/
def membershipIndexCheck (_ : Unit) : Bool :=
  decide (keccakCommitment Spec.Membership.indexShape (Spec.Membership.indexWords ()) =
    some Spec.Membership.Data.indexCommitment)

theorem membershipIndexCheck_iff : membershipIndexCheck () = true ↔ MembershipIndexIsDeployed := decide_eq_true_iff

/-- **Membership's model is its verifier**: the deployed index commitment is the game's setup's with Keccak-f[1600]
(`MembershipIndexIsDeployed`), and with Keccak-f[1600] and that commitment the verifier over a permutation returns the
claims whose `pcs_statement` the deployed verifier returns, on every input. The first conjunct is a fact about data,
evaluated (`EipFormal.MembershipHypotheses.index`), the second proved. -/
def MembershipModelIsDeployed : Prop :=
  MembershipIndexIsDeployed ∧ ∀ input, Spec.Membership.verifyFrame input =
    (Id.run (Spec.Membership.verifyFrameWith Spec.Frame.keccakPermutation Spec.Membership.Data.indexCommitment
      input)).map Spec.Frame.pcsStatement

end LeanPCS.Security.Contracts

end
