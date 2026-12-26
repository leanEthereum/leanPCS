module

public import Spec.Membership.Contract
public import Spec.Membership.Prover
public import Spec.Recursion
public import Security.Pi1

/-!
# The contracts are the verifiers, and the model is the deployment

Each deployed PIOP contract computes its verifier's function on every input: the statement, or a revert where the
verifier rejects (`ContractIsVerifier`). And each verifier the games run over the random permutation is, with
Keccak-f[1600] itself and the deployed constants, the deployed verifier, and each deployed constant is what the games'
honest setups commit with Keccak-f[1600] (`MembershipModelIsDeployed`, `Pi1SetupsAreDeployed`, `Pi2ModelIsDeployed`),
so that the games of `Security.Membership` and `Security.Recursion` are about the contracts.
-/

@[expose] public section

namespace Security.Contracts

open Spec Spec.Field

/-- A contract is a verifier: equal on every input. -/
def ContractIsVerifier (contract verifier : Bytes → Option Bytes) : Prop := ∀ input, contract input = verifier input

/-- Membership's contract is its verifier. -/
def MembershipContractIsVerifier : Prop :=
  ContractIsVerifier Spec.Membership.contract Spec.Membership.verifyFrame

/-- π2's contract of a fold is its verifier. -/
def Pi2ContractIsVerifier (fold : Spec.Pi2.Fold) : Prop :=
  ContractIsVerifier (Spec.Pi2.contract fold) (Spec.Pi2.verifyFrame fold)

/-- Commitments are equal when their roots and out-of-domain answers are. (`Spec` derives none for
`Spec.LeanPcs.Commitment`; should it ever, this instance goes.) -/
instance : DecidableEq Spec.LeanPcs.Commitment := fun a b ↦
  decidable_of_iff (a.root = b.root ∧ a.oodValue = b.oodValue) (by cases a; cases b; simp)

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

/-- **π1's deployed setups are honest at a program**: at each deployment (`Security.Pi1.deployedSetups`: the reference
shape with `SetupRoots::REFERENCE`, the benchmark's with its proof's `F`), the program is in scope
(`Security.Pi1.Deployment.Valid`: `2^logBytecode` instructions, the last not a `JUMP`) and the deployed setup
commitment is leanPCS's commitment with Keccak-f[1600] of its setup words, as the games' setups commit them
(`Security.Pi1.setup`, `Security.Recursion.setup`). -/
def Pi1SetupsHold (program : Spec.KeccakVm.Program) : Prop :=
  ∀ p ∈ Pi1.deployedSetups, (Pi1.Deployment.mk p.1 program).Valid ∧
    keccakCommitment (Spec.Pi1.setupShape p.1) (Spec.Pi1.setupWords program p.1) = some p.2

instance (program : Spec.KeccakVm.Program) : Decidable (Pi1SetupsHold program) := by
  unfold Pi1SetupsHold; infer_instance

/-- **π1's deployed setup commitments are honest**: one program in scope (leanVM's aggregation program, the same at
both shapes) of which both are the honest commitments (`Pi1SetupsHold`). -/
def Pi1SetupsAreDeployed : Prop := ∃ program, Pi1SetupsHold program

/-- **A deployed π2 setup is the honest one**: π2's setup commitment of a deployment is leanPCS's commitment with
Keccak-f[1600] of its circuit's setup words (`σ`, `Spec.Pi2.setupWords`), evaluable on the generated circuit. -/
def Pi2SetupHolds (d : Spec.Recursion.Deployment) : Prop :=
  keccakCommitment d.inst.circuit.setupShape (Spec.Pi2.setupWords d.inst.circuit) = some d.inst.setup

instance (d : Spec.Recursion.Deployment) : Decidable (Pi2SetupHolds d) := by
  unfold Pi2SetupHolds; infer_instance

/-- **π2's circuit in the games at the reference deployment**: compiled at the reference shape, the deployed program IV
and π1's deployed setup commitment (`Spec.Recursion.circuitAt`, as `Security.Recursion.setup` compiles it). -/
def referenceCircuit (fold : Spec.Pi2.Fold) : Spec.Pi2.Circuit :=
  Spec.Recursion.circuitAt fold (Spec.Recursion.reference fold).pi1Shape Spec.Pi1.Data.programIv
    Spec.Pi1.Data.setupReference

/-- **π2's model is its verifier**, of a fold, at the reference deployment: π2's deployed setup commitment is the one
the game's setup (`Security.Recursion.setup`) commits with Keccak-f[1600] at π1's deployed setup commitment (`σ` of
the circuit compiled there, `referenceCircuit`); and with Keccak-f[1600] π2's instance the games build there
(`Spec.Recursion.instanceAt` at the reference deployment's π1 shape, the deployed program IV, π1's deployed setup
commitment and the fold's deployed setup commitment) returns, on every input, the statement the deployed verifier
returns. The first conjunct is a fact about data, evaluated (`EipFormal.RecursionHypotheses.pi2Setups`, carried to
`referenceCircuit`), the second proved. -/
def Pi2ModelIsDeployed (fold : Spec.Pi2.Fold) : Prop :=
  keccakCommitment (referenceCircuit fold).setupShape (Spec.Pi2.setupWords (referenceCircuit fold)) =
      some (Spec.Recursion.reference fold).inst.setup ∧
  ∀ input, Spec.Pi2.verifyFrame fold input =
    Id.run ((Spec.Recursion.instanceAt fold (Spec.Recursion.reference fold).pi1Shape Spec.Pi1.Data.programIv
      Spec.Pi1.Data.setupReference (Spec.Recursion.reference fold).inst.setup).verifyFrameWith
        Spec.Frame.keccakPermutation input)

end Security.Contracts

end
