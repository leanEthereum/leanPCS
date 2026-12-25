module

public import LeanVM
public import Base
public import PcsUse
public import KeccakVmProofs
public import Membership
public import Pi1
public import Pi2
public import Recursion
public import Security.Contracts
public import Security.CostMachine
public import Security.EipTheorems
public import Security.Frame
public import Security.LeanPcs
public import Security.LeanVmCompleteness
public import Security.LeanVmSoundness
public import Security.Membership
public import Security.Pi1
public import Security.Probability
public import Security.Recursion
public import Spec.Bytes
public import Spec.Chacha
public import Spec.Evm.Graph
public import Spec.Evm.Run
public import Spec.Frame.Claim
public import Spec.Frame.Frame
public import Spec.Frame.H40
public import Spec.Frame.Oracle
public import Spec.KeccakVm.Holds
public import Spec.KeccakVm.Isa
public import Spec.KeccakVm.Machine
public import Spec.KeccakVm.Tables
public import Spec.Membership.Circuit
public import Spec.Membership.Contract
public import Spec.Membership.Data.Circuit
public import Spec.Membership.Data.Graph
public import Spec.Membership.Data.Index
public import Spec.Membership.Data.Layout
public import Spec.Membership.Domain
public import Spec.Membership.Half
public import Spec.Membership.Index
public import Spec.Membership.Layout
public import Spec.Membership.Prover
public import Spec.Membership.Relation
public import Spec.Membership.Transcript
public import Spec.Membership.Verifier
public import Spec.Pi1.Data.Graph
public import Spec.Pi1.Data.Graph8
public import Spec.Pi1.Data.Shapes
public import Spec.Pi1.Domain
public import Spec.Pi1.Flock
public import Spec.Pi1.Prover
public import Spec.Pi1.Record
public import Spec.Pi1.Scalar
public import Spec.Pi1.Shape
public import Spec.Pi1.Tables
public import Spec.Pi1.Terminal
public import Spec.Pi1.Tower
public import Spec.Pi1.Transcript
public import Spec.Pi1.Verifier
public import Spec.Pi2.Cantor
public import Spec.Pi2.Circuit
public import Spec.Pi2.Compile
public import Spec.Pi2.Compile.Builder
public import Spec.Pi2.Compile.Graph
public import Spec.Pi2.Compile.Keccak
public import Spec.Pi2.Compile.Units
public import Spec.Pi2.Contract
public import Spec.Pi2.Data.D8tCircuit
public import Spec.Pi2.Data.D8tGraph
public import Spec.Pi2.Data.S32Circuit
public import Spec.Pi2.Data.S32Graph
public import Spec.Pi2.Data.Setup
public import Spec.Pi2.Layout
public import Spec.Pi2.Prover
public import Spec.Pi2.Stream
public import Spec.Pi2.Validate
public import Spec.Pi2.Verifier
public import Spec.Pi2.VerifierSpec
public import Spec.Recursion

/-!
# EipFormal

The build root of `formal/` (it imports every package's root) and its end theorem **`EipFormal.theorems_hold`**: every
statement of `Security.EipTheorems` (leanPCS's, membership's, π1-rec4's, the recursion's and π2's contracts', both
folds) at leanPCS's extractor and simulator, membership's extractor and simulator, π1-rec4's extractor and π2's
witness's cells, given the evaluated checks and the named assumption of `Hypotheses`. Each part is proved from its own
hypotheses alone: leanPCS's (`leanPcs_holds`) and π1-rec4's (`pi1_holds`) from none, membership's from
`MembershipHypotheses` (`membership_holds`), the recursion's from `RecursionHypotheses` (`recursion_holds`).
-/

@[expose] public section

namespace EipFormal

open Spec

/-- **What membership's end theorems take**: two checks evaluated by the executables of `Test/` (each names its
runner). -/
structure MembershipHypotheses : Prop where
  /-- The `b` correction's denominator is not the zero polynomial (`lake exe eip-check-wiring`): completeness and zero
  knowledge. -/
  wiring : Membership.Completeness.wiringCheck = true
  /-- The deployed index commitment is leanPCS's commitment of the index's words with Keccak-f[1600]
  (`lake exe membership-data-check`): the model. -/
  index : Security.Contracts.MembershipIndexIsDeployed

/-- **What the recursion's end theorems take**: six checks evaluated by the executables of `Test/` (each names its
runner), and one assumption. -/
structure RecursionHypotheses : Prop where
  /-- π1's verifier recorded at the reference shape and setup is the Rust's recording (`lake exe pi1-differential`). -/
  graph : Spec.Pi1.record Spec.Pi1.Data.reference Spec.Pi1.Data.setupReference = Spec.Pi1.Data.graph
  /-- The deployed π2 instances are the compiler's (`lake exe pi2-circuit-diff deployed`). -/
  instances : ∀ fold, Spec.Recursion.instanceAgrees (Spec.Recursion.reference fold) Spec.Pi1.Data.graph
    Spec.Pi1.Data.setupReference = true
  /-- π2's deployed verifier views and seeds are the written-out ones (`lake exe pi2-contract-check`). -/
  contracts : Pi2.Contract.Pi2Deployed
  /-- π1's deployed setup commitments are the honest ones of a program in scope (`lake exe pi1-setup-check`, on the
  program of leanVM's trace). -/
  pi1Setups : Security.Contracts.Pi1SetupsAreDeployed
  /-- π2's deployed setup commitments are the honest ones of their circuits (`lake exe pi2-setup-check`). -/
  pi2Setups : ∀ fold, Security.Contracts.Pi2SetupHolds (Spec.Recursion.reference fold)
  /-- π2's checks at the deployed π1 setup commitments: the compiled circuit's and its layout's
  (`Pi2.Sound.setupCheck`) and the honest witness plan's (`lake exe pi2-witness-check`). -/
  witness : ∀ fold, ∀ p ∈ Pi2.Sound.deployedSetups fold, Pi2.Complete.witnessCheck p.1 p.2 = true
  /-- **Assumed**: the Boolean `witnessCheck` takes, at every π1 setup commitment, its value at the deployed one
  (`Pi2.Complete.WitnessUniform`); the compiled circuit itself depends on the commitment, and the check is evaluated
  at the deployed commitments only. -/
  witnessUniform : ∀ fold, Pi2.Complete.WitnessUniform fold

/-- **What the end theorems take**: membership's and the recursion's. -/
structure Hypotheses : Prop where
  membership : MembershipHypotheses
  recursion : RecursionHypotheses

/-- The games' π2 instance at the reference deployment is the deployed one, from the recorded graph's and the
instances' checks. -/
theorem instanceAt_reference (fold : Spec.Pi2.Fold)
    (hGraph : Spec.Pi1.record Spec.Pi1.Data.reference Spec.Pi1.Data.setupReference = Spec.Pi1.Data.graph)
    (hAgree : Spec.Recursion.instanceAgrees (Spec.Recursion.reference fold) Spec.Pi1.Data.graph
      Spec.Pi1.Data.setupReference = true) :
    Spec.Recursion.instanceAt fold (Spec.Recursion.reference fold).pi1Shape Spec.Pi1.Data.programIv
      Spec.Pi1.Data.setupReference (Spec.Recursion.reference fold).inst.setup = Spec.Pi2.referenceInstance fold := by
  simp only [Spec.Recursion.instanceAgrees, Spec.Recursion.Deployment.pi1IvAgrees, Bool.and_eq_true,
    beq_iff_eq] at hAgree
  obtain ⟨⟨hiv, hc⟩, hcalls⟩ := hAgree
  simp only [Spec.Recursion.reference] at hiv hc hcalls ⊢
  simp only [Spec.Recursion.instanceAt, Spec.Recursion.layoutAt, hGraph, hiv, hc, hcalls]

/-- **leanPCS's end theorems**, from no hypothesis. -/
theorem leanPcs_holds : Security.LeanPcsTheorems LeanPcs.pcsExtractor LeanPcs.Zk.zkSimulator :=
  LeanPcs.theorems_hold

/-- **Membership's end theorems**, from its two evaluated checks. -/
theorem membership_holds (h : MembershipHypotheses) :
    Security.MembershipTheorems Membership.Soundness.membershipExtractor Membership.Zk.Compose.simulator where
  knowledgeSoundness := Membership.Soundness.knowledgeSoundness_holds
  completeness := Membership.Completeness.completeness_holds h.wiring
  zeroKnowledge := Membership.Zk.Compose.zeroKnowledge_holds h.wiring
  zeroKnowledgePre := Membership.Zk.Compose.zeroKnowledgePre_holds h.wiring
  zeroKnowledgeMulti := Membership.Zk.Compose.zeroKnowledgeMulti_holds h.wiring
  simExtractable := Membership.Se.simExtractable_holds
  contract := Membership.Contract.contractIsVerifier
  model := Membership.Contract.modelIsDeployed h.index

/-- **π1-rec4's end theorems**, from no hypothesis. -/
theorem pi1_holds : Security.Pi1Theorems (Pi1.Sound.extractor LeanPcs.pcsExtractor Pi1.Sound.decode) where
  knowledgeSoundness := Pi1.Sound.knowledgeSoundness_holds
  recordedKnowledgeSoundness := Recursion.Recorded.recordedKnowledgeSoundness
  completeness := Pi1.Complete.completeness

/-- **The recursion's end theorems**, both folds, from its evaluated checks and the assumption. -/
theorem recursion_holds (h : RecursionHypotheses) :
    Security.RecursionTheorems (Pi1.Sound.extractor LeanPcs.pcsExtractor Pi1.Sound.decode) LeanPcs.pcsExtractor
      Pi2.Sound.streamCells where
  knowledgeSoundness fold := Recursion.knowledgeSoundness_of_checks
    (Pi2.Sound.checks_of (Pi2.Complete.setupCheck_all (h.witnessUniform fold) (h.witness fold))) _
  completeness
    | .values => Recursion.Complete.completeness (h.witnessUniform .values) (h.witness .values)
    | .block => Recursion.Complete.completeness_block (h.witnessUniform .block) (h.witness .block)
  pi2Contracts := Pi2.Contract.pi2ContractIsVerifier h.contracts
  pi1Setups := h.pi1Setups
  pi2Model fold := Pi2.Contract.pi2ModelIsDeployed fold (instanceAt_reference fold h.graph (h.instances fold))
    (h.pi2Setups fold)

/-- **Every end theorem of `formal/`** (`Security.EipTheorems`), given the evaluated checks and the assumption. -/
theorem theorems_hold (h : Hypotheses) :
    Security.EipTheorems LeanPcs.pcsExtractor LeanPcs.Zk.zkSimulator Membership.Soundness.membershipExtractor
      Membership.Zk.Compose.simulator (Pi1.Sound.extractor LeanPcs.pcsExtractor Pi1.Sound.decode)
      Pi2.Sound.streamCells where
  leanPcs := leanPcs_holds
  membership := membership_holds h.membership
  pi1 := pi1_holds
  recursion := recursion_holds h.recursion

end EipFormal

/-- info: 'EipFormal.instanceAt_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.instanceAt_reference

/-- info: 'EipFormal.leanPcs_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.leanPcs_holds

/-- info: 'EipFormal.membership_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.membership_holds

/-- info: 'EipFormal.pi1_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.pi1_holds

/-- info: 'EipFormal.recursion_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.recursion_holds

/-- info: 'EipFormal.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.theorems_hold

end
