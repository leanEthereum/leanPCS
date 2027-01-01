module

public import LeanPcs
public import Base
public import PcsUse
public import Membership
public import Pi2
public import Chain
public import Middle
public import Stock
public import VerifierCircuit.Proof.ComposeUClosed
public import VerifierCircuit.Proof.ComposeUGenerator
public import EipFormal.Statement
public import EipFormal.MiddleData

/-!
# EipFormal

The build root of `formal/` (it imports the root of each package) and its end theorem **`EipFormal.theorems_hold`**.
It gives each statement of `Security.Middle.EipTheorems` (leanPCS, membership, the stock proof U, the middle proof M,
and π2 on M in both folds) at leanPCS's extractor and simulator, membership's extractor and simulator, the stock
extractor and prover, M's extractor (`middleExtractor`), and π2's honest prover. The deployment of M, its release and
the deployment `Class` of its data and capacity are parameters. M and the chain have no zero knowledge statement.

`Hypotheses` (`EipFormal/Statement.lean`) names what the theorem takes. Each part of `Security.Middle.EipTheorems` is
proved from its own hypotheses alone: leanPCS's (`leanPcs_holds`) and U's (`stock_holds`) from none, membership's from
`MembershipHypotheses` (`membership_holds`), M's from the facts of its deployment (`middle_holds`), and π2's on M from
`ChainHypotheses` (`chain_holds`). No soundness theorem reads M's prover (`Deployed.honest`). It enters only
completeness.
-/

open LeanPCS

@[expose] public section

namespace EipFormal

open Spec Security Security.Middle

/-- The verifier circuit of the program `p` at the capacity `cap` is correct.
`VerifierCircuit.Statement.CircuitCorrect` is this at every program and every admitted capacity. -/
def CircuitCorrectAt (p : LeanIsa.LeanIsaProgram) (cap : Capacity) : Prop :=
  ∃ c e, VerifierCircuit.Statement.circuit (LeanIsa.bytecodeWords p) cap = some (c, e) ∧
    CircuitCorrect p cap (VerifierCircuit.Statement.satisfied p c) e.serialize

variable {d : Deployment} {r : Release} {k : Class}

/-- The verifier circuit's correctness gives M's circuit field at a deployment whose circuit is the builder's. -/
theorem circuitCorrect_of {m : Protocol} {cap : Capacity}
    (hc : CircuitCorrectAt m.program cap) (hm : CircuitIs m cap) :
    CircuitCorrect m.program m.capacity m.satisfied m.serialize := by
  obtain ⟨-, hcap, c, e, hce, hcells, hsat, hser⟩ := hm
  obtain ⟨c', e', hce', hcorr⟩ := hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hce.symm.trans hce'))
  obtain ⟨program, capacity, _, _, Cells, satisfied, serialize, _, _, _⟩ := m
  dsimp only at hcap hcells hsat hser ⊢
  subst hcap hcells
  obtain rfl : satisfied = VerifierCircuit.Statement.satisfied program c :=
    funext fun i ↦ funext fun w ↦ propext (hsat i w)
  obtain rfl : serialize = e.serialize := funext hser
  exact hcorr

/-- The verifier circuit is correct at the deployed program and capacity (`VerifierCircuit.Proof.circuitCorrectU`),
which `CircuitIs` admits. -/
theorem circuitCorrectAt (h : Deployed d r k) : CircuitCorrectAt d.program k.capacity :=
  VerifierCircuit.Proof.circuitCorrectU d.program k.capacity h.circuit.1

/-- **leanPCS's end theorems**, from no hypothesis. -/
theorem leanPcs_holds : LeanPcsTheorems LeanPcs.pcsExtractor LeanPcs.Zk.zkSimulator :=
  LeanPcs.theorems_hold

/-- **Membership's end theorems**, from its two evaluated checks. -/
theorem membership_holds (h : MembershipHypotheses) :
    MembershipTheorems Membership.Soundness.membershipExtractor Membership.Zk.Compose.simulator where
  knowledgeSoundness := Membership.Soundness.knowledgeSoundness_holds
  completeness := Membership.Completeness.completeness_holds h.wiring
  zeroKnowledge := Membership.Zk.Compose.zeroKnowledge_holds h.wiring
  zeroKnowledgePre := Membership.Zk.Compose.zeroKnowledgePre_holds h.wiring
  simExtractable := Membership.Se.simExtractable_holds
  contract := Membership.Contract.contractIsVerifier
  model := Membership.Contract.modelIsDeployed h.index

/-- **U's end theorems**, from no hypothesis. -/
theorem stock_holds (d : Deployment) : StockTheorems d (Stock.extractor d.program) Stock.prover where
  knowledgeSoundness := Stock.stockKnowledgeSoundness d.program
  completeness := Stock.stockCompleteness d

section Middle

variable {m : Protocol} {c : Spec.VerifierCircuit.Circuit}
  {serialize : Array UInt64 → Option (Bytes × Spec.Verifier.BytecodeClaim)}

/-- The setup at each fixed root has the deployed layout and fits M's argument. -/
theorem setupFits (h : MiddleIs m k c serialize) (root : Root) : ∃ st, Spec.Middle.Setup.new c (bytecodeOf m.program)
    k.data.shape (Spec.LeanPcs.digestBytes root.root) = some st ∧
      st.layout = layoutAt k.data (Spec.LeanPcs.digestBytes root.root) ∧ Middle.Statement.SetupFits st := by
  obtain ⟨st, hnew, hlay⟩ := h.setup root
  obtain ⟨hb, hm, hG, hr⟩ := setupFits_data k.mem (Spec.LeanPcs.digestBytes root.root)
  rw [← hlay] at hb hm hG hr
  exact ⟨st, hnew, hlay, Middle.Proof.setupFitsOf c _ _ _ st h.wellFormed hnew hb hm hG hr⟩

/-- **The deployed facts give `Middle.Statement.IsMiddle`.** -/
theorem isMiddle (h : MiddleIs m k c serialize) :
    Middle.Statement.IsMiddle m c (bytecodeOf m.program) k.data.shape := by
  rw [h.verifier]
  refine Middle.Proof.isMiddle h.wellFormed ?_ fun root ↦ ?_
  · rw [bytecodeOf, List.map_map]
    exact List.map_id _
  · obtain ⟨st, hnew, -, hfits⟩ := setupFits h root
    exact ⟨st, hnew, hfits⟩

theorem sizesFit (h : MiddleIs m k c serialize) (root : Root) (st : Spec.Middle.Setup)
    (hnew : Spec.Middle.Setup.new c (bytecodeOf m.program) k.data.shape
      (Spec.LeanPcs.digestBytes root.root) = some st) :
    Middle.Statement.SizesFit st k.data.shape ∧ Middle.Statement.GameSizes st := by
  obtain ⟨st', hnew', hlay⟩ := h.setup root
  obtain rfl := Option.some.inj (hnew.symm.trans hnew')
  exact ⟨sizesFit_data k.mem hlay, ⟨fun g hg ↦ (hlay ▸ stacks_data k.mem _ g hg).trans (by decide)⟩⟩

/-- The fixed table has the shape of the deployed layout's `F`. -/
theorem fixedShape_eq (h : MiddleIs m k c serialize) :
    m.fixedShape = Middle.Statement.stackShape (layoutAt k.data (Spec.LeanPcs.digestBytes k.data.fixedRoot.root))
      Spec.Middle.f := by
  obtain ⟨st, hnew, hlay⟩ := h.setup Middle.Statement.refRoot
  rw [h.verifier]
  simp only [Middle.Statement.protocolOf, hnew, hlay]
  rfl

/-- M's IV at each fixed root is `k.data.ivAt`. -/
theorem ivAt_eq (h : MiddleIs m k c serialize) : m.iv = k.data.ivAt := by
  funext f
  rw [Protocol.iv, h.verifier]
  show Id.run (Spec.Chain.chainStateWith keccakPerm (Middle.Statement.ivInput c k.data.shape f)) = _
  rw [Middle.Statement.ivInput, h.digest]
  rfl

/-- M's recorded reading is the run of its graph, over every permutation. -/
theorem recorded_eq (h : MiddleIs m k c serialize) {n : Type → Type} [Monad n] [LawfulMonad n]
    (π : Keccak.KeccakState → n Keccak.KeccakState) (iv : Bytes) (root : Root) (i : Input) (stream : Bytes) :
    (·.map Vector.toList) <$> m.reduce .recorded π iv root i stream =
      (k.data.graph root).runWith π iv i.toList stream := by
  obtain ⟨st, hnew, hlay, hfits⟩ := setupFits h root
  rw [h.verifier]
  simp only [Middle.Statement.protocolOf, hnew]
  refine (Middle.Proof.recorded_toClaims (Middle.Proof.calls_length hnew hfits) π iv i.toList stream).trans ?_
  rw [hlay]
  rfl

/-- **Both readings of M at Keccak-f[1600] are values.** -/
theorem readings (h : MiddleIs m k c serialize) (r : Reading) (root : Root) (i : Input) (stream : Bytes) :
    m.claimsWith (n := Rpm.Comp) r Spec.Frame.keccakPermutation root i stream =
      pure (Id.run (m.claimsWith r keccakPerm root i stream)) := by
  rw [h.verifier]
  exact (Middle.Proof.claimsWith_natural (M := Id) (fun x ↦ (pure (Id.run x) : Rpm.Comp _)) (fun _ ↦ rfl)
    (fun _ _ ↦ (pure_bind _ _).symm) (fun root ↦ (setupFits h root).elim fun st h ↦ ⟨st, h.1, h.2.2⟩) r keccakPerm
    root i stream).symm

end Middle

/-- M's IV at each fixed root is `k.data.ivAt`. -/
theorem iv_eq (h : Deployed d r k) : d.iv = k.data.ivAt := by
  obtain ⟨-, -, c, e, hce, -⟩ := h.circuit
  exact ivAt_eq (h.middle c e hce)

/-- In each fold, π2 compiles M's recorded verifier, and M's recorded reading is the run of its graph. -/
theorem graphed (h : Deployed d r k) (fold : Spec.Pi2.Fold) : Chain.Graphed d fold k.data.graph where
  compiled := h.compiled fold
  recorded f i stream := by
    obtain ⟨-, -, c, e, hce, -⟩ := h.circuit
    exact congrArg Id.run (recorded_eq (h.middle c e hce) (n := Id) keccakPerm (d.iv f) f i stream)

/-- π2's instance on M in a fold is the target's. -/
theorem instanceAt_eq (h : Deployed d r k) (fold : Spec.Pi2.Fold) (st : Recursion.Setup) :
    d.instanceAt fold st = (target k fold).instanceAt st := by
  rw [Chain.instanceAt_target (graphed h fold), Chain.targetOf, iv_eq h]
  rfl

/-- M's recorded reading at Keccak-f[1600] is a value. -/
theorem recordedPure (h : Deployed d r k) : Chain.RecordedPure d.toProtocol := by
  obtain ⟨-, -, c, e, hce, -⟩ := h.circuit
  exact readings (h.middle c e hce) .recorded

/-- **M's honest prover at Keccak-f[1600]** calls the permutation forward only and at most `9 · 2^30` times
(`Middle.Proof.Game.forward`, `Middle.Proof.Game.cost`). -/
theorem middleProver (h : Deployed d r k) : Chain.Complete.MiddleProver d := by
  obtain ⟨-, -, c, e, hce, -⟩ := h.circuit
  have hm := h.middle c e hce
  have hiv (root : Root) : d.ivWith (n := Rpm.Comp) Spec.Frame.keccakPermutation d.programIv d.capacity root =
      Spec.Chain.chainStateWith Spec.Frame.keccakPermutation (Middle.Statement.ivInput c k.data.shape root) := by
    rw [hm.verifier]
    rfl
  have hh := Middle.Proof.Honest.provesWith_of (isMiddle hm) (h.honest c e hce)
  exact ⟨Middle.Proof.Game.forward (isMiddle hm) hh hiv, Middle.Proof.Game.cost (isMiddle hm) hh (sizesFit hm) hiv⟩

/-- **The generator replays** each input in scope of M at the capacity (`ComposeU.buildReplays`). -/
theorem replays (h : Deployed d r k) {c : Spec.VerifierCircuit.Circuit}
    {e : Spec.VerifierCircuit.Universal.PoolEncoding}
    (hce : VerifierCircuit.Statement.circuit (LeanIsa.bytecodeWords d.program) k.capacity = some (c, e)) :
    Middle.Statement.Replays d.toProtocol k.capacity c := by
  obtain ⟨c', e', hce', hrep⟩ := VerifierCircuit.Proof.ComposeU.buildReplays
    (VerifierCircuit.Proof.walkFacts_of_pending VerifierCircuit.Proof.pendingRecordsU) d.program k.capacity h.circuit.1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hce.symm.trans hce'))
  intro i u ⟨haccept, hfits⟩
  rw [h.circuit.2.1] at hfits
  obtain ⟨w, hb, hw⟩ := hrep i u haccept hfits
  exact ⟨c, w, hb, hw⟩

/-- **M's deployment** gives what π2's completeness takes of M. -/
theorem middleHonest (h : Deployed d r k) : Chain.Complete.MiddleHonest d := by
  obtain ⟨-, -, c, e, hce, -⟩ := h.circuit
  have hm := h.middle c e hce
  refine ⟨middleProver h, ?_, readings hm⟩
  obtain ⟨st, -, hlay⟩ := hm.setup k.data.fixedRoot
  have hvalid := (sizesFit_data k.mem hlay).valid Spec.Middle.f (by decide)
  rw [hlay] at hvalid
  rw [fixedShape_eq hm]
  exact ⟨hvalid, rfl⟩

/-- **Each fold's released contract is π2's verifier on M** at the released roots
(`Class.contracts`). -/
theorem contract_holds (h : ChainHypotheses d r k) (fold : Spec.Pi2.Fold) :
    Contracts.ContractIsVerifier (Evm.run (r.contract fold))
      (d.instanceAt fold ⟨r.fixedRoot, r.sigma fold, []⟩).verifyFrame := by
  have hcalls : (d.instanceAt fold ⟨r.fixedRoot, r.sigma fold, []⟩).innerCalls = [] := (h.model.2.2 fold).2.2.1
  rw [instanceAt_eq h.deployed, h.deployed.fixedRoot, h.deployed.release.1] at hcalls ⊢
  rw [h.deployed.release.2]
  exact k.contracts fold (h.views fold) hcalls rfl

/-- **M's end theorems**, at M's extractor, from the facts of M's deployment. -/
theorem middle_holds (h : Deployed d r k) : MiddleTheorems d.toProtocol (middleExtractor d k) := by
  obtain ⟨-, hcap, c, e, hce, -⟩ := id h.circuit
  have hm := h.middle c e hce
  obtain ⟨c', e', hce', hcorr⟩ := circuitCorrectAt h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hce.symm.trans hce'))
  have hcc : CircuitCorrect d.program d.capacity (VerifierCircuit.Statement.satisfied d.program c) e.serialize := by
    rw [hcap]
    exact hcorr
  have hext : middleExtractor d k = Middle.Statement.extractor LeanPcs.pcsExtractor c (bytecodeOf d.program)
      k.data.shape e.serialize (Middle.Statement.witnessOf c) := by
    rw [middleExtractor, hce]
  have hsz r st hn := (sizesFit hm r st hn).1
  have hcommit : LeanPcs.Zk.Masked.Calls.commitCost d.fixedShape ≤ 2 ^ 30 := by
    rw [fixedShape_eq hm]
    exact commitCost_data k.mem _
  have hopen : LeanPcs.Zk.Masked.Calls.openCost Spec.Prover.grindTries d.fixedShape ≤ 2 ^ 32 := by
    rw [fixedShape_eq hm]
    exact (openCost_data k.mem _).trans (by norm_num)
  rw [hext]
  exact { circuit := circuitCorrect_of (circuitCorrectAt h) h.circuit
          knowledgeSoundness :=
            Middle.Proof.Knowledge.knowledgeSoundness (isMiddle hm) hcc hsz hcommit hopen
          recordedKnowledgeSoundness :=
            Middle.Proof.Knowledge.recordedKnowledgeSoundness (isMiddle hm) hcc hsz hcommit hopen
          completeness :=
            Middle.Proof.completeness (isMiddle hm) (h.honest c e hce) (replays h hce) (sizesFit hm) }

/-- What π2 on M takes at a fold, from the hypotheses. -/
theorem chainHypotheses (h : ChainHypotheses d r k) (fold : Spec.Pi2.Fold) :
    Chain.Hypotheses d r k.data.graph fold :=
  have hT := Chain.Complete.witnessCheck_congr (T := Chain.targetOf d fold k.data.graph) (T' := target k fold)
    rfl rfl (iv_eq h.deployed)
  { graphed := graphed h.deployed fold
    recorded := recordedPure h.deployed
    witness := by rw [h.deployed.fixedRoot, hT]; exact h.witness fold
    witnessUniform := fun st ↦ by rw [h.deployed.fixedRoot, hT, hT]; exact h.witnessUniform fold st }

/-- **π2's end theorems on M**, both folds, from its hypotheses. -/
theorem chain_holds (h : ChainHypotheses d r k) :
    ChainTheorems d r LeanPcs.pcsExtractor Stock.prover plainOuter where
  model := h.model
  contract := contract_holds h
  outerReduction fold := (chainHypotheses h fold).outerReduction
  completeness fold := (chainHypotheses h fold).completeness (middleHonest h.deployed) Stock.prover

/-- **Every end theorem of `formal/`** (`Security.Middle.EipTheorems`), from the hypotheses. -/
theorem theorems_hold (h : Hypotheses d r k) :
    EipTheorems d r LeanPcs.pcsExtractor LeanPcs.Zk.zkSimulator Membership.Soundness.membershipExtractor
      Membership.Zk.Compose.simulator (middleExtractor d k) (Stock.extractor d.program) Stock.prover plainOuter where
  leanPcs := leanPcs_holds
  membership := membership_holds h.membership
  stock := stock_holds d
  middle := middle_holds h.deployed
  chain := chain_holds h.toChainHypotheses

end EipFormal

/-- info: 'EipFormal.circuitCorrect_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.circuitCorrect_of

/-- info: 'EipFormal.leanPcs_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.leanPcs_holds

/-- info: 'EipFormal.membership_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.membership_holds

/-- info: 'EipFormal.stock_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.stock_holds

/-- info: 'EipFormal.middle_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.middle_holds

/-- info: 'EipFormal.chain_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.chain_holds

/-- info: 'EipFormal.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.theorems_hold

end
