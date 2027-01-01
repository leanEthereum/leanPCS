module

public import LeanPcs
public import Base
public import PcsUse
public import Membership
public import Pi2
public import Chain
public import Pi1
public import Stock
public import VerifierCircuit.Proof.ComposeUClosed
public import VerifierCircuit.Proof.ComposeUGenerator
public import EipFormal.Statement
public import EipFormal.Pi1Data
public import Chain.Complete.Needs.Calls
public import Pi1.Proof.SetupSizes
public import Security.Contracts
public import Security.EipTheorems
public import Security.Frame
public import Security.LeanPcs
public import Security.Membership
public import Security.Model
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
public import Spec.Pi2.Cantor
public import Spec.Pi2.Circuit
public import Spec.Pi2.Compile
public import Spec.Pi2.Compile.Builder
public import Spec.Pi2.Compile.Graph
public import Spec.Pi2.Compile.Keccak
public import Spec.Pi2.Compile.Units
public import Spec.Pi2.Layout
public import Spec.Pi2.Prover
public import Spec.Pi2.Stream
public import Spec.Pi2.Validate
public import Spec.Pi2.Verifier
public import Spec.Pi2.VerifierSpec

/-!
# EipFormal

The build root of `formal/` (it imports the root of each package) and its end theorem **`EipFormal.theorems_hold`**.
It gives each statement of `Security.Pi1.EipTheorems` (leanPCS, membership, the stock proof U, π1,
and π2 on π1 in both folds) at leanPCS's extractor and simulator, membership's extractor and simulator, the stock
extractor and prover, π1's extractor (`pi1Extractor`), and π2's honest prover. The theorem takes π1's deployment,
release and `Parameters` for an arbitrary guest. π1 and the chain have no zero knowledge statement.

`Hypotheses` (`EipFormal/Statement.lean`) names what the theorem takes. Each part of `Security.Pi1.EipTheorems` is
proved from its own hypotheses alone: leanPCS's (`leanPcs_holds`) and U's (`stock_holds`) from none, membership's from
`MembershipHypotheses` (`membership_holds`), π1's from the facts of its deployment (`pi1_holds`), and π2's on π1 from
`ChainHypotheses` (`chain_holds`). No soundness theorem reads π1's prover (`Deployed.honest`). It enters only
completeness.
-/

@[expose] public section

namespace EipFormal

open Spec Security Security.Pi1

/-- The verifier circuit of the program `p` at the capacity `cap` is correct.
`VerifierCircuit.Statement.CircuitCorrect` is this at every program and every admitted capacity. -/
def CircuitCorrectAt (p : LeanVM.Semantics.LeanIsaProgram) (cap : Capacity) : Prop :=
  ∃ c e, VerifierCircuit.Statement.circuit (LeanVM.bytecodeWords p) cap = some (c, e) ∧
    CircuitCorrect p cap (VerifierCircuit.Statement.satisfied p c) e.serialize

variable {d : Deployment} {r : Release} {k : Parameters}

/-- The verifier circuit's correctness gives π1's circuit field at a deployment whose circuit is the builder's. -/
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

section Pi1

variable {m : Protocol} {cap : Capacity} {shape : Bytes} {c : Spec.VerifierCircuit.Circuit}
  {serialize : Array UInt64 → Option (Bytes × LeanVM.Protocol.Verifier.BytecodeClaim)}

/-- The setup at each fixed root fits π1's argument and its error bound, and `F` has at least `16` variables. -/
theorem setupFits (h : Pi1Sized m cap shape c serialize) (root : Root) : ∃ st,
    Spec.Pi1.Setup.new c (bytecodeOf m.program) shape (Spec.LeanPcs.digestBytes root.root) = some st ∧
      Pi1.Statement.SetupFits st ∧ Pi1.Statement.SizesFit st shape ∧ Pi1.Statement.GameSizes st ∧
      16 ≤ st.layout.stacks.getD Spec.Pi1.f 0 :=
  have hsize := h.size
  h.counts.setup_fits (bytecodeOf_length _) (by omega) h.shape _

/-- **The sizes of the circuit give `Pi1.Statement.IsPi1`.** -/
theorem isPi1 (h : Pi1Sized m cap shape c serialize) :
    Pi1.Statement.IsPi1 m c (bytecodeOf m.program) shape := by
  have hfits := setupFits h
  have hwf := h.counts.wellFormed
  rw [h.verifier]
  refine Pi1.Proof.isPi1 hwf ?_ fun root ↦ ?_
  · rw [bytecodeOf, List.map_map]
    exact List.map_id _
  · obtain ⟨st, hnew, hfits, -⟩ := hfits root
    exact ⟨st, hnew, hfits⟩

theorem sizesFit (h : Pi1Sized m cap shape c serialize) (root : Root) (st : Spec.Pi1.Setup)
    (hnew : Spec.Pi1.Setup.new c (bytecodeOf m.program) shape (Spec.LeanPcs.digestBytes root.root) = some st) :
    Pi1.Statement.SizesFit st shape ∧ Pi1.Statement.GameSizes st := by
  obtain ⟨st', hnew', -, hsz, hgame, -⟩ := setupFits h root
  obtain rfl := Option.some.inj (hnew.symm.trans hnew')
  exact ⟨hsz, hgame⟩

/-- The builder equation and the bounds on the program and range bytes give the sizes at any deployment. -/
theorem sized (h : Deployed d r k) {e : Spec.VerifierCircuit.Universal.PoolEncoding}
    (hc : VerifierCircuit.Statement.circuit (LeanVM.bytecodeWords d.program) k.capacity = some (c, e)) :
    Pi1Sized d.toProtocol k.capacity k.data.shape c e.serialize :=
  let hm := h.pi1 c e hc
  ⟨hm.verifier, hm.size, Pi1.Proof.counts_universal h.circuit.1 hm.size hc, hm.length⟩

/-- The fixed table has the shape of the deployed layout's `F`. -/
theorem fixedShape_eq (h : Pi1Is m k c serialize) :
    m.fixedShape = Pi1.Statement.stackShape (layoutAt k.data (Spec.LeanPcs.digestBytes k.data.fixedRoot.root))
      Spec.Pi1.f := by
  obtain ⟨st, hnew, hlay⟩ := h.setup Pi1.Statement.refRoot
  rw [h.verifier]
  simp only [Pi1.Statement.protocolOf, hnew, hlay]
  rfl

/-- π1's IV at each fixed root is `k.data.ivAt`. -/
theorem ivAt_eq (h : Pi1Is m k c serialize) : m.iv = k.data.ivAt := by
  funext f
  rw [Protocol.iv, h.verifier]
  show Id.run (Spec.Chain.chainStateWith keccakPerm (Pi1.Statement.ivInput c k.data.shape f)) = _
  rw [Pi1.Statement.ivInput, h.digest]
  rfl

/-- π1's recorded reading is the run of its graph, over every permutation. -/
theorem recorded_eq (h : Pi1Is m k c serialize) (hs : Pi1Sized m k.capacity k.data.shape c serialize)
    {n : Type → Type} [Monad n] [LawfulMonad n]
    (π : LeanVM.Semantics.KeccakState → n LeanVM.Semantics.KeccakState) (iv : Bytes) (root : Root) (i : Input) (stream
                                                                                                                 :
                                                                                                                     Bytes) :
    (·.map Vector.toList) <$> m.reduce .recorded π iv root i stream =
      (k.data.graph root).runWith π iv i.toList stream := by
  obtain ⟨st, hnew, hlay⟩ := h.setup root
  obtain ⟨st', hnew', hfits, -⟩ := setupFits hs root
  obtain rfl := Option.some.inj (hnew.symm.trans hnew')
  rw [h.verifier]
  simp only [Pi1.Statement.protocolOf, hnew]
  refine (Pi1.Proof.recorded_toClaims (Pi1.Proof.calls_length hnew hfits) π iv i.toList stream).trans ?_
  rw [hlay]
  rfl

/-- **Both readings of π1 at Keccak-f[1600] are values.** -/
theorem readings (h : Pi1Sized m cap shape c serialize) (r : Reading) (root : Root) (i : Input) (stream : Bytes) :
    m.claimsWith (n := Rpm.Comp) r Spec.Frame.keccakPermutation root i stream =
      pure (Id.run (m.claimsWith r keccakPerm root i stream)) := by
  rw [h.verifier]
  exact (Pi1.Proof.claimsWith_natural (M := Id) (fun x ↦ (pure (Id.run x) : Rpm.Comp _)) (fun _ ↦ rfl)
    (fun _ _ ↦ (pure_bind _ _).symm) (fun root ↦ (setupFits h root).elim fun st h ↦ ⟨st, h.1, h.2.1⟩) r
    keccakPerm root i stream).symm

end Pi1

/-- π1's IV at each fixed root is `k.data.ivAt`. -/
theorem iv_eq (h : Deployed d r k) : d.iv = k.data.ivAt := by
  obtain ⟨-, -, c, e, hce, -⟩ := h.circuit
  exact ivAt_eq (h.pi1 c e hce)

/-- In each fold, π2 compiles π1's recorded verifier, and π1's recorded reading is the run of its graph. -/
theorem graphed (h : Deployed d r k) (fold : Spec.Pi2.Fold) : Chain.Graphed d fold k.data.graph where
  compiled := h.compiled fold
  recorded f i stream := by
    obtain ⟨-, -, c, e, hce, -⟩ := h.circuit
    exact congrArg Id.run (recorded_eq (h.pi1 c e hce) (sized h hce) (n := Id) keccakPerm (d.iv f) f i stream)

/-- π2's instance on π1 in a fold is the target's. -/
theorem instanceAt_eq (h : Deployed d r k) (fold : Spec.Pi2.Fold) (st : Recursion.Setup) :
    d.instanceAt fold st = (target k fold).instanceAt st := by
  rw [Chain.instanceAt_target (graphed h fold), Chain.targetOf, iv_eq h]
  rfl

/-- π1's recorded reading at Keccak-f[1600] is a value. -/
theorem recordedPure (h : Deployed d r k) : Chain.RecordedPure d.toProtocol := by
  obtain ⟨-, -, c, e, hce, -⟩ := h.circuit
  exact readings (sized h hce) .recorded

/-- **π1's honest prover at Keccak-f[1600]** calls the permutation forward only and at most `9 · 2^30` times
(`Pi1.Proof.Game.forward`, `Pi1.Proof.Game.cost`). -/
theorem pi1Prover (h : Deployed d r k) : Chain.Complete.Pi1Prover d := by
  obtain ⟨-, -, c, e, hce, -⟩ := h.circuit
  have hm := h.pi1 c e hce
  have hiv (root : Root) : d.ivWith (n := Rpm.Comp) Spec.Frame.keccakPermutation d.programIv d.capacity root =
      Spec.Chain.chainStateWith Spec.Frame.keccakPermutation (Pi1.Statement.ivInput c k.data.shape root) := by
    rw [hm.verifier]
    rfl
  have hs := sized h hce
  have hM := isPi1 hs
  have hh := Pi1.Proof.Honest.provesWith_of hM (h.honest c e hce)
  exact ⟨Pi1.Proof.Game.forward hM hh hiv, Pi1.Proof.Game.cost hM hh (sizesFit hs) hiv⟩

/-- **The generator replays** each input in scope of π1 at the capacity (`ComposeU.buildReplays`). -/
theorem replays {m : Protocol} {cap : Capacity} (hcirc : CircuitIs m cap) {c : Spec.VerifierCircuit.Circuit}
    {e : Spec.VerifierCircuit.Universal.PoolEncoding}
    (hce : VerifierCircuit.Statement.circuit (LeanVM.bytecodeWords m.program) cap = some (c, e)) :
    Pi1.Statement.Replays m cap c := by
  obtain ⟨c', e', hce', hrep⟩ := VerifierCircuit.Proof.ComposeU.buildReplays
    (VerifierCircuit.Proof.walkFacts_of_pending VerifierCircuit.Proof.pendingRecordsU) m.program cap hcirc.1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hce.symm.trans hce'))
  intro i u ⟨haccept, hfits⟩
  rw [hcirc.2.1] at hfits
  obtain ⟨w, hb, hw⟩ := hrep i u haccept hfits
  exact ⟨c, w, hb, hw⟩

/-- **π1's deployment** gives what π2's completeness takes of π1. -/
theorem pi1Honest (h : Deployed d r k) : Chain.Complete.Pi1Honest d := by
  obtain ⟨-, -, c, e, hce, -⟩ := h.circuit
  have hm := h.pi1 c e hce
  have hs := sized h hce
  refine ⟨pi1Prover h, ?_, readings hs⟩
  obtain ⟨st, hnew, hlay⟩ := hm.setup k.data.fixedRoot
  have hvalid := (sizesFit hs k.data.fixedRoot st hnew).1.valid Spec.Pi1.f (by decide)
  rw [hlay] at hvalid
  rw [fixedShape_eq hm]
  exact ⟨hvalid, rfl⟩

/-- **Each fold's released contract is π2's verifier on π1** at the released roots
(`ChainHypotheses.contracts`). -/
theorem contract_holds (h : ChainHypotheses d r k) (fold : Spec.Pi2.Fold) :
    Contracts.ContractIsVerifier (Evm.run (r.contract fold))
      (d.instanceAt fold ⟨r.fixedRoot, r.sigma fold, []⟩).verifyFrame := by
  have hcalls : (d.instanceAt fold ⟨r.fixedRoot, r.sigma fold, []⟩).innerCalls = [] := (h.model.2.2 fold).2.2.1
  rw [instanceAt_eq h.deployed, h.deployed.fixedRoot, h.deployed.release.1] at hcalls ⊢
  rw [h.deployed.release.2]
  exact h.contracts fold (h.views fold) hcalls rfl

/-- **π1's end theorems** at π1's extractor, for a circuit of bounded size. -/
theorem pi1Theorems {m : Protocol} {cap : Capacity} {shape : Bytes} {c : Spec.VerifierCircuit.Circuit}
    {e : Spec.VerifierCircuit.Universal.PoolEncoding} (hcirc : CircuitIs m cap)
    (hce : VerifierCircuit.Statement.circuit (LeanVM.bytecodeWords m.program) cap = some (c, e))
    (hm : Pi1Sized m cap shape c e.serialize)
    (honest : Pi1.Statement.IsHonest m cap c (bytecodeOf m.program) shape) :
    Pi1Theorems m (Pi1.Statement.extractor LeanPcs.pcsExtractor c (bytecodeOf m.program) shape e.serialize
      (Pi1.Statement.witnessOf c)) := by
  obtain ⟨c', e', hce', hcorr⟩ := VerifierCircuit.Proof.circuitCorrectU m.program cap hcirc.1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hce.symm.trans hce'))
  have hcc : CircuitCorrect m.program m.capacity (VerifierCircuit.Statement.satisfied m.program c) e.serialize := by
    rw [hcirc.2.1]
    exact hcorr
  have hsz r st hn := (sizesFit hm r st hn).1
  obtain ⟨st, hnew, -, -, hgame, hfix⟩ := setupFits hm Pi1.Statement.refRoot
  obtain ⟨st', hnew', -, hshape, -⟩ := (isPi1 hm).setup Pi1.Statement.refRoot
  obtain rfl := Option.some.inj (hnew.symm.trans hnew')
  have hF := hgame.stackVars Spec.Pi1.f (by decide)
  have hcommit : LeanPcs.Zk.Masked.Calls.commitCost m.fixedShape ≤ 2 ^ 30 := by
    rw [hshape]
    exact Chain.Complete.commitCost_le hfix hF
  have hopen : LeanPcs.Zk.Masked.Calls.openCost LeanVM.Prover.grindTries m.fixedShape ≤ 2 ^ 32 := by
    rw [hshape]
    exact Chain.Complete.openCost_le_wide hfix hF
  exact { circuit := circuitCorrect_of ⟨c, e, hce, hcorr⟩ hcirc
          knowledgeSoundness := Pi1.Proof.Knowledge.knowledgeSoundness (isPi1 hm) hcc hsz hcommit hopen
          recordedKnowledgeSoundness :=
            Pi1.Proof.Knowledge.recordedKnowledgeSoundness (isPi1 hm) hcc hsz hcommit hopen
          completeness := Pi1.Proof.completeness (isPi1 hm) honest (replays hcirc hce) (sizesFit hm) }

/-- π1's extractor at the verifier circuit of the program. -/
theorem pi1Extractor_eq {c : Spec.VerifierCircuit.Circuit} {e : Spec.VerifierCircuit.Universal.PoolEncoding}
    (hce : VerifierCircuit.Statement.circuit (LeanVM.bytecodeWords d.program) k.capacity = some (c, e)) :
    pi1Extractor d k = Pi1.Statement.extractor LeanPcs.pcsExtractor c (bytecodeOf d.program) k.data.shape
      e.serialize (Pi1.Statement.witnessOf c) := by
  rw [pi1Extractor, hce]

/-- **π1's end theorems**, at π1's extractor, from the facts of π1's deployment. -/
theorem pi1_holds (h : Deployed d r k) : Pi1Theorems d.toProtocol (pi1Extractor d k) := by
  obtain ⟨-, -, c, e, hce, -⟩ := id h.circuit
  rw [pi1Extractor_eq hce]
  exact pi1Theorems h.circuit hce (sized h hce) (h.honest c e hce)

/-- What π2 on π1 takes at a fold, from the hypotheses. -/
theorem chainHypotheses (h : ChainHypotheses d r k) (fold : Spec.Pi2.Fold) :
    Chain.Hypotheses d r k.data.graph fold :=
  have hT := Chain.Complete.witnessCheck_congr (T := Chain.targetOf d fold k.data.graph) (T' := target k fold)
    rfl rfl (iv_eq h.deployed)
  { graphed := graphed h.deployed fold
    recorded := recordedPure h.deployed
    witness := by rw [h.deployed.fixedRoot, hT]; exact h.witness fold
    witnessUniform := fun st ↦ by rw [h.deployed.fixedRoot, hT, hT]; exact h.witnessUniform fold st }

/-- **π2's end theorems on π1**, both folds, from its hypotheses. -/
theorem chain_holds (h : ChainHypotheses d r k) :
    ChainTheorems d r LeanPcs.pcsExtractor Stock.prover plainOuter where
  model := h.model
  contract := contract_holds h
  outerReduction fold := (chainHypotheses h fold).outerReduction
  completeness fold := (chainHypotheses h fold).completeness (pi1Honest h.deployed) Stock.prover

/-- **Every end theorem of `formal/`** (`Security.Pi1.EipTheorems`), from the hypotheses. -/
theorem theorems_hold (h : Hypotheses d r k) :
    EipTheorems d r LeanPcs.pcsExtractor LeanPcs.Zk.zkSimulator Membership.Soundness.membershipExtractor
      Membership.Zk.Compose.simulator (pi1Extractor d k) (Stock.extractor d.program) Stock.prover plainOuter where
  leanPcs := leanPcs_holds
  membership := membership_holds h.membership
  stock := stock_holds d
  pi1 := pi1_holds h.deployed
  chain := chain_holds h.toChainHypotheses

end EipFormal

end
