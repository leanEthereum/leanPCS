module

public import Security.Pi1
public import EipFormal.Class
public import LeanPcs.Sound.PcsExtractor
public import LeanPcs.Zk.IdealWorld
public import Membership.Completeness.Wiring
public import Membership.Soundness.Deployed
public import Membership.Zk.Compose.End.Ideal
public import Pi2.Sound.Cells
public import Chain.Complete.Facts
public import Stock.Bridge
public import VerifierCircuit.Statement
public import Pi1.Statement.Protocol
public import Pi1.Statement.Complete
public import Pi1.Proof.Parts.Decode
public import Pi1.Proof.Parts.Counts

/-!
# The end statements for each guest

`GenericClosed` gives the stock theorems, admission and coverage at maximum capacity, π1 at any admitted capacity,
and the chain for each release with the stated checks. `Closed` specializes it to a published `Class`.
`Hypotheses` describes the intermediate deployment used by `EipFormal.theorems_hold`.
-/

@[expose] public section

namespace EipFormal

open Spec Security Security.Pi1

/-- **What membership's end theorems take**: two checks that the executables of `Test/` evaluate. -/
structure MembershipHypotheses : Prop where
  /-- The denominator of the `b` correction is not the zero polynomial (`lake exe eip-check-wiring`). -/
  wiring : Membership.Completeness.wiringCheck = true
  /-- The deployed index commitment is leanPCS's commitment of the index's words with Keccak-f[1600]
  (`lake exe membership-data-check`). -/
  index : Security.Contracts.MembershipIndexIsDeployed

/-- π1's protocol is the verifier circuit of its program at the capacity `cap`: its cells, its relation and its
serializer. -/
def CircuitIs (m : Protocol) (cap : Capacity) : Prop :=
  VerifierCircuit.Statement.Admitted m.program cap ∧ m.capacity = cap ∧
    ∃ c e, VerifierCircuit.Statement.circuit (LeanVM.bytecodeWords m.program) cap = some (c, e) ∧
      ∃ h : m.Cells = Array UInt64,
        (∀ i w, m.satisfied i w ↔ VerifierCircuit.Statement.satisfied m.program c i (h ▸ w)) ∧
        ∀ w, m.serialize w = e.serialize (h ▸ w)

/-- The program's bytecode as lanes. -/
def bytecodeOf (p : LeanVM.Semantics.LeanIsaProgram) : List UInt64 := (LeanVM.bytecodeWords p).map (·.lane)

/-- The layout of the data `k` at the fixed root `x`. -/
abbrev layoutAt (k : Spec.Inner.Data.Class) (x : Bytes) : Spec.Pi1.Layout := { k.layout with fixed := x }

/-- π1's verifier, setup and circuit digest at the deployment. -/
structure Pi1Is (m : Protocol) (k : Parameters) (c : Spec.VerifierCircuit.Circuit)
    (serialize : Array UInt64 → Option (Bytes × LeanVM.Protocol.Verifier.BytecodeClaim)) : Prop where
  /-- π1 is `Pi1.Statement.protocolOf` at the circuit, with its own prover. -/
  verifier : m = Pi1.Statement.protocolOf m.program k.capacity c serialize (bytecodeOf m.program) k.data.shape
    m.prove
  /-- The bytecode has at most `2^31` words. -/
  size : m.program.logSize ≤ 27
  /-- The caller bounds the range bytes in the IV to fit π1's permutation budget. -/
  length : k.data.shape.length ≤ 2 ^ 16
  /-- `Setup.new` gives the data's layout at each fixed root. -/
  setup : ∀ root : Root, ∃ st, Spec.Pi1.Setup.new c (bytecodeOf m.program) k.data.shape
    (Spec.LeanPcs.digestBytes root.root) = some st ∧ st.layout = layoutAt k.data (Spec.LeanPcs.digestBytes root.root)
  /-- The Keccak-256 digest of the serialized circuit is the data's. -/
  digest : Spec.keccak256 (Spec.Pi1.serialized c) = k.data.circuitDigest

/-- **π1's verifier is the specification's** at the capacity `cap` and the range bytes `shape`, with the circuit `c`
and its serializer. The protocol is `Pi1.Statement.protocolOf` at the program's bytecode, with π1's own prover. The
program has at most `2^27` instructions, and the circuit and the range bytes have the sizes that π1's setup takes. -/
structure Pi1Sized (m : Protocol) (cap : Capacity) (shape : Bytes) (c : Spec.VerifierCircuit.Circuit)
    (serialize : Array UInt64 → Option (Bytes × LeanVM.Protocol.Verifier.BytecodeClaim)) : Prop where
  /-- π1 is `Pi1.Statement.protocolOf` at the circuit, with its own prover. -/
  verifier : m = Pi1.Statement.protocolOf m.program cap c serialize (bytecodeOf m.program) shape m.prove
  /-- The program has at most `2^27` instructions. -/
  size : m.program.logSize ≤ 27
  /-- The circuit has the sizes that π1's setup takes. -/
  counts : Pi1.Statement.Counts c (m.program.logSize + 4)
  /-- The range bytes are at most `2^16`. -/
  shape : shape.length ≤ 2 ^ 16

/-- **π1's deployment is the specification's** at the deployment `k`. A concrete deployment has these facts by its
definition. -/
structure Deployed (d : Deployment) (r : Release) (k : Parameters) : Prop where
  /-- π1's circuit is the verifier circuit of its program at the capacity, which `Admitted` accepts. -/
  circuit : CircuitIs d.toProtocol k.capacity
  /-- π1's verifier is the specification's at that circuit. -/
  pi1 : ∀ c e, VerifierCircuit.Statement.circuit (LeanVM.bytecodeWords d.program) k.capacity = some (c, e) →
    Pi1Is d.toProtocol k c e.serialize
  /-- π1's prover is the Spec prover at that circuit, with the witness of the verifier circuit's generator at the
  capacity. Only completeness reads it. -/
  honest : ∀ c e, VerifierCircuit.Statement.circuit (LeanVM.bytecodeWords d.program) k.capacity = some (c, e) →
    Pi1.Statement.IsHonest d.toProtocol k.capacity c (bytecodeOf d.program) k.data.shape
  /-- In each fold, π2 compiles π1's recorded verifier. -/
  compiled : ∀ fold f, d.compiled fold f =
    ⟨(Chain.targetOf d fold k.data.graph).planAt f, (Chain.targetOf d fold k.data.graph).cellsAt f⟩
  /-- The released fixed root is the deployed one. -/
  fixedRoot : r.fixedRoot = k.data.fixedRoot
  /-- The released roots of σ and the contracts are the deployment's, which the Rust writes. -/
  release : r.sigma = k.release.sigma ∧ r.contract = k.release.contract

/-- π2's target on π1's deployed recording and IV in a fold. `Chain.Complete.witnessCheck` reads no word of the first
table (`Chain.Complete.witnessCheck_congr`), so this target holds a table of one zero word. -/
def target (k : Parameters) (fold : Spec.Pi2.Fold) : Chain.Target :=
  ⟨fold, ⟨0⟩, Vector.replicate 1 0, k.data.graph, k.data.ivAt⟩

/-- π2's verifier view on π1 at the deployment's released roots and each contract's seed prefix are the deployment's
written-out ones (`lake exe pi2-release-check`). -/
def Views (k : Parameters) : Prop :=
  ∀ fold, let inst := (target k fold).instanceAt ⟨k.data.fixedRoot, k.release.sigma fold, []⟩
    inst.spec = k.view fold ∧ (k.release.contract fold).seedPrefix = (k.view fold).fold.name ++ inst.iv

/-- **What π2's end theorems on π1 take.** -/
structure ChainHypotheses (d : Deployment) (r : Release) (k : Parameters) : Prop where
  /-- The deployed constants are the games' (`Security.Pi1.ModelIsDeployed`, `lake exe pi2-release-check` and
  `lake exe pi1-setup-diff`). -/
  model : ModelIsDeployed d r
  /-- The caller certifies the two released verifier graphs at these views. -/
  contracts : Pi2.Contract.IsVerifier k.release k.view
  /-- π2's views and seed prefixes at the deployment are the written-out ones. -/
  views : Views k
  /-- π1's deployment is the specification's at the deployment `k`. -/
  deployed : Deployed d r k
  /-- π2's checks on π1's recorded verifier at the deployed fixed root, in each fold
  (`lake exe pi1-witness-check`). -/
  witness : ∀ fold, Chain.Complete.witnessCheck (target k fold) k.data.fixedRoot = true
  /-- **Assumed**: the check takes at every fixed root its value at the deployed one. -/
  witnessUniform : ∀ fold, Chain.Complete.WitnessUniform (target k fold) k.data.fixedRoot

/-- **What the end theorems take**: π2's on π1, which hold π1's deployment, and membership's. -/
structure Hypotheses (d : Deployment) (r : Release) (k : Parameters) : Prop extends ChainHypotheses d r k where
  /-- Membership's two evaluated checks. -/
  membership : MembershipHypotheses

/-- **π1's extractor** at the deployment `k`: `Pi1.Statement.extractor` at the verifier circuit of the program, the
program's bytecode, the data's range bytes and the circuit's serializer, with the cells' witness. -/
noncomputable def pi1Extractor (d : Deployment) (k : Parameters) : Extractor :=
  match VerifierCircuit.Statement.circuit (LeanVM.bytecodeWords d.program) k.capacity with
  | some (c, e) => Pi1.Statement.extractor LeanPcs.pcsExtractor c (bytecodeOf d.program) k.data.shape
    e.serialize (Pi1.Statement.witnessOf c)
  | none => fun _ _ _ _ ↦ none

/-- M's deployment at the deployment `k`, the program `p`, its verifier circuit `c` with the serializer and the rate
exponent `rate` of the honest stock prover. M's prover is the Spec prover with the witness of the verifier circuit's
generator (`Pi1.Statement.honestProve`). π2 compiles the data's recorded verifier. -/
def deploymentOf (k : Parameters) (p : LeanVM.Semantics.LeanIsaProgram) (c : Spec.VerifierCircuit.Circuit) (serialize :
                                                                                                             Array
                                                                                                                 UInt64
                                                                                                                     →
                                                                                                                         Option (Bytes × LeanVM.Protocol.Verifier.BytecodeClaim)) (rate : Nat) (address : Vector UInt8 20)
    (nonzero : address.toList.any (· != 0) = true) : Deployment where
  toProtocol := Pi1.Statement.protocolOf p k.capacity c serialize (bytecodeOf p) k.data.shape
    (Pi1.Statement.honestProve p k.capacity c (bytecodeOf p) k.data.shape)
  address := address
  nonzero := nonzero
  compile fold f iv := ⟨Spec.Pi2.planOf fold.rows (k.data.graph f) iv,
    Pi2.Sound.cellsOf (Pi2.Circuit.runFlow fold.rows (k.data.graph f) iv)
      (Pi2.Circuit.runTrace fold.rows (k.data.graph f) iv)⟩
  rate := rate

/-- π2's release on π1 at the deployment `k`. -/
def releaseOf (k : Parameters) : Release := ⟨k.release.programIv, k.data.fixedRoot, k.release.sigma, k.release.contract⟩

/-- Data to check against the guest, M's setup and π2's two compiled circuits. -/
structure ReleaseFacts (k : Parameters) (p : LeanVM.Semantics.LeanIsaProgram) (c : Spec.VerifierCircuit.Circuit) : Prop
    where
  /-- Compare the circuit digest in the IV with the digest of the builder's circuit. -/
  digest : Spec.keccak256 (Spec.Pi1.serialized c) = k.data.circuitDigest
  /-- Compare the recorded layout with π1's computed setup at the released root. -/
  setup : ∀ st, Spec.Pi1.Setup.new c (bytecodeOf p) k.data.shape k.data.layout.fixed = some st →
    st.layout = k.data.layout
  /-- Recompute the released commitment of π1's fixed table. -/
  fixedRoot : ∀ st, Spec.Pi1.Setup.new c (bytecodeOf p) k.data.shape k.data.layout.fixed = some st →
    Contracts.keccakCommitment (Pi1.Statement.stackShape st.layout Spec.Pi1.f)
      (Vector.ofFn fun x ↦ st.fixed.getD x 0) = some k.data.fixedRoot
  /-- Check the release's program IV against the guest's bytecode. -/
  programIv : k.release.programIv = LeanVM.Protocol.Verifier.fiatShamirIv (LeanVM.bytecodeWords p)
  /-- Recompute both commitments of π2's setup words. -/
  sigma : ∀ fold, let inst := (target k fold).instanceAt ⟨k.data.fixedRoot, k.release.sigma fold, []⟩
    Contracts.keccakCommitment inst.circuit.setupShape (Spec.Pi2.setupWords inst.circuit) =
      some (k.release.sigma fold)

/-- **The end theorems for each guest**, with π1 independent of the release. -/
structure GenericClosed : Prop where
  /-- leanPCS needs no hypothesis. -/
  leanPcs : LeanPcsTheorems LeanPcs.pcsExtractor LeanPcs.Zk.zkSimulator
  /-- Membership's caller checks the wiring and index commitment. -/
  membership : MembershipHypotheses →
    MembershipTheorems Membership.Soundness.membershipExtractor Membership.Zk.Compose.simulator
  /-- U needs no hypothesis on the deployment. -/
  stock : ∀ d : Deployment, StockTheorems d (Stock.extractor d.program) Stock.prover
  /-- π1's setup allows bytecode log at most 31, four more than the program log. -/
  admitted : ∀ p : LeanVM.Semantics.LeanIsaProgram, p.logSize ≤ 27 →
    VerifierCircuit.Statement.Admitted p LeanVM.Parameters.Whir.maxLogStack
  /-- Stock acceptance checks the announced stack log before reading the opening. -/
  fitsMax : ∀ p i u, acceptsU p i u = true → fits p LeanVM.Parameters.Whir.maxLogStack u = true
  /-- π1 for every bounded guest and admitted capacity.
  The caller bounds the range bytes in the IV to fit π1's permutation budget.
  A capacity below the smallest class or above the stock maximum fails admission. -/
  pi1 : ∀ (p : LeanVM.Semantics.LeanIsaProgram) (cap : Capacity), p.logSize ≤ 27 →
    VerifierCircuit.Statement.Admitted p cap →
    ∃ c e, VerifierCircuit.Statement.circuit (LeanVM.bytecodeWords p) cap = some (c, e) ∧
      ∀ shape : Bytes, shape.length ≤ 2 ^ 16 →
        let b := bytecodeOf p
        let m := Pi1.Statement.protocolOf p cap c e.serialize b shape
          (Pi1.Statement.honestProve p cap c b shape)
        Pi1Theorems m (Pi1.Statement.extractor LeanPcs.pcsExtractor c b shape
          e.serialize (Pi1.Statement.witnessOf c))
  /-- The chain requires an admitted capacity and the same bounds on the program and range bytes as π1.
  The frame requires a nonzero address. The builder equation identifies the released circuit and serializer.
  The caller checks the release data, certifies each contract and compares the verifier views and seed prefixes.
  The caller runs the layout and witness checks in each fold at the released root.
  The compiler branches on constants, so uniformity across roots remains an assumption. -/
  chain : ∀ (k : Parameters) (p : LeanVM.Semantics.LeanIsaProgram) c
      (e : Spec.VerifierCircuit.Universal.PoolEncoding) rate address nonzero,
    let d := deploymentOf k p c e.serialize rate address nonzero
    p.logSize ≤ 27 → VerifierCircuit.Statement.Admitted p k.capacity →
    VerifierCircuit.Statement.circuit (LeanVM.bytecodeWords p) k.capacity = some (c, e) →
    k.data.shape.length ≤ 2 ^ 16 → ReleaseFacts k p c →
    Pi2.Contract.IsVerifier k.release k.view → Views k →
    (∀ fold, Chain.Complete.witnessCheck (target k fold) k.data.fixedRoot = true) →
    (∀ fold, Chain.Complete.WitnessUniform (target k fold) k.data.fixedRoot) →
    ChainTheorems d (releaseOf k) LeanPcs.pcsExtractor Stock.prover plainOuter

/-- The facts of π1's circuit and setup at the deployment `k`, the program `p` and its verifier circuit `(c, e)`
(`lake exe pi1-setup-diff capacity`). -/
structure Pi1Facts (k : Class) (p : LeanVM.Semantics.LeanIsaProgram) (c : Spec.VerifierCircuit.Circuit)
    (e : Spec.VerifierCircuit.Universal.PoolEncoding) : Prop where
  /-- `(c, e)` is the verifier circuit of the program at the capacity. -/
  circuit : VerifierCircuit.Statement.circuit (LeanVM.bytecodeWords p) k.capacity = some (c, e)
  /-- The capacity is admitted. -/
  admitted : VerifierCircuit.Statement.Admitted p k.capacity
  /-- The circuit is well formed. -/
  wellFormed : Pi1.Statement.WellFormed c
  /-- The Keccak-256 digest of the serialized circuit is the data's. -/
  digest : Spec.keccak256 (Spec.Pi1.serialized c) = k.data.circuitDigest
  /-- `Setup.new` at the data's fixed root gives the data's layout. -/
  setup : ∃ st, Spec.Pi1.Setup.new c (bytecodeOf p) k.data.shape k.data.layout.fixed = some st ∧
    st.layout = k.data.layout

/-- The published layout bounds gates, packed elements and constants more tightly than `Pi1.Statement.Counts`.
`Pi1.Proof.counts_universal` proves the generic bounds and pin agreement. -/
structure Pi1Counts (k : Class) (p : LeanVM.Semantics.LeanIsaProgram) (c : Spec.VerifierCircuit.Circuit)
    (e : Spec.VerifierCircuit.Universal.PoolEncoding) : Prop where
  /-- `(c, e)` is the verifier circuit of the program at the capacity. -/
  circuit : VerifierCircuit.Statement.circuit (LeanVM.bytecodeWords p) k.capacity = some (c, e)
  /-- The capacity is admitted. -/
  admitted : VerifierCircuit.Statement.Admitted p k.capacity
  /-- The program has at most `2^27` instructions. -/
  size : p.logSize ≤ 27
  /-- The pins of one cell agree. -/
  pins : ∀ p ∈ c.constants, ∀ q ∈ c.constants, p.1 = q.1 → p.2 = q.2
  /-- The circuit has at most `2^20` gates. -/
  gates : c.gates.size ≤ 2 ^ 20
  /-- The circuit has at most `2^20` packed elements. -/
  packed : (Pi1.Statement.packedOf c).length ≤ 2 ^ 20
  /-- The circuit has at most `2^20` constants. -/
  constants : (Pi1.Statement.constantsOf c).length ≤ 2 ^ 20
  /-- The data's range bytes are at most `2^16`. -/
  shape : k.data.shape.length ≤ 2 ^ 16

/-- The facts of π1's circuit and setup, F's root and the program's IV (`lake exe pi1-setup-diff capacity`), and
the facts of π2's release (`lake exe pi2-release-check`) at the deployment `k`, the program `p` and its verifier circuit
`(c, e)`. -/
structure Facts (k : Class) (p : LeanVM.Semantics.LeanIsaProgram) (c : Spec.VerifierCircuit.Circuit)
    (e : Spec.VerifierCircuit.Universal.PoolEncoding) : Prop extends Pi1Facts k p c e where
  /-- The data's fixed root is leanPCS's commitment with Keccak-f[1600] of the setup's words of `F`. -/
  fixedRoot : ∀ st, Spec.Pi1.Setup.new c (bytecodeOf p) k.data.shape k.data.layout.fixed = some st →
    Contracts.keccakCommitment (Pi1.Statement.stackShape st.layout Spec.Pi1.f)
      (Vector.ofFn fun x ↦ st.fixed.getD x 0) = some k.data.fixedRoot
  /-- The release's IV is the program's (Keccak-256 of the tag and the bytecode). -/
  programIv : k.release.programIv = LeanVM.Protocol.Verifier.fiatShamirIv (LeanVM.bytecodeWords p)
  /-- In each fold, σ's root commits to π2's setup words at the released roots, and the instance has the fold, no
  inner claim and three hashed claims. -/
  release : ∀ fold, let inst := (target k fold).instanceAt ⟨k.data.fixedRoot, k.release.sigma fold, []⟩
    Contracts.keccakCommitment inst.circuit.setupShape (Spec.Pi2.setupWords inst.circuit) =
      some (k.release.sigma fold) ∧
    inst.spec.fold = fold ∧ inst.innerCalls = [] ∧ inst.circuit.reads = [.hash, .hash, .hash]

/-- **Every end theorem of `formal/` at the deployment `k`**, each part from its own hypotheses, at π1's deployment at
the capacity for each program `p`, verifier circuit `(c, e)`, rate exponent of the honest stock prover and contract
address. -/
structure Closed (k : Class) : Prop where
  /-- leanPCS's end theorems, from no hypothesis. -/
  leanPcs : LeanPcsTheorems LeanPcs.pcsExtractor LeanPcs.Zk.zkSimulator
  /-- Membership's end theorems, from its two evaluated checks. -/
  membership : MembershipHypotheses →
    MembershipTheorems Membership.Soundness.membershipExtractor Membership.Zk.Compose.simulator
  /-- U's end theorems, from no hypothesis. -/
  stock : ∀ p c (e : Spec.VerifierCircuit.Universal.PoolEncoding) rate address nonzero,
    StockTheorems (deploymentOf k p c e.serialize rate address nonzero) (Stock.extractor p) Stock.prover
  /-- π1's end theorems, from the sizes of π1's circuit. -/
  pi1 : ∀ p c e rate address nonzero, let d := deploymentOf k p c e.serialize rate address nonzero
    Pi1Counts k p c e → Pi1Theorems d.toProtocol (pi1Extractor d k)
  /-- π2's end theorems on π1, from the facts, π2's views and checks at the deployment's fixed root, and the
  assumption `witnessUniform`. -/
  chain : ∀ p c e rate address nonzero, let d := deploymentOf k p c e.serialize rate address nonzero
    Facts k p c e → Views k → (∀ fold, Chain.Complete.witnessCheck (target k fold) k.data.fixedRoot = true) →
    (∀ fold, Chain.Complete.WitnessUniform (target k fold) k.data.fixedRoot) →
    ChainTheorems d (releaseOf k) LeanPcs.pcsExtractor Stock.prover plainOuter

end EipFormal

end
