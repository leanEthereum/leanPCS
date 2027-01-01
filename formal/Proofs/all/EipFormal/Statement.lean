module

public import LeanPCS.Security.Middle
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
public import Middle.Statement.Protocol
public import Middle.Statement.Complete
public import Middle.Proof.Parts.Decode
public import Middle.Proof.Parts.Counts

/-!
# The end statements at a deployment of M and at a deployed capacity

What the end theorems take and what they state, with no proof. `Hypotheses` holds the hypotheses of the end theorem
`EipFormal.theorems_hold` at a deployment of M and its release: membership's two evaluated checks
(`MembershipHypotheses`) and π2's on M (`ChainHypotheses`), which hold the facts of M's deployment (`Deployed`), the
evaluated checks of π2 at the deployed fixed root and one assumption (`witnessUniform`). `Closed` is every end theorem
at a deployment `Class`, M's deployment at its capacity (`deploymentOf`) and its release (`releaseOf`), each part from
its own hypotheses. These are the facts that the runners evaluate (`MiddleFacts`, `Facts`, `Views`, `witness`),
membership's two checks and the assumption.
-/

open LeanPCS

@[expose] public section

namespace EipFormal

open Spec Security Security.Middle

/-- **What membership's end theorems take**: two checks that the executables of `Test/` evaluate. -/
structure MembershipHypotheses : Prop where
  /-- The denominator of the `b` correction is not the zero polynomial (`lake exe eip-check-wiring`). -/
  wiring : Membership.Completeness.wiringCheck = true
  /-- The deployed index commitment is leanPCS's commitment of the index's words with Keccak-f[1600]
  (`lake exe membership-data-check`). -/
  index : Security.Contracts.MembershipIndexIsDeployed

/-- M's protocol is the verifier circuit of its program at the capacity `cap`: its cells, its relation and its
serializer. -/
def CircuitIs (m : Protocol) (cap : Capacity) : Prop :=
  VerifierCircuit.Statement.Admitted m.program cap ∧ m.capacity = cap ∧
    ∃ c e, VerifierCircuit.Statement.circuit (LeanIsa.bytecodeWords m.program) cap = some (c, e) ∧
      ∃ h : m.Cells = Array UInt64,
        (∀ i w, m.satisfied i w ↔ VerifierCircuit.Statement.satisfied m.program c i (h ▸ w)) ∧
        ∀ w, m.serialize w = e.serialize (h ▸ w)

/-- The program's bytecode as lanes. -/
def bytecodeOf (p : LeanIsa.LeanIsaProgram) : List UInt64 := (LeanIsa.bytecodeWords p).map (·.lane)

/-- The layout of the data `k` at the fixed root `x`. -/
abbrev layoutAt (k : Spec.Inner.Data.Class) (x : Bytes) : Spec.Middle.Layout := { k.layout with fixed := x }

/-- **M's verifier is the specification's** at the deployment `k`, the circuit `c` of the verifier circuit and its
serializer. The protocol is `Middle.Statement.protocolOf` at the program's bytecode and the data's range bytes, with
M's own prover, by the definition of a deployment. The circuit is well formed, `Setup.new` gives the data's layout at
each fixed root, and the IV binds the data's circuit digest. These three are facts of the deployed circuit, which the
Rust writes. -/
structure MiddleIs (m : Protocol) (k : Class) (c : Spec.VerifierCircuit.Circuit)
    (serialize : Array UInt64 → Option (Bytes × Spec.Verifier.BytecodeClaim)) : Prop where
  /-- M is `Middle.Statement.protocolOf` at the circuit, with its own prover. -/
  verifier : m = Middle.Statement.protocolOf m.program k.capacity c serialize (bytecodeOf m.program) k.data.shape
    m.prove
  /-- The circuit is well formed. -/
  wellFormed : Middle.Statement.WellFormed c
  /-- `Setup.new` gives the data's layout at each fixed root. -/
  setup : ∀ root : Root, ∃ st, Spec.Middle.Setup.new c (bytecodeOf m.program) k.data.shape
    (Spec.LeanPcs.digestBytes root.root) = some st ∧ st.layout = layoutAt k.data (Spec.LeanPcs.digestBytes root.root)
  /-- The Keccak-256 digest of the serialized circuit is the data's. -/
  digest : Spec.keccak256 (Spec.Middle.serialized c) = k.data.circuitDigest

/-- **M's verifier is the specification's** at the capacity `cap` and the range bytes `shape`, with the circuit `c`
and its serializer. The protocol is `Middle.Statement.protocolOf` at the program's bytecode, with M's own prover. The
program has at most `2^27` instructions, and the circuit and the range bytes have the sizes that M's setup takes. -/
structure MiddleSized (m : Protocol) (cap : Capacity) (shape : Bytes) (c : Spec.VerifierCircuit.Circuit)
    (serialize : Array UInt64 → Option (Bytes × Spec.Verifier.BytecodeClaim)) : Prop where
  /-- M is `Middle.Statement.protocolOf` at the circuit, with its own prover. -/
  verifier : m = Middle.Statement.protocolOf m.program cap c serialize (bytecodeOf m.program) shape m.prove
  /-- The program has at most `2^27` instructions. -/
  size : m.program.logSize ≤ 27
  /-- The circuit has the sizes that M's setup takes. -/
  counts : Middle.Statement.Counts c (m.program.logSize + 4)
  /-- The range bytes are at most `2^16`. -/
  shape : shape.length ≤ 2 ^ 16

/-- **M's deployment is the specification's** at the deployment `k`. A concrete deployment has these facts by its
definition. -/
structure Deployed (d : Deployment) (r : Release) (k : Class) : Prop where
  /-- M's circuit is the verifier circuit of its program at the capacity, which `Admitted` accepts. -/
  circuit : CircuitIs d.toProtocol k.capacity
  /-- M's verifier is the specification's at that circuit. -/
  middle : ∀ c e, VerifierCircuit.Statement.circuit (LeanIsa.bytecodeWords d.program) k.capacity = some (c, e) →
    MiddleIs d.toProtocol k c e.serialize
  /-- M's prover is the Spec prover at that circuit, with the witness of the verifier circuit's generator at the
  capacity. Only completeness reads it. -/
  honest : ∀ c e, VerifierCircuit.Statement.circuit (LeanIsa.bytecodeWords d.program) k.capacity = some (c, e) →
    Middle.Statement.IsHonest d.toProtocol k.capacity c (bytecodeOf d.program) k.data.shape
  /-- In each fold, π2 compiles M's recorded verifier. -/
  compiled : ∀ fold f, d.compiled fold f =
    ⟨(Chain.targetOf d fold k.data.graph).planAt f, (Chain.targetOf d fold k.data.graph).cellsAt f⟩
  /-- The released fixed root is the deployed one. -/
  fixedRoot : r.fixedRoot = k.data.fixedRoot
  /-- The released roots of σ and the contracts are the deployment's, which the Rust writes. -/
  release : r.sigma = k.release.sigma ∧ r.contract = k.release.contract

/-- π2's target on M's deployed recording and IV in a fold. `Chain.Complete.witnessCheck` reads no word of the first
table (`Chain.Complete.witnessCheck_congr`), so this target holds a table of one zero word. -/
def target (k : Class) (fold : Spec.Pi2.Fold) : Chain.Target :=
  ⟨fold, ⟨0, Spec.Frame.logInvRate⟩, Vector.replicate 1 0, k.data.graph, k.data.ivAt⟩

/-- π2's verifier view on M at the deployment's released roots and each contract's seed prefix are the deployment's
written-out ones (`lake exe pi2-release-check`). With them each released contract is π2's verifier
(`Class.contracts`). -/
def Views (k : Class) : Prop :=
  ∀ fold, let inst := (target k fold).instanceAt ⟨k.data.fixedRoot, k.release.sigma fold, []⟩
    inst.spec = k.view fold ∧ (k.release.contract fold).seedPrefix = (k.view fold).fold.name ++ inst.iv

/-- **What π2's end theorems on M take.** -/
structure ChainHypotheses (d : Deployment) (r : Release) (k : Class) : Prop where
  /-- The deployed constants are the games' (`Security.Middle.ModelIsDeployed`, `lake exe pi2-release-check` and
  `lake exe middle-setup-diff`). -/
  model : ModelIsDeployed d r
  /-- π2's views and seed prefixes at the deployment are the written-out ones. -/
  views : Views k
  /-- M's deployment is the specification's at the deployment `k`. -/
  deployed : Deployed d r k
  /-- π2's checks on M's recorded verifier at the deployed fixed root, in each fold
  (`lake exe middle-witness-check`). -/
  witness : ∀ fold, Chain.Complete.witnessCheck (target k fold) k.data.fixedRoot = true
  /-- **Assumed**: the check takes at every fixed root its value at the deployed one. -/
  witnessUniform : ∀ fold, Chain.Complete.WitnessUniform (target k fold) k.data.fixedRoot

/-- **What the end theorems take**: π2's on M, which hold M's deployment, and membership's. -/
structure Hypotheses (d : Deployment) (r : Release) (k : Class) : Prop extends ChainHypotheses d r k where
  /-- Membership's two evaluated checks. -/
  membership : MembershipHypotheses

/-- **M's extractor** at the deployment `k`: `Middle.Statement.extractor` at the verifier circuit of the program, the
program's bytecode, the data's range bytes and the circuit's serializer, with the cells' witness. -/
noncomputable def middleExtractor (d : Deployment) (k : Class) : Extractor :=
  match VerifierCircuit.Statement.circuit (LeanIsa.bytecodeWords d.program) k.capacity with
  | some (c, e) => Middle.Statement.extractor LeanPcs.pcsExtractor c (bytecodeOf d.program) k.data.shape
    e.serialize (Middle.Statement.witnessOf c)
  | none => fun _ _ _ _ ↦ none

/-- M's deployment at the deployment `k`, the program `p`, its verifier circuit `c` with the serializer and the rate
exponent `rate` of the honest stock prover. M's prover is the Spec prover with the witness of the verifier circuit's
generator (`Middle.Statement.honestProve`). π2 compiles the data's recorded verifier. -/
def deploymentOf (k : Class) (p : LeanIsa.LeanIsaProgram) (c : Spec.VerifierCircuit.Circuit)
    (serialize : Array UInt64 → Option (Bytes × Spec.Verifier.BytecodeClaim)) (rate : Nat) (address : Vector UInt8 20)
    (nonzero : address.toList.any (· != 0) = true) : Deployment where
  toProtocol := Middle.Statement.protocolOf p k.capacity c serialize (bytecodeOf p) k.data.shape
    (Middle.Statement.honestProve p k.capacity c (bytecodeOf p) k.data.shape)
  address := address
  nonzero := nonzero
  compile fold f iv := ⟨Spec.Pi2.planOf fold.rows (k.data.graph f) iv,
    Pi2.Sound.cellsOf (Pi2.Circuit.runFlow fold.rows (k.data.graph f) iv)
      (Pi2.Circuit.runTrace fold.rows (k.data.graph f) iv)⟩
  rate := rate

/-- π2's release on M at the deployment `k`. -/
def releaseOf (k : Class) : Release := ⟨k.release.programIv, k.data.fixedRoot, k.release.sigma, k.release.contract⟩

/-- The facts of M's circuit and setup at the deployment `k`, the program `p` and its verifier circuit `(c, e)`
(`lake exe middle-setup-diff capacity`). -/
structure MiddleFacts (k : Class) (p : LeanIsa.LeanIsaProgram) (c : Spec.VerifierCircuit.Circuit)
    (e : Spec.VerifierCircuit.Universal.PoolEncoding) : Prop where
  /-- `(c, e)` is the verifier circuit of the program at the capacity. -/
  circuit : VerifierCircuit.Statement.circuit (LeanIsa.bytecodeWords p) k.capacity = some (c, e)
  /-- The capacity is admitted. -/
  admitted : VerifierCircuit.Statement.Admitted p k.capacity
  /-- The circuit is well formed. -/
  wellFormed : Middle.Statement.WellFormed c
  /-- The Keccak-256 digest of the serialized circuit is the data's. -/
  digest : Spec.keccak256 (Spec.Middle.serialized c) = k.data.circuitDigest
  /-- `Setup.new` at the data's fixed root gives the data's layout. -/
  setup : ∃ st, Spec.Middle.Setup.new c (bytecodeOf p) k.data.shape k.data.layout.fixed = some st ∧
    st.layout = k.data.layout

/-- The sizes of M's circuit at the deployment `k`, the program `p` and its verifier circuit `(c, e)`. The program has
at most `2^27` instructions, and the circuit and the data's range bytes have the sizes that M's setup takes. -/
structure MiddleCounts (k : Class) (p : LeanIsa.LeanIsaProgram) (c : Spec.VerifierCircuit.Circuit)
    (e : Spec.VerifierCircuit.Universal.PoolEncoding) : Prop where
  /-- `(c, e)` is the verifier circuit of the program at the capacity. -/
  circuit : VerifierCircuit.Statement.circuit (LeanIsa.bytecodeWords p) k.capacity = some (c, e)
  /-- The capacity is admitted. -/
  admitted : VerifierCircuit.Statement.Admitted p k.capacity
  /-- The program has at most `2^27` instructions. -/
  size : p.logSize ≤ 27
  /-- The circuit has the sizes that M's setup takes. -/
  counts : Middle.Statement.Counts c (p.logSize + 4)
  /-- The data's range bytes are at most `2^16`. -/
  shape : k.data.shape.length ≤ 2 ^ 16

/-- The facts of M's circuit and setup, F's root and the program's IV (`lake exe middle-setup-diff capacity`), and
the facts of π2's release (`lake exe pi2-release-check`) at the deployment `k`, the program `p` and its verifier circuit
`(c, e)`. -/
structure Facts (k : Class) (p : LeanIsa.LeanIsaProgram) (c : Spec.VerifierCircuit.Circuit)
    (e : Spec.VerifierCircuit.Universal.PoolEncoding) : Prop extends MiddleFacts k p c e where
  /-- The data's fixed root is leanPCS's commitment with Keccak-f[1600] of the setup's words of `F`. -/
  fixedRoot : ∀ st, Spec.Middle.Setup.new c (bytecodeOf p) k.data.shape k.data.layout.fixed = some st →
    Contracts.keccakCommitment (Middle.Statement.stackShape st.layout Spec.Middle.f)
      (Vector.ofFn fun x ↦ st.fixed.getD x 0) = some k.data.fixedRoot
  /-- The release's IV is the program's (Keccak-256 of the tag and the bytecode). -/
  programIv : k.release.programIv = Verifier.fiatShamirIv (LeanIsa.bytecodeWords p)
  /-- In each fold, σ's root commits to π2's setup words at the released roots, and the instance has the fold, no
  inner claim and three hashed claims. -/
  release : ∀ fold, let inst := (target k fold).instanceAt ⟨k.data.fixedRoot, k.release.sigma fold, []⟩
    Contracts.keccakCommitment inst.circuit.setupShape (Spec.Pi2.setupWords inst.circuit) =
      some (k.release.sigma fold) ∧
    inst.spec.fold = fold ∧ inst.innerCalls = [] ∧ inst.circuit.reads = [.hash, .hash, .hash]

/-- **Every end theorem of `formal/` at the deployment `k`**, each part from its own hypotheses, at M's deployment at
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
  /-- M's end theorems, from the sizes of M's circuit. -/
  middle : ∀ p c e rate address nonzero, let d := deploymentOf k p c e.serialize rate address nonzero
    MiddleCounts k p c e → MiddleTheorems d.toProtocol (middleExtractor d k)
  /-- π2's end theorems on M, from the facts, π2's views and checks at the deployment's fixed root, and the
  assumption `witnessUniform`. -/
  chain : ∀ p c e rate address nonzero, let d := deploymentOf k p c e.serialize rate address nonzero
    Facts k p c e → Views k → (∀ fold, Chain.Complete.witnessCheck (target k fold) k.data.fixedRoot = true) →
    (∀ fold, Chain.Complete.WitnessUniform (target k fold) k.data.fixedRoot) →
    ChainTheorems d (releaseOf k) LeanPcs.pcsExtractor Stock.prover plainOuter

end EipFormal

end
