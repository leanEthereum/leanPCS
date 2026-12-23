module

public import Spec.Pi1.Verifier
public import Std.Data.HashMap

/-!
# π1: the recorded verifier

`crates/leanvm/statement/src/evm/record.rs` (`Node`, `Graph`, `Sym`, `Recorder`) and
`crates/leanvm/univariate/src/contract.rs` (`record_verifier_with`, `calls`): π1-rec4's verifier (`reduce`) run on
the recording scalar. A scalar is a node of a graph, its operands earlier nodes; every operation of the verifier
appends its node (hash-consed: one node per distinct operation), folding constants as the Rust's `Sym` does; every
read of the stream is a node at its byte offset, every challenge a node of the Keccak-256 chain. The graph is what
π2's circuit is compiled from. `Data/Graph.lean` holds the Rust's recording at the reference shape;
`graphsAgree` compares it with this one.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters

/-- **A recorded value** (`record::Node`); operands are indices of earlier nodes. -/
inductive Node where
  /-- An element of `E`, its limbs `c0 + c1 y + c2 y²`. -/
  | const (c0 c1 c2 : UInt64)
  /-- Word `k` of the public input, a 64-bit number. -/
  | statement (k : Nat)
  /-- The stream's `len` bytes at `offset`, big-endian: a scalar (`24`), a root's head (`16`), an integer (`≤ 8`). -/
  | input (offset len : Nat)
  | add (a b : Nat)
  | mul (a b : Nat)
  /-- The transcript's seed: the hash of the name, the contract's IV and the public input. -/
  | seed
  /-- The transcript's step: the hash of the state `state` and of the stream's bytes `from .. to`. -/
  | hash (state «from» to : Nat)
  /-- A state's low 192 bits: a challenge. -/
  | low (h : Nat)
  /-- A state's low 160 bits: a narrow challenge. -/
  | narrow (h : Nat)
  /-- Challenge `k ≥ 1` of the wide draw whose hash is `h`. -/
  | wide (h k : Nat)
  /-- `(v >> shift) mod 2^width` of an integer `v`. -/
  | bits (v shift width : Nat)
  /-- The ring switch's weight at a point: kernel `kernel` of the graph's kernels, `n` coordinates. -/
  | ringWeight (kernel n : Nat)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- **A word of a claim** (`codegen::Word`): a node's value, a constant word, the stream's 32 bytes at an offset. -/
inductive Word where
  | node (id : Nat)
  | const (w : Nat)
  | stream (at_ : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- **A recorded verifier** (`record::Graph` and `contract::calls`): its nodes in creation order, the values it
requires zero and nonzero, each ring-weight node's operands (the point, `1 + r`, the map), its claims' words (root's
two words, out-of-domain answer, point, value), the stream's length. -/
structure Graph where
  nodes : Array Node
  zero : List Nat
  nonzero : List Nat
  kernels : Array (List Nat)
  calls : List (List Word)
  streamLen : Nat
  deriving Inhabited, DecidableEq

/-- **The recorder's state** (`Graph` and `Recorder`): the nodes and their index, the checks, the kernels, and the
channel: the state's node, the bytes read, the bytes absorbed, where the roots start. -/
structure Recorder where
  nodes : Array Node
  index : Std.HashMap Node Nat
  zero : Array Nat
  kernels : Array (List Nat)
  state : Nat
  cursor : Nat
  absorbed : Nat
  roots : Array Nat

/-- The recorder's monad (it never rejects a valid shape). -/
abbrev RecordM := ExceptT Error (StateM Recorder)

namespace Record

/-- `Sym::new(node)`: the node's index, appended if new. -/
def node (n : Node) : RecordM Nat := do
  let r ← get
  match r.index.get? n with
  | some i => pure i
  | none =>
    set { r with nodes := r.nodes.push n, index := r.index.insert n r.nodes.size }
    pure r.nodes.size

/-- `constant_of`: a node's value if it is a constant. -/
def value (i : Nat) : RecordM (Option E) := do
  match (← get).nodes[i]? with
  | some (.const c0 c1 c2) => pure (some (eNew c0 c1 c2))
  | _ => pure none

/-- `Sym::constant`. -/
def const (x : E) : RecordM Nat := node (.const x.c0.lane x.c1.lane x.c2.lane)

/-- `Sym + Sym`: constants folded, `0` absorbed, `a + a = 0`. -/
def add (a b : Nat) : RecordM Nat := do
  match ← value a, ← value b with
  | some x, some y => const (x + y)
  | some x, _ => if x == 0 then pure b else if a == b then const 0 else node (.add (min a b) (max a b))
  | _, some y => if y == 0 then pure a else if a == b then const 0 else node (.add (min a b) (max a b))
  | none, none => if a == b then const 0 else node (.add (min a b) (max a b))

/-- `Sym * Sym`: constants folded, `0` absorbing, `1` neutral. -/
def mul (a b : Nat) : RecordM Nat := do
  match ← value a, ← value b with
  | some x, some y => const (x * y)
  | some x, none => if x == 0 then const 0 else if x == 1 then pure b else node (.mul (min a b) (max a b))
  | none, some y => if y == 0 then const 0 else if y == 1 then pure a else node (.mul (min a b) (max a b))
  | none, none => node (.mul (min a b) (max a b))

/-- A read of the stream: a node at the cursor. -/
def input (len : Nat) : RecordM Nat := do
  let i ← node (.input (← get).cursor len)
  modify fun r ↦ { r with cursor := r.cursor + len }
  pure i

/-- The transcript's step: the hash of the state and the bytes since the last challenge. -/
def step : RecordM Nat := do
  let r ← get
  let h ← node (.hash r.state r.absorbed r.cursor)
  modify fun r ↦ { r with state := h, absorbed := r.cursor }
  pure h

end Record

/-- **The recording scalar** (`impl Scalar for Sym`, `impl Channel<Sym> for Recorder`). -/
instance : Channel Nat RecordM where
  const := Record.const
  add := Record.add
  mul := Record.mul
  bits v shift width := do
    match ← Record.value v with
    | some x => Record.const (eBits x shift width)
    | none => Record.node (.bits v shift (min width 255))
  ringWeight point onePlusR map := do
    modify fun r ↦ { r with kernels := r.kernels.push (point ++ onePlusR ++ map) }
    Record.node (.ringWeight ((← get).kernels.size - 1) point.length)
  same a b := a == b
  nextScalar := Record.input 24
  nextRoot := do
    modify fun r ↦ { r with roots := r.roots.push r.cursor }
    pure (← Record.input 16, ← Record.input 24)
  nextInteger bytes := Record.input bytes
  sample := do Record.node (.low (← Record.step))
  sampleNarrow := do Record.node (.narrow (← Record.step))
  sampleWide count := do
    let h ← Record.step
    pure ((← Record.node (.low h)) :: (← (List.range' 1 (count - 1)).mapM fun k ↦ Record.node (.wide h k)))
  requireZero v := modify fun r ↦ { r with zero := r.zero.push v }
  reject e := throw e

/-- A 32-byte word as a number, big-endian. -/
def wordNat (bytes : Bytes) : Nat := Spec.beNat bytes

/-- **The claims' words** (`contract::calls`): each opening's root (`C1`, `C2`: the stream's words at the root's
offset and 32 bytes on; the setup's: its 40 bytes as two words, the last 8 bytes then zeros), out-of-domain answer
(a node, or the setup's as a constant word), point and value. -/
def callWords (setup : LeanPcs.Commitment) (roots : List Nat) (reduced : Reduced Nat) : List (List Word) :=
  let f := LeanPcs.digestBytes setup.root
  let fRoot := [Word.const (wordNat (f.take 32)), .const (wordNat (f.drop 32 ++ List.replicate 24 0))]
  reduced.openings.map fun (commitment, point, value) ↦
    let (root, ood) := match commitment with
      | .c1 => ([Word.stream (roots.getD 0 0), .stream (roots.getD 0 0 + 32)], Word.node reduced.oods.1)
      | .c2 => ([Word.stream (roots.getD 1 0), .stream (roots.getD 1 0 + 32)], Word.node reduced.oods.2)
      | .setup => (fRoot, Word.const (wordNat (scalarBytes setup.oodValue)))
    root ++ [ood] ++ point.map Word.node ++ [.node value]

/-- **π1-rec4's verifier recorded** (`record_verifier_with`) at a shape, for a contract binding the setup commitment
`setup` (the graph's nodes do not depend on it; its claims' constant words do). -/
def record (shape : Shape) (setup : LeanPcs.Commitment) : Graph :=
  let run : RecordM (Reduced Nat) := do
    let seed ← Record.node .seed
    modify fun r ↦ { r with state := seed }
    let words ← (List.range 4).mapM fun k ↦ Record.node (.statement k)
    reduce shape words
  let start : Recorder := ⟨#[], {}, #[], #[], 0, 0, 0, #[]⟩
  let (result, r) := (run.run).run start
  match result with
  | .ok reduced => ⟨r.nodes, r.zero.toList, [], r.kernels, callWords setup r.roots.toList reduced, r.cursor⟩
  | .error _ => default

end Spec.Pi1

end
