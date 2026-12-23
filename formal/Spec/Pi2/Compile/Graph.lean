module

public import Spec.Pi2.Layout
public import Std.Data.HashMap

/-!
# π2's compiler: π1's recorded graph and its expansion

`crates/leanvm/statement/src/evm/record.rs` (`Node`, `Graph`, the recorder's `Sym`: hash-consing, constant folding,
`x + 0`, `x · 1`, `x · 0`, `x + x` simplified, operands ordered), `crates/leanvm/statement/src/ring_tower.rs`
(`weight_at`), `crates/leanvm/rec/src/circuit/compile.rs` (`expand`, `live`, `hashed_claims`) and what the compiler
reads of π1's recording (`leanvm_univariate::contract::{Recorded, calls}`): the graph, the claims' words, where the
stream holds the roots, its length, the contract's IV.
-/

@[expose] public section

namespace Spec.Pi2.Compile

open LeanVM.Parameters

/-- **A recorded value** (`record::Node`): π1's recorder's (`Spec.Pi1.Node`). -/
abbrev Node := Spec.Pi1.Node

/-- **A word of a claim** (`codegen::Word`). -/
inductive Word where
  | node (id : Nat)
  | const (bytes : Bytes)
  /-- The stream's word at this byte offset. -/
  | stream (at_ : Nat)
  deriving Inhabited, DecidableEq

/-- **What the compiler reads of π1's recording** (`contract::Recorded`, `contract::calls`): the graph's nodes,
checks and kernels; the claims' words (`LeanClaim::words`: the root's two, the out-of-domain answer, the point, the
value); where the stream holds the two roots; its length; the contract's IV (`Recorded::iv` of the program's); the
claims the circuit may hash (`hashed_claims` of its Fiat–Shamir shape). -/
structure Pi1Record where
  nodes : Array Node
  zero : List Nat
  nonzero : List Nat
  kernels : Array (List Nat)
  calls : List (List Word)
  rootsAt : List Nat
  streamLen : Nat
  iv : Bytes
  hashable : List Nat
  deriving Inhabited

/-- A claim's word as π1's recorder writes it (`Spec.Pi1.Word`): a constant word as its 32 bytes. -/
def Word.ofPi1 : Spec.Pi1.Word → Word
  | .node id => .node id
  | .const w => .const (beBytes 32 w)
  | .stream at_ => .stream at_

/-- The claims the circuit may hash (`compile::HASHED_CLAIMS`): π1-rec4's three. -/
def hashedClaims : List Nat := [0, 1, 2]

/-- **π1's recording as the compiler reads it**, from π1's recorded graph (`Spec.Pi1.record`, `Spec.Pi1.Data.graph`)
and π1's contract IV (`Spec.Pi1.contractIv`): the roots' offsets are where `C1`'s and `C2`'s claims read their roots
(each claim's first word, when it is the stream's: `contract::calls`). -/
def Pi1Record.ofGraph (g : Spec.Pi1.Graph) (iv : Bytes) : Pi1Record where
  nodes := g.nodes
  zero := g.zero
  nonzero := g.nonzero
  kernels := g.kernels
  calls := g.calls.map (·.map Word.ofPi1)
  rootsAt := g.calls.filterMap fun words ↦ match words with
    | .stream at_ :: _ => some at_
    | _ => none
  streamLen := g.streamLen
  iv := iv
  hashable := hashedClaims

/-- π1's contract name (`contract::NAME`), which the seed hashes. -/
def pi1Name : Bytes := Spec.Pi1.name

/-! ## The recorder (`record::Sym`) -/

/-- The recorder's graph: its nodes, and the index of each (hash-consing). -/
structure Rec where
  nodes : Array Node
  index : Std.HashMap Node Nat

/-- An empty recorder. -/
def Rec.empty : Rec := ⟨#[], {}⟩

/-- The recorder's monad. -/
abbrev RM := StateM Rec

/-- `Sym::new`: the node's index, made if new. -/
def symNew (node : Node) : RM Nat := modifyGet fun r ↦
  match r.index.get? node with
  | some i => (i, r)
  | none => (r.nodes.size, ⟨r.nodes.push node, r.index.insert node r.nodes.size⟩)

/-- The element of a constant node. -/
def constOf (node : Node) : Option E :=
  match node with
  | .const a b c => some ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩
  | _ => none

/-- `Sym::constant`. -/
def symConst (x : E) : RM Nat := symNew (.const x.c0.lane x.c1.lane x.c2.lane)

/-- A node's constant, if it is one. -/
def symValue (i : Nat) : RM (Option E) := do return constOf ((← get).nodes.getD i default)

/-- `Sym + Sym`. -/
def symAdd (a b : Nat) : RM Nat := do
  match ← symValue a, ← symValue b with
  | some x, some y => symConst (x + y)
  | some x, _ => if x = 0 then pure b else if a = b then symConst 0 else symNew (.add (min a b) (max a b))
  | _, some y => if y = 0 then pure a else if a = b then symConst 0 else symNew (.add (min a b) (max a b))
  | none, none => if a = b then symConst 0 else symNew (.add (min a b) (max a b))

/-- `Sym · Sym`. -/
def symMul (a b : Nat) : RM Nat := do
  let (x, y) := (← symValue a, ← symValue b)
  match x, y with
  | some x, some y => symConst (x * y)
  | _, _ =>
    if x = some 0 ∨ y = some 0 then symConst 0
    else if x = some 1 then pure b
    else if y = some 1 then pure a
    else symNew (.mul (min a b) (max a b))

/-- `E::bits` of an integer element: `(c0 >> shift) mod 2^width`. -/
def eBits (x : E) (shift width : Nat) : E :=
  let mask : UInt64 := if width ≥ 64 then 0xFFFFFFFFFFFFFFFF else ((1 : UInt64) <<< width.toUInt64) - 1
  ⟨⟨(x.c0.lane >>> shift.toUInt64) &&& mask⟩, 0, 0⟩

/-- `Sym::bits`. -/
def symBits (v shift width : Nat) : RM Nat := do
  match ← symValue v with
  | some x => symConst (eBits x shift width)
  | none => symNew (.bits v shift (min width 255))

/-- `x · x`, `times` times. -/
def symFrobenius (x : Nat) : Nat → RM Nat
  | 0 => pure x
  | t + 1 => do symFrobenius (← symMul x x) t

/-- **`ring_tower::weight_at` on symbols** (`K_BITS = 64`), the Rust's operations in its order. -/
def symWeightAt (point onePlusR map : List Nat) : RM Nat := do
  let one ← symConst 1
  let mut chain := point
  let mut g : Array Nat := #[]
  for k in [0:64] do
    if k > 0 then chain ← chain.mapM fun c ↦ symMul c c
    let mut acc := one
    for (c, a) in chain.zip onePlusR do
      acc ← symMul acc (← symAdd a c)
    g := g.push acc
  for (f, j) in map.zipIdx do
    let step := 2 ^ j
    let mut power := f
    for i in [0:64 / (2 * step)] do
      let k := 2 * step * i
      if k > 0 then power ← symFrobenius power (2 * step)
      let m ← symMul power (g.getD (k + step) 0)
      g := g.set! k (← symAdd (g.getD k 0) m)
  return g.getD 0 0

/-- **The graph replayed with every ring-switch kernel expanded** (`compile::expand`): the expanded nodes and each
original node's image. -/
def expand (g : Pi1Record) : Array Node × Array Nat :=
  let run : RM (Array Nat) := g.nodes.foldlM (init := #[]) fun map node ↦ do
    let m := fun (id : Nat) ↦ map.getD id 0
    let s ← match node with
      | .const a b c => symConst ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩
      | .statement _ | .input _ _ | .seed => symNew node
      | .add a b => symAdd (m a) (m b)
      | .mul a b => symMul (m a) (m b)
      | .hash s f t => symNew (.hash (m s) f t)
      | .low h => symNew (.low (m h))
      | .narrow h => symNew (.narrow (m h))
      | .wide h k => symNew (.wide (m h) k)
      | .bits v shift width => symBits (m v) shift width
      | .ringWeight k n =>
        let ops := (g.kernels.getD k []).map m
        symWeightAt (ops.take n) ((ops.drop n).take n) (ops.drop (2 * n))
    return map.push s
  let (map, r) := run.run Rec.empty
  (r.nodes, map)

/-- A node's operands (`compile::operands`, on an expanded graph: no kernel). -/
def operands : Node → List Nat
  | .add a b | .mul a b => [a, b]
  | .hash s _ _ => [s]
  | .low h | .narrow h | .wide h _ | .bits h _ _ => [h]
  | _ => []

/-- The nodes `outputs` read, through their operands (`compile::live`): a depth-first search, each step popping one
entry of the stack (`fuel` bounds the steps: the outputs and two operands a node suffice). -/
def live (nodes : Array Node) (outputs : List Nat) : Array Bool :=
  go (outputs.length + 2 * nodes.size + 1) (Array.replicate nodes.size false) outputs
where
  go : Nat → Array Bool → List Nat → Array Bool
    | 0, seen, _ => seen
    | _ + 1, seen, [] => seen
    | fuel + 1, seen, id :: stack =>
      if seen.getD id true then go fuel seen stack
      else go fuel (seen.set! id true) (operands (nodes.getD id default) ++ stack)

/-- **The Cantor basis's `β_1`** (`transcript::cantor_beta1`): `g^((2^64 − 1)/3)` (`g = x`), or it plus one, whichever
has its low bit clear. -/
def cantorBeta1 : E :=
  let g : E := ⟨K.ofBits 2, 0, 0⟩
  let x := g ^ ((2 ^ 64 - 1) / 3)
  if x.c0.lane &&& 1 = 0 then x else x + 1

end Spec.Pi2.Compile

end
