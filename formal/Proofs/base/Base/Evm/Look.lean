module

public import Spec.Evm.Run

/-!
# Replaying a recorder against a recorded graph

The Rust recorders (`crates/membership/evm/src/record.rs`, `crates/leanvm/statement/src/evm/record.rs`) build a
contract's graph by running the verifier on a symbol: each operation becomes a node, shared when it already exists,
after the symbol's folds (two constants fold, `0` and `1` drop, `x + x = 0`, operands ordered). Replayed here against
a given graph, an operation **looks its node up** (`look`) instead of creating it: a replay that finds every node it
asks for computes, node for node, what the graph computes (`Base.Evm.Ops`), whatever order the graph holds them in.

A replay is a program `Option α` over node indices; `none` is a node the graph lacks. The kernel evaluates replays,
so a graph's nodes `L` are searched through two binary search trees built from them (`Index.of`): by a hash of the
node, and by a hash of the index. A tree only ever answers with an entry of `L` it was built from, whose node or
index is compared with the one asked for (`Index.Sound`): the hashes need no property.
-/

@[expose] public section

namespace Base.Evm

open Spec.Evm Spec.Field

/-! ## Search trees of nodes -/

/-- A binary search tree of a graph's entries `(index, node)` by a key. -/
inductive NodeTree where
  | leaf
  | node (l : NodeTree) (key idx : Nat) (n : Node) (r : NodeTree)
  deriving Inhabited

/-- Insert an entry, equal keys to the right. -/
def NodeTree.insert (key idx : Nat) (n : Node) : NodeTree → NodeTree
  | .leaf => .node .leaf key idx n .leaf
  | .node l k i m r => if key < k then .node (l.insert key idx n) k i m r else .node l k i m (r.insert key idx n)

/-- The first entry under `key` that `ok` accepts. -/
def NodeTree.find (key : Nat) (ok : Nat → Node → Bool) : NodeTree → Option (Nat × Node)
  | .leaf => none
  | .node l k i m r =>
    if key < k then l.find key ok
    else if key = k ∧ ok i m = true then some (i, m)
    else r.find key ok

/-- The tree's entries. -/
def NodeTree.entries : NodeTree → List (Nat × Node)
  | .leaf => []
  | .node l _ i m r => (i, m) :: (l.entries ++ r.entries)

/-- A 61-bit mix of numbers (a polynomial hash modulo `2^61 − 1`). -/
def mix (xs : List Nat) : Nat :=
  xs.foldl (fun h x ↦ (h * 0x9E3779B97F4A7C15 + x + 1) % 0x1FFFFFFFFFFFFFFF) 0x2545F4914F6CDD1D

/-- A hash of a node's constructor and fields. -/
def nodeKey0 : Node → Nat
  | .const x => mix [0, x.c0.lane.toNat, x.c1.lane.toNat, x.c2.lane.toNat]
  | .calldata o len => mix [1, o, len]
  | .add a b => mix [2, a, b]
  | .mul a b => mix [3, a, b]
  | .frob a => mix [4, a]
  | .seed => mix [5]
  | .shakeSeed => mix [13]
  | .shakeAbsorb s xs => mix (14 :: s :: xs)
  | .hash s f t => mix [6, s, f, t]
  | .absorb s xs => mix (7 :: s :: xs)
  | .low h => mix [8, h]
  | .wide h k => mix [10, h, k]
  | .bits v s w => mix [11, v, s, w]
  | .ringWeight k n => mix [12, k, n]

/-- A node's key (mixed once more). -/
def nodeKey (n : Node) : Nat := mix [nodeKey0 n, 0]

/-- An index's key. -/
def idxKey (i : Nat) : Nat := mix [i, 0]

/-- **The search trees of a graph's nodes**: by node, by index. -/
structure Index where
  byNode : NodeTree
  byIdx : NodeTree
  deriving Inhabited

/-- The trees of the nodes `L`. -/
def Index.of (L : List Node) : Index :=
  L.zipIdx.foldl (fun ix (n, i) ↦ ⟨ix.byNode.insert (nodeKey n) i n, ix.byIdx.insert (idxKey i) i n⟩) ⟨.leaf, .leaf⟩

/-- **An index of the nodes `L`**: every entry of its trees is a node of `L` at its index. -/
def Index.Sound (ix : Index) (L : List Node) : Prop :=
  ∀ i n, (i, n) ∈ ix.byNode.entries ∨ (i, n) ∈ ix.byIdx.entries → L[i]? = some n

/-! ## The replay's operations -/

variable (ix : Index)

/-- **The index of a node** in the graph. -/
def look (n : Node) : Option Nat := (ix.byNode.find (nodeKey n) fun _ m ↦ m == n).map (·.1)

/-- The node at an index. -/
def nodeAt (i : Nat) : Option Node := (ix.byIdx.find (idxKey i) fun j _ ↦ j == i).map (·.2)

/-- The constant at an index, if that node is one. -/
def constAt (i : Nat) : Option E :=
  match nodeAt ix i with
  | some (.const c) => some c
  | _ => none

/-- `S::constant`. -/
def cnst (c : E) : Option Nat := look ix (.const c)

/-- `Sym + Sym`: zero is dropped, `x + x` is zero, two constants fold (the zero and the equality tested first, which
gives the same node: a graph's nodes are distinct). -/
def add (a b : Nat) : Option Nat :=
  if constAt ix a = some 0 then some b
  else if constAt ix b = some 0 then some a
  else if a = b then cnst ix 0
  else match constAt ix a, constAt ix b with
    | some x, some y => cnst ix (x + y)
    | _, _ => look ix (.add (min a b) (max a b))

/-- `Sym * Sym`: zero absorbs, one is dropped, two constants fold (zero and one tested first, which gives the same
node, and keeps the kernel from multiplying by one). -/
def mul (a b : Nat) : Option Nat :=
  if constAt ix a = some 0 ∨ constAt ix b = some 0 then cnst ix 0
  else if constAt ix a = some 1 then some b
  else if constAt ix b = some 1 then some a
  else match constAt ix a, constAt ix b with
    | some x, some y => cnst ix (x * y)
    | _, _ => look ix (.mul (min a b) (max a b))

/-- `(v >> shift) mod 2^width` of a word (`Sym::bits`, `Node::Bits`). -/
def bits (a shift width : Nat) : Option Nat := look ix (.bits a shift width)

/-- `x^(2^n)`, by `n` squarings. -/
def squareN (x : Nat) : Nat → Option Nat
  | 0 => some x
  | n + 1 => do
    let y ← squareN x n
    mul ix y y

/-- One round of the inversion's addition chain: `ones = norm^(2^k - 1)` becomes `norm^(2^(2k+1) - 1)`
(`scalar::inverse`'s loop, every bit of 63 set). -/
def invRound (norm : Nat) (p : Nat × Nat) : Option (Nat × Nat) := do
  let shifted ← squareN ix p.1 p.2
  let ones ← mul ix shifted p.1
  let sq ← mul ix ones ones
  let ones' ← mul ix sq norm
  pure (ones', 2 * p.2 + 1)

/-- Rounds of the inversion's chain. -/
def invRounds (norm : Nat) : Nat → Nat × Nat → Option (Nat × Nat)
  | 0, p => some p
  | n + 1, p => do
    let q ← invRound ix norm p
    invRounds norm n q

/-- **The inversion by the norm**, given the Frobenius `frob`: `x^-1 = m · N^(2^64 - 2)` with `m = σ(x) σ²(x)` and
`N = x m` in `K` (`scalar::inverse`). -/
def inverseWith (frob : Nat → Option Nat) (x : Nat) : Option Nat := do
  let f1 ← frob x
  let f2 ← frob f1
  let m ← mul ix f1 f2
  let norm ← mul ix x m
  let p ← invRounds ix norm 5 (norm, 1)
  let sq ← mul ix p.1 p.1
  mul ix m sq

end Base.Evm

end
