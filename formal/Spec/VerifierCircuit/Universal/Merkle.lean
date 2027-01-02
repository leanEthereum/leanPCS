module

public import Spec.VerifierCircuit.Universal.Whir
public import Std.Data.TreeMap

/-! # The Merkle openings as one pool of hash units

A unit takes the claims of two children and gives the claim of their parent, a leaf entry gives a claim, and a root
takes one. One shuffle states that the given claims are the taken claims. The place of a node is an index word and a
level word of `K`. A claim at the level word zero is dead, because no node of a tree has it.

`Pool.read` and `plan` are the native hints of the witness. `Pool` also keeps the cells of each unit and of each
opening, which the serializer reads. `Tree` and `Sizes` are in `Universal.Whir`, which takes the openings on this
pool as `openings`.
-/

@[expose] public section

namespace Spec.VerifierCircuit.Universal.Merkle

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Merkle (hash)

/-- The level word of depth `depth` of tree `tree`, the root at depth 0. The roots of two trees are `2^32` levels
apart, and the bounds keep each exponent below the order of `g`. -/
def level (tree depth : Nat) : Option K := do
  guard (tree < 2 ^ 31 ∧ depth < 64)
  return g ^ (2 ^ 32 * tree + depth)

/-- The claim that the node at the place `(index, level)` has the digest `digest`. `index` and `level` are in `K`. -/
structure Claim where
  digest : Digest
  index : Val
  level : Val

/-- The record of a claim in the shuffle, `(d0, d1, d2)` and `(d3, index, level)`. -/
def Claim.record (c : Claim) : Build (Val × Val) := do
  let word := fun (value : Val) => do
    let limbs ← value.limbs
    let pad ← Word.constant 0
    guard (limbs[1] = pad ∧ limbs[2] = pad)
    return limbs[0]
  return (.fromLimbs #v[c.digest[0], c.digest[1], c.digest[2]],
    .fromLimbs #v[c.digest[3], ← word c.index, ← word c.level])

/-- The value of a claim. -/
structure Hint where
  digest : Digest256 := default
  index : UInt64 := 0
  level : UInt64 := 0
  deriving Inhabited, DecidableEq

/-- The order of the words of the digest, then of the index and the level. -/
instance : Ord Hint where
  compare a b := compare (a.digest.toList ++ [a.index, a.level]) (b.digest.toList ++ [b.index, b.level])

def Hint.of (record : Val × Val) : Build Hint := do
  let low ← record.1.value
  let high ← record.2.value
  return ⟨#v[low.c0.lane, low.c1.lane, low.c2.lane, high.c0.lane], high.c1.lane, high.c2.lane⟩

/-- The values of one hash unit, which are the digests of its two children and the place of its node. -/
structure Node where
  children : Vector Digest256 2 := default
  index : UInt64 := 0
  level : UInt64 := 0
  deriving Inhabited, DecidableEq

/-- The value of the claim that the unit gives, then of the two claims that it takes. -/
def Node.claims (n : Node) : Hint × Hint × Hint :=
  let x := fun (word : UInt64) => (K.ofLane word * g).lane
  let below := x n.level
  (⟨keccak256 (digestBytes n.children[0] ++ digestBytes n.children[1]), n.index, n.level⟩,
    ⟨n.children[0], x n.index, below⟩, ⟨n.children[1], x n.index ^^^ 1, below⟩)

/-- The cells of one unit, which are the digests of its two children and the words of its place. -/
structure UnitCells where
  children : Vector Digest 2
  index : Word
  level : Word

/-- The cells of one opening, which are its tree, the one-hot of its row length, its query slots, and the index, the
leaf words and the selector `repeat` of each entry. -/
structure OpeningCells where
  tree : Tree
  rowWords : OneHot
  queries : List Val
  entries : List (Word × List Word × Val)

/-- The claims of the openings, and the units of their paths that the reader gives. `Pool.close` fills the pool to
its sizes and states the shuffle. -/
structure Pool where
  gives : Array (Val × Val) := #[]
  takes : Array (Val × Val) := #[]
  nodes : Array Node := #[]
  units : Array UnitCells := #[]
  openings : Array OpeningCells := #[]

def Pool.give (p : Pool) (claim : Claim) : Build Pool := do
  return { p with gives := p.gives.push (← claim.record) }

def Pool.take (p : Pool) (claim : Claim) : Build Pool := do
  return { p with takes := p.takes.push (← claim.record) }

/-- One hash unit. It takes the claims of the children `x index` and `x index + 1` one level below and gives the claim
of their parent. -/
def Pool.unit (p : Pool) (node : Node) : Build Pool := do
  let children ← node.children.mapM (·.mapM Word.free)
  let index ← Word.free node.index
  let level ← Word.free node.level
  let x := Val.constant gen
  let child ← (Val.ofWord index).mul x
  let below ← (Val.ofWord level).mul x
  let p ← p.give ⟨← hash (children[0].toList ++ children[1].toList), .ofWord index, .ofWord level⟩
  let p ← p.take ⟨children[0], child, below⟩
  let p ← p.take ⟨children[1], ← child.add (.constant 1), below⟩
  return { p with units := p.units.push ⟨children, index, level⟩ }

/-- A claim that the prover chooses. A sibling that no unit and no leaf gives enters here. -/
def Pool.free (p : Pool) (hint : Hint) : Build Pool := do
  let digest ← hint.digest.mapM Word.free
  let index ← Word.free hint.index
  let level ← Word.free hint.level
  p.give ⟨digest, .ofWord index, .ofWord level⟩

/-- Takes a claim of the level word zero, which no node of a tree has. -/
def Pool.sink (p : Pool) (hint : Hint) : Build Pool := do
  let digest ← hint.digest.mapM Word.free
  let index ← Word.free hint.index
  p.take ⟨digest, .ofWord index, .constant 0⟩

/-- The units of the paths of tree `tree`, each node with its two children, from the leaves up. A place that a path
before gives is not added again. -/
def Pool.read (p : Pool) (tree : Nat) (paths : List LeanVM.Protocol.Compile.Opening) : Option Pool := do
  let (nodes, _) ← paths.foldlM (init := (p.nodes, ([] : List (UInt64 × UInt64)))) fun (nodes, places) path => do
    let height := path.path.length
    let leaf := keccak256 (path.leaf.flatMap K.toBytes)
    let (nodes, places, _) ← path.path.zipIdx.foldlM (init := (nodes, places, leaf))
      fun (nodes, places, node) (sibling, j) => do
        let unit : Node := {
          children := if path.leafIndex.testBit j then #v[sibling, node] else #v[node, sibling]
          index := (path.leafIndex / 2 ^ (j + 1)).toUInt64
          level := (← level tree (height - 1 - j)).lane }
        let place := (unit.index, unit.level)
        if places.contains place then return (nodes, places, unit.claims.1.digest)
        return (nodes.push unit, place :: places, unit.claims.1.digest)
    return (nodes, places)
  return { p with nodes }

/-- The hints that fill the pool to `sizes`. The units are `nodes`, then unused units, each of which hashes the digest
of the unused unit before it. The free claims are the taken claims that no claim gives, the sinks the given claims
that no claim takes, and zero claims fill both. -/
def plan (sizes : Sizes) (nodes : List Node) (gives takes : List Hint) :
    Option (List Node × List Hint × List Hint) := do
  guard (nodes.length ≤ sizes.units)
  let (unused, _) := (List.range (sizes.units - nodes.length)).foldl (init := (#[], (default : Digest256)))
    fun (unused, left) _ =>
      let unit : Node := { children := #v[left, default] }
      (unused.push unit, unit.claims.1.digest)
  let units := nodes ++ unused.toList
  let claims := units.map Node.claims
  let count := fun (change : Int) (balance : Std.TreeMap Hint Int) (hint : Hint) =>
    balance.alter hint fun before => some (before.getD 0 + change)
  let balance : Std.TreeMap Hint Int := (gives ++ claims.map (·.1)).foldl (count 1) ∅
  let balance : Std.TreeMap Hint Int :=
    (takes ++ claims.flatMap fun (_, left, right) => [left, right]).foldl (count (-1)) balance
  let (frees, sinks) := balance.foldl (init := (([] : List Hint), ([] : List Hint))) fun (frees, sinks) hint change =>
    if change < 0 then (frees ++ List.replicate change.natAbs hint, sinks)
    else (frees, sinks ++ List.replicate change.natAbs hint)
  guard (frees.length ≤ sizes.frees ∧ sinks.length ≤ sizes.sinks ∧
    sizes.frees - frees.length = sizes.sinks - sinks.length)
  return (units, frees ++ List.replicate (sizes.frees - frees.length) default,
    sinks ++ List.replicate (sizes.sinks - sinks.length) default)

/-- The take of each give is the first take of the same value that no give before matches. A give that no take
matches gets a take that is left, and the witness fails. -/
def matching (gives takes : List Hint) : Option (List Nat) := do
  let places := takes.zipIdx.foldr (init := (∅ : Std.TreeMap Hint (List Nat))) fun (take, slot) places =>
    places.alter take fun slots => some (slot :: slots.getD [])
  let (places, matched) := gives.foldl (init := (places, #[])) fun (places, matched) give =>
    match places[give]? with
    | some (slot :: rest) => (places.insert give rest, matched.push (some slot))
    | _ => (places, matched.push none)
  let (dest, _) ← matched.toList.foldlM (init := (#[], places.values.flatten)) fun (dest, left) slot =>
    match slot, left with
    | some slot, _ => some (dest.push slot, left)
    | none, slot :: rest => some (dest.push slot, rest)
    | none, [] => none
  return dest.toList

/-- The given claims are the taken claims, as multisets. The units of the openings, the unused units, the free claims
and the sinks fill the pool to `sizes`. -/
def Pool.close (p : Pool) (sizes : Sizes) : Build Pool := do
  let (units, frees, sinks) ← liftM (plan sizes p.nodes.toList
    (← p.gives.toList.mapM Hint.of) (← p.takes.toList.mapM Hint.of))
  let p ← units.foldlM Pool.unit p
  let p ← frees.foldlM Pool.free p
  let p ← sinks.foldlM Pool.sink p
  let dest ← liftM (matching (← p.gives.toList.mapM Hint.of) (← p.takes.toList.mapM Hint.of))
  for (to, take) in (← shuffle p.gives.toList dest).zip p.takes.toList do
    to.1.assertEq take.1
    to.2.assertEq take.2
  return p

/-- One entry of an opening has its query slot, whether its index repeats the index of the entry before it, and its
path. -/
structure Entry where
  slot : Nat
  «repeat» : Bool
  path : LeanVM.Protocol.Compile.Opening

/-- The structural values of one block of a selected hash: whether the message ends in it, the top pad bit of its
last lane at that end, and that lane's pad when its first pad bit is in the same lane. -/
structure Block where
  stop : Val
  top : Val
  corner : Val

/-- The values that the hashes of one opening share: the one-hot of the row words, its mask and one block each. -/
structure Plan where
  o : OneHot
  keep : List Val
  blocks : List Block

/-- The entry of width `j`, zero outside the interval of the one-hot. -/
def flag (o : OneHot) (j : Nat) : Val :=
  if j < o.low then .constant 0 else o.entries.getD (j - o.low) (.constant 0)

/-- `[k ≤ n]` from the mask, one at `k = 0`. -/
def threshold (m : List Val) (k : Nat) : Val :=
  if k = 0 then .constant 1 else m.getD (k - 1) (.constant 0)

def planBlock (o : OneHot) (m : List Val) (i : Nat) : Build Block := do
  let stop ← (threshold m (17*i)).add (threshold m (17*(i+1)))
  let top ← stop.mul (.constant (ofK (K.ofBits (2^63))))
  let corner ← (flag o (17*i+16)).add top
  return ⟨stop,top,corner⟩

def buildPlan (o : OneHot) : Build Plan := do
  let m ← o.mask
  let blocks ← (List.range (o.high / 17 + 1)).mapM (planBlock o m)
  return ⟨o,m,blocks⟩

/-- Lane `j` of block `i`: a raw word below `low`, the pad past `high`, else the masked word plus its pad. -/
def inputAt (p : Plan) (row : List Word) (b : Block) (i : Nat) (j : Fin 17) : Build Word := do
  let k := 17*i + j.val
  if k < p.o.low then return row.getD k 0
  if p.o.high ≤ k then
    let q := if j.val = 16 then b.corner else flag p.o k
    return (← q.limbs)[0]
  let m := if k+1 = p.o.high then flag p.o p.o.high else p.keep.getD k (.constant 0)
  let c := if j.val = 16 ∧ k = p.o.low then b.corner else flag p.o k
  laneGate m (row.getD k 0) c

/-- Adds the top pad bit to lane 16 of a block that the interval crosses there. -/
def fixEnd (p : Plan) (b : Block) (i : Nat) (v : Vector Word 17) : Build (Vector Word 17) := do
  if p.o.low < 17*i+16 ∧ 17*i+16 < p.o.high then
    let x ← laneGate (.constant 1) v[16] b.top
    return v.set 16 x
  return v

/-- The state and the two digest sums after the blocks before. -/
abbrev Acc := Option Lanes × Val × Val

def round (p : Plan) (row : List Word) (a : Acc) (x : Block × Nat) : Build Acc := do
  let input ← (Vector.finRange 17).mapM (inputAt p row x.1 x.2)
  let v ← fixEnd p x.1 x.2 input
  let s ← Spec.VerifierCircuit.Merkle.absorbBlock a.1 v
  let lo ← a.2.1.add (← x.1.stop.mul (.fromLimbs #v[s[0],s[1],s[2]]))
  let hi ← a.2.2.add (← x.1.stop.mul (.ofWord s[3]))
  return (some s,lo,hi)

/-- Keccak-256 of the first `n` words of `row`, `n` the value of the plan's one-hot. It absorbs the blocks of the
longest message and adds the state after the last block of the class's to the digest sums. -/
def hashSelected (p : Plan) (row : List Word) : Build Digest := do
  let a ← p.blocks.zipIdx.foldlM (round p row) (none,.constant 0,.constant 0)
  Spec.VerifierCircuit.Merkle.digest a.2

/-- The plan of an opening. A one-hot of one width takes the ordinary hash and no plan. The recorded hint does not
choose the branch. -/
def prepare (o : OneHot) : Build (Option Plan) := do
  if o.low = o.high then return none
  return some (← buildPlan o)

/-- Keccak-256 of the first words of `row`, as many as the one-hot of the plan gives. -/
def hashPrefix (q : Option Plan) (row : List Word) : Build Digest :=
  match q with
  | none => hash row
  | some p => hashSelected p row

/-- The lanes of the leaf of `path`, as many as the longest row. Each is a free word, and a lane past the path is zero
in the hints. -/
def leaf (path : LeanVM.Protocol.Compile.Opening) (rowWords : OneHot) : Build (List Word) := do
  (List.range rowWords.high).mapM fun j => Word.free ((path.leaf[j]?.map (·.lane)).getD 0)

/-- Each level consumes one sibling for a parent with only one queried child. Where the transcript does not read, each
path is a zero row with no sibling and takes no byte. -/
def readPaths (sorted : List Nat) (height row : Nat) : Walk (List LeanVM.Protocol.Compile.Opening) := do
  if !(← get).reads then return sorted.map fun leafIndex => ⟨leafIndex, List.replicate row 0, []⟩
  VerifierCircuit.Merkle.readPaths sorted height row

/-- Reads the opening of `tree` at the query slots and gives the units of its paths to the pool. Returns the entries in
the order of the slots' values, so that equal indices are next to each other. -/
def entries (pool : Pool) (tree : Tree) (queries : List Val) (rowWords : Nat) : Walk (List Entry × Pool) := do
  let values ← queries.mapM fun query => do return (← query.value).c0.lane.toNat
  let order := values.zipIdx.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
  let sorted := order.map (·.1)
  let paths ← readPaths sorted tree.height.value rowWords
  let pool ← liftM (pool.read tree.number paths)
  let repeats := false :: (sorted.zip sorted.tail).map fun (before, index) => before == index
  return ((order.zip (repeats.zip paths)).map fun ((_, slot), r, path) => ⟨slot, r, path⟩, pool)

/-- Opens `tree` with its entries and returns the folded rows in slot order. The first entry of an index gives the
claim of its leaf, an entry that repeats the index before it takes that entry's value and gives a dead claim, and the
root takes its claim. A tree that the class does not have gives and takes dead claims only. -/
def opening (pool : Pool) (tree : Tree) (queries : List Val) (entries : List Entry) (rowWords : OneHot)
    (fold : List Word → Build Val) : Build (List Val × Pool) := do
  -- Entry 0 gives the live claim that ends at the root's take.
  guard (queries ≠ [] ∧ entries.length = queries.length)
  let height := tree.height
  let levels ← liftM ((List.range' height.low height.entries.length).mapM fun h => do
    return Val.constant (ofK (← level tree.number h)))
  let leafLevel ← tree.active.mul (← height.select levels)
  let repeats ← booleans ((entries.drop 1).map (·.repeat))
  let hashPlan ← prepare rowWords
  let start := (pool, (Val.constant 0, Val.constant 0), ([] : List (Val × Val)), [])
  let (pool, _, rows, cells) ← ((Val.constant 0 :: repeats).zip entries).foldlM (init := start)
    fun (pool, before, rows, cells) («repeat», entry) => do
      let index ← Word.free entry.path.leafIndex.toUInt64
      let row ← leaf entry.path rowWords
      assertEqIf «repeat» (.ofWord index) before.1
      let value ← mux «repeat» before.2 (← fold row)
      let pool ← pool.give ⟨← hashPrefix hashPlan row, .ofWord index, ← (← (Val.constant 1).add «repeat»).mul leafLevel⟩
      return (pool, (.ofWord index, value), rows ++ [(.ofWord index, value)], cells ++ [(index, row, «repeat»)])
  let top ← liftM (level tree.number 0)
  let pool ← pool.take ⟨tree.root, .constant 0, ← tree.active.mul (.constant (ofK top))⟩
  let moved ← shuffle rows (entries.map (·.slot))
  let values ← (moved.zip queries).mapM fun ((index, value), query) => do
    index.assertEq query
    return value
  return (values, { pool with openings := pool.openings.push ⟨tree, rowWords, queries, cells⟩ })

/-- Reads the opening of `tree` and returns the folded rows in slot order. `height` of the tree is the one-hot of its
height and `rowWords` that of the words of a row. -/
def «open» (pool : Pool) (tree : Tree) (queries : List Val) (rowWords : OneHot) (fold : List Word → Build Val) :
    Walk (List Val × Pool) := do
  let (entries, pool) ← entries pool tree queries rowWords.value
  opening pool tree queries entries rowWords fold

/-- The Merkle openings of WHIR on one pool, with the empty pool, `open` and `Pool.close`. -/
def openings : Whir.Openings := ⟨Pool, {}, «open», Pool.close⟩

end Spec.VerifierCircuit.Universal.Merkle
