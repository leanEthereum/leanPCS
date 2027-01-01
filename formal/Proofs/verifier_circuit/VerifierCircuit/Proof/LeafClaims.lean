module

public import VerifierCircuit.Proof.ComposeSerializePool
public import VerifierCircuit.Proof.PoolKept

/-!
# The claims of one opening of the hash pool

One opening of the pool (`Universal.Merkle.opening`) gives a leaf claim for each entry and takes the claim of the root
of its tree. An entry that repeats the index of the entry before it gives its claim at the level word zero, and so does
each entry of a tree that the class does not have. This module states what one opening adds to the value model of the
pool (`HashPool`) at an assignment.

`recordOf` is the record of a claim of the value model in the shuffle of the pool. `EntryValue` holds the values of
one entry, and `EntryReads` the facts that the circuit of an opening states about its entries. `Adds` says that a pool
of the value model with no unit holds the claims that an opening adds, and `Opens` gives the tree of an active opening
(`openingTree` of the serializer), the facts of `TreeReads` that the opening owns and the values that it returns.
`Appended` holds the records and the cells that an opening appends to the pool.
-/

@[expose] public section

namespace VerifierCircuit.Proof.LeafClaims

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit HashPool
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- The record of a claim in the shuffle of the pool. Its first operand holds the first three words of the digest, and
its second operand the last word, the index word and the level word. -/
def recordOf (c : Claim K K) : E × E :=
  (E.ofLimbs (K.ofLane c.digest[0]) (K.ofLane c.digest[1]) (K.ofLane c.digest[2]),
    E.ofLimbs (K.ofLane c.digest[3]) c.index c.level)

/-- A record of the pool read through `recordOf` and decoded as `Hint.of` decodes it is the claim again. -/
theorem hintClaim_recordOf (c : Claim K K) : hintClaim (hintOf (recordOf c)) = c := by
  obtain ⟨l, i, d⟩ := c
  simp only [hintClaim, hintOf, recordOf]
  congr 1
  ext j hj
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- The values of one entry of an opening. These are its index, the words of its leaf, and whether it repeats the index
of the entry before it. -/
structure EntryValue where
  index : ℕ
  leaf : List K
  «repeat» : Bool

/-- The values that the cells of an entry (its index word, its leaf words and its repeat bit) hold under `w`. The entry
repeats where its bit does not read zero. -/
def EntryValue.ofCells (w : Word → UInt64) (c : Word × List Word × Val) : EntryValue :=
  ⟨(w c.1).toNat, c.2.1.map (K.ofLane ∘ w), decide (eval w c.2.2 ≠ 0)⟩

/-- The claim that an entry gives at the leaf level word `level`. An entry that repeats gives its claim at the level
word zero. -/
def EntryValue.claim (row : ℕ) (level : K) (x : EntryValue) : Claim K K :=
  ⟨if x.repeat then 0 else level, K.ofBits x.index, keccak256 ((x.leaf.take row).flatMap K.toBytes)⟩

/-- The index of each entry with the value that it carries. This value is the fold of its leaf, or the value of the
entry before it where it repeats. `before` is the value before the first entry. -/
def carried (fold : List K → E) : E → List EntryValue → List (ℕ × E)
  | _, [] => []
  | before, x :: xs =>
    let value := if x.repeat then before else fold x.leaf
    (x.index, value) :: carried fold value xs

/-- What the circuit of one opening of `tree` states at the assignment `w`, entry by entry, where the activity bit of
`tree` reads `active`, its height `height` and its row `row` words. `xs` are the values of the cells of the entries that
the opening pushes, in their order. The first entry does not repeat, and an entry that repeats has the index of the
entry before it. The opening appends the claim of each entry at the leaf level word to the given claims of the pool,
and the claim of the root to the taken claims, both at the level word zero where the opening is not active. Each leaf
has `rowWords.high` raw words and authenticates the first `row`. The indices with the carried values are the values of the query
slots with the values that the opening returns, up to the order of the slots. The tree number and the height are
inside the bounds of the level words. -/
structure EntryReads (w : Word → UInt64) (before after : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree)
    (rowWords : OneHot) (active : Bool) (height row leafWords : ℕ) (fold : List K → E) (queries values : List Val)
    (xs : List EntryValue) : Prop where
  cells : ∃ cells, after.openings = before.openings.push ⟨tree, rowWords, queries, cells⟩ ∧
    cells.map (EntryValue.ofCells w) = xs
  first : ∀ x ∈ xs.head?, x.repeat = false
  repeats : xs.IsChain fun x y => y.repeat = true → y.index = x.index
  gives : after.gives.toList.map (valPair w) = before.gives.toList.map (valPair w) ++
    xs.map fun x => recordOf (x.claim row (if active then Encoding.field.level tree.number height else 0))
  takes : after.takes.toList.map (valPair w) = before.takes.toList.map (valPair w) ++
    [recordOf ⟨if active then Encoding.field.level tree.number 0 else 0, 0, tree.root.map w⟩]
  lower : rowWords.low ≤ row
  fits : row ≤ rowWords.high ∧ rowWords.high ≤ leafWords
  shape : ∀ x ∈ xs, x.leaf.length = rowWords.high
  slots : ((carried fold 0 xs).map fun p => (eOfNat p.1, p.2)).Perm ((queries.map (eval w)).zip (values.map (eval w)))
  length : values.length = queries.length ∧ xs.length = queries.length
  number : tree.number < 2 ^ 31
  deep : height < 64

/-- The pool `part` of the value model holds what one opening adds to the pool at `w`. It has no unit, its given claims
are the records that the opening appends to the given claims of `before`, and its taken claims are the record that the
opening appends to the taken claims. -/
structure Adds (w : Word → UInt64) (before after : Universal.Merkle.Pool) (part : HashPool.Pool K K) : Prop where
  nodes : part.nodes = []
  gives : (after.gives.toList.map (valPair w)).Perm
    (before.gives.toList.map (valPair w) ++ (part.gives Encoding.field).map recordOf)
  takes : (after.takes.toList.map (valPair w)).Perm
    (before.takes.toList.map (valPair w) ++ (part.takes Encoding.field).map recordOf)

/-- What one opening adds to the pool at `w`, where the activity bit of its tree reads `active`, its height `height` and
its row `row` words. `o` holds the cells of the opening, and a pool `part` of the value model holds its claims. Where
the opening is active, `part` has its tree `openingTree w o height`, and the opening gives the fields of `TreeReads`
that it owns. These are the readings of the one-hots, the bounds of the tree number and the height, an entry that does
not repeat at each position, and the raw width of each leaf. The reading of the activity bit is the
caller's. The query values are the positions, and the opening returns the fold of the leaf at each
position once no free claim of `part` sits at the place of an opened leaf. Where the opening is not active, `part`
has no tree. -/
def Opens (w : Word → UInt64) (before after : Universal.Merkle.Pool) (values : List Val) (active : Bool)
    (height row leafWords : ℕ) (fold : List K → E) : Prop :=
  ∃ o ∈ after.openings.back?, ∃ part : HashPool.Pool K K, Adds w before after part ∧
    (active = false → part.trees = []) ∧
    (active = true → part.trees = [openingTree w o height] ∧
      oneHotAt w o.tree.height = some height ∧ oneHotAt w o.rowWords = some row ∧
      o.tree.number < 2 ^ 31 ∧ height ≤ 64 ∧
      o.queries.map (eval w) = (positionsAt w o).map eOfNat ∧
      (∀ q ∈ positionsAt w o, ∃ x ∈ o.entries, (w x.1).toNat = q ∧ eval w x.2.2 = 0) ∧
      (row ≤ o.rowWords.high ∧ o.rowWords.high ≤ leafWords) ∧
      (∀ q ∈ positionsAt w o, (firstLeaf w o q).length = o.rowWords.high) ∧
      ((∀ c ∈ part.frees, ∀ q ∈ positionsAt w o,
          (c.level, c.index) ≠ (Encoding.field.level o.tree.number height, K.ofBits q)) →
        values.map (eval w) = (positionsAt w o).map fun q => fold (firstLeaf w o q)))

/-- A value of `K`. Where it has cells, its two high cells are the word zero, and its constant is in `K`. A record of
the pool reads the index and the level of a claim as limb 0 of such a value. -/
def InK (v : Val) : Prop := (∀ x, v.cells = some x → x[1] = 0 ∧ x[2] = 0) ∧ v.offset.c1 = 0 ∧ v.offset.c2 = 0

/-- The records and the cells that one opening of `tree` with `n` entries appends to the pool, bounded by `b`. These
are a given record for each entry, the taken record of the root, and the index word, the leaf words and the repeat bit
of each entry. -/
structure Appended (before after : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree) (rowWords : OneHot)
    (queries : List Val) (n : ℕ) (b : Builder) : Prop where
  gives : ∃ gives : List (Val × Val), after.gives = before.gives ++ gives.toArray ∧ gives.length = n ∧
    ∀ g ∈ gives, PackedBound g b
  takes : ∃ take : Val × Val, after.takes = before.takes.push take ∧ PackedBound take b
  nodes : after.nodes = before.nodes
  units : after.units = before.units
  openings : ∃ cells : List (Word × List Word × Val),
    after.openings = before.openings.push ⟨tree, rowWords, queries, cells⟩ ∧ cells.length = n ∧
    ∀ c ∈ cells, c.1 < b.values.size ∧ (∀ i ∈ c.2.1, i < b.values.size) ∧ ValBound c.2.2 b

end VerifierCircuit.Proof.LeafClaims
