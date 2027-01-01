module

public import LeanPcs.Protocol.OpenWithHash

/-!
# The values of the hash pool

One pool of hash units opens the Merkle trees of the stock verifier. A claim says that the node at a place of a tree
has a digest. A unit (`Node`) takes the claims of the two children of its node and gives the claim of the node. A
leaf gives the claim of its node, a root takes the claim of the top node, a free claim is any claim that the prover
gives, and a sink takes a claim at the dead level word. The pool balances when the given claims are the taken claims
with their multiplicities (`Pool.Balanced`).

The place of a node is a level word and an index word of an `Encoding`. `Encoding.Exact` holds the facts of an
encoding that a balanced pool needs to open its trees (`Pool.Balanced.opens`). `Encoding.field` is the encoding of
the circuit in `K`, and `Encoding.plain` writes a place as plain numbers. `labels` reads the nodes of a tree from the
units, as the serializer writes the stock opening.
-/

@[expose] public section

namespace VerifierCircuit.Proof.HashPool

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile (distinctPositions)

/-- The words of the place of a node. `level τ d` is the level word of depth `d` in tree `τ`, with the root at
depth 0. `below l` is the level word of the children of a node at the level word `l`. `index i` is the index word of
node `i` of a level. `child w b` is the index word of the child `b` (`false` is the left child) of the node at the
index word `w`. A sink takes its claim at the level word `dead`. -/
structure Encoding (L I : Type) where
  level : ℕ → ℕ → L
  below : L → L
  index : ℕ → I
  child : I → Bool → I
  dead : L

variable {L I : Type}

/-- The facts of an encoding that a balanced pool needs to open its trees. The children of a node are one depth
below it. The level words of `2 ^ 31` trees and `2 ^ 32` depths are distinct and differ from the dead level word. The
index words below `2 ^ 64` are distinct and double without a wrap. -/
structure Encoding.Exact (e : Encoding L I) : Prop where
  below_level (τ d : ℕ) : e.below (e.level τ d) = e.level τ (d + 1)
  below_injective : Function.Injective e.below
  below_dead : e.below e.dead = e.dead
  level_ne_dead (τ d : ℕ) : e.level τ d ≠ e.dead
  level_injective {τ σ d c : ℕ} : τ < 2 ^ 31 → σ < 2 ^ 31 → d < 2 ^ 32 → c < 2 ^ 32 →
    e.level τ d = e.level σ c → τ = σ ∧ d = c
  child_index {i : ℕ} (b : Bool) : i < 2 ^ 63 → e.child (e.index i) b = e.index (2 * i + b.toNat)
  index_injective {i j : ℕ} : i < 2 ^ 64 → j < 2 ^ 64 → e.index i = e.index j → i = j

/-- The encoding of the circuit. The level word of depth `d` in tree `τ` is `g ^ (2 ^ 32 τ + d)`, the index word of
node `i` is `K.ofBits i`, the children of the node at `(l, w)` are at `(l g, w g)` and `(l g, w g + 1)`, and a sink
takes its claim at the level word zero. -/
def Encoding.field : Encoding K K where
  level τ d := g ^ (2 ^ 32 * τ + d)
  below l := l * g
  index := K.ofBits
  child w b := w * g + if b then 1 else 0
  dead := 0

/-- The place of a node as plain numbers, the tree and the depth as the level and the index as itself. The dead
level is `none`. -/
def Encoding.plain : Encoding (Option (ℕ × ℕ)) ℕ where
  level τ d := some (τ, d)
  below := Option.map fun l ↦ (l.1, l.2 + 1)
  index i := i
  child i b := 2 * i + b.toNat
  dead := none

theorem Encoding.plain_exact : Encoding.plain.Exact where
  below_level _ _ := rfl
  below_injective := Option.map_injective fun a b h ↦ by
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    exact Prod.ext h.1 h.2
  below_dead := rfl
  level_ne_dead _ _ := Option.some_ne_none _
  level_injective _ _ _ _ h := by simpa [Encoding.plain] using h
  child_index _ _ := rfl
  index_injective _ _ h := h

/-- A claim that the node at the level word `level` and the index word `index` has the digest `digest`. -/
structure Claim (L I : Type) where
  level : L
  index : I
  digest : Digest256
  deriving DecidableEq

/-- The values of one hash unit, which are the place of its node and the digests of the two children. -/
structure Node (L I : Type) where
  level : L
  index : I
  left : Digest256
  right : Digest256

/-- The digest of the node of a unit, the hash of its children. -/
def Node.hash (n : Node L I) : Digest256 := keccak256 (digestBytes n.left ++ digestBytes n.right)

/-- The claim that a unit gives, of its node. -/
def Node.gives (n : Node L I) : Claim L I := ⟨n.level, n.index, n.hash⟩

/-- The claims that a unit takes, of the two children of its node. -/
def Node.takes (e : Encoding L I) (n : Node L I) : List (Claim L I) :=
  [⟨e.below n.level, e.child n.index false, n.left⟩, ⟨e.below n.level, e.child n.index true, n.right⟩]

/-- One opening that the pool serves, with the number of its tree, the root, the height, the positions and the
leaves. -/
structure Tree where
  number : ℕ
  root : Digest256
  height : ℕ
  positions : List ℕ
  leafAt : ℕ → List K

/-- The claims that the leaves of an opening give. The stock reader reads one leaf for each distinct position, so a
repeated position gives one claim. -/
def Tree.leaves (e : Encoding L I) (t : Tree) : List (Claim L I) :=
  (distinctPositions t.positions).map fun q ↦
    ⟨e.level t.number t.height, e.index q, keccak256 ((t.leafAt q).flatMap K.toBytes)⟩

/-- The claim that the root of an opening takes. -/
def Tree.rootClaim (e : Encoding L I) (t : Tree) : Claim L I := ⟨e.level t.number 0, e.index 0, t.root⟩

/-- A pool has units, free claims, sinks (an index word and a digest each) and the openings that it serves. -/
structure Pool (L I : Type) where
  nodes : List (Node L I)
  frees : List (Claim L I)
  sinks : List (I × Digest256)
  trees : List Tree

/-- The claims that the units, the free claims and the leaves give. -/
def Pool.gives (e : Encoding L I) (p : Pool L I) : List (Claim L I) :=
  p.nodes.map Node.gives ++ p.frees ++ p.trees.flatMap (Tree.leaves e)

/-- The claims that the units, the sinks and the roots take. -/
def Pool.takes (e : Encoding L I) (p : Pool L I) : List (Claim L I) :=
  p.nodes.flatMap (Node.takes e) ++ p.sinks.map (fun s ↦ ⟨e.dead, s.1, s.2⟩) ++ p.trees.map (Tree.rootClaim e)

/-- The pool balances when the given claims are the taken claims, with their multiplicities. -/
def Pool.Balanced (e : Encoding L I) (p : Pool L I) : Prop := (p.gives e).Perm (p.takes e)

/-- The node of an opening at `k` levels above the leaves and at index `i`, as the serializer reads it from the units.
Below the root it is the child `i mod 2` of the first unit at the depth `height - k - 1` and the index `i / 2`. -/
def labels [DecidableEq L] [DecidableEq I] (e : Encoding L I) (nodes : List (Node L I)) (t : Tree) (k i : ℕ) :
    Digest256 :=
  if k < t.height then
    match nodes.find? fun n ↦ n.level = e.level t.number (t.height - (k + 1)) ∧ n.index = e.index (i / 2) with
    | some n => if i % 2 = 0 then n.left else n.right
    | none => default
  else t.root

end VerifierCircuit.Proof.HashPool
