/-
  LeanPcs.Protocol.HashKit

  The hash kit of a compiled verifier: the width of its digests, one opening of the Merkle tree at
  that width, and how a commitment's root travels in the proof and in the sponge.
-/

module

public import Common.FieldLaws
public import Spec.Verifier.Lib
public import LeanVM.Protocol.RunWithHash

/-!
# The hash kit

The random-oracle theorem of the compiled verifier (`LeanPcs.Protocol.Compile.Rom`) is about a
verifier whose Merkle trees and seed are hashed by one hash with digests of `w` 64-bit words
(`Digest w`). The verifier's is Keccak-256 (`w = 4`, `HashKit.keccak`), leanPCS's SHAKE256-320 (`w = 5`).

* **The opening** (`Merkle.Opening`, `Merkle.openOne`): one query's opening in the tree of
  `Merkle` at any width and its check, with a hash `H : Bytes → m (Digest w)`
  called on the message: a node's is its two children's bytes, `16 w` of them, a leaf's its words'
  bytes.
* **The kit** (`HashKit w`): the suffix every such message carries in the oracle (`tag`), and a
  commitment's root in the proof and in the sponge: its bytes (`takeRoot`, `rootBytes`) and the two
  scalars it is absorbed as (`scalars`, `ofScalars`).
* **The state of a run** (`RunState w`): the sponge, the bytes not yet read and the roots.
-/

@[expose] public section

open LeanVM.Protocol.Compile

namespace LeanPcs.Protocol.Compile

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol (Digest256)

namespace Merkle

variable {w : ℕ}

/-- One query's opening as the verifier rebuilds it: the position, the leaf's words and the
siblings from the leaf up. -/
structure Opening (w : ℕ) where
  leafIndex : ℕ
  leaf : List K
  /-- The siblings from the leaf up. -/
  path : List (Digest w)

section Run

variable {m : Type → Type} [Monad m] (H : Bytes → m (Digest w))

/-- Check one opening against a root of the given shape at position `q`: its leaf's width, its
path's length, and its path's climb from its leaf's digest. -/
def openOne (root : Digest w) (height width q : ℕ) (o : Opening w) : m Bool :=
  if o.leaf.length = width ∧ o.path.length = height then do
    let leafDigest ← H (o.leaf.flatMap K.toBytes)
    let top ← climbWithHash H leafDigest q o.path
    pure (decide (top.toList = root.toList))
  else pure false

end Run

end Merkle

/-- **A hash kit** of digests of `w` words: the suffix every tree and seed message carries in the
hash oracle (`tag`), and a commitment's root in the proof and in the sponge. The proof holds a root
as the bytes `rootBytes`, read from the front (`takeRoot`); the sponge absorbs it as the two
scalars `scalars`, which determine it (`ofScalars`). A digest is no wider than the sponge's
capacity. -/
structure HashKit (w : ℕ) where
  /-- The suffix of every tree and seed message in the hash oracle. -/
  tag : Bytes
  /-- A commitment's root from the front of the proof's bytes, and the bytes left. -/
  takeRoot : Bytes → Option (Digest w × Bytes)
  /-- The bytes a root takes in the proof. -/
  rootBytes : Digest w → Bytes
  /-- The number of bytes a root takes in the proof. -/
  rootLength : ℕ
  /-- The two scalars a root is absorbed as. -/
  scalars : Digest w → E × E
  /-- The root two consecutive absorbed scalars encode. -/
  ofScalars : E × E → Digest w
  /-- The scalars of a root encode it. -/
  ofScalars_scalars : ∀ digest, ofScalars (scalars digest) = digest
  /-- A root read leaves a suffix of the bytes, `rootLength` bytes shorter. -/
  takeRoot_eq_some : ∀ {bytes rest : Bytes} {root : Digest w}, takeRoot bytes = some (root, rest) →
    ∃ pre : Bytes, pre.length = rootLength ∧ bytes = pre ++ rest
  /-- A root's bytes are read back. -/
  takeRoot_rootBytes : ∀ (root : Digest w) (rest : Bytes),
    takeRoot (rootBytes root ++ rest) = some (root, rest)
  /-- A root takes `rootLength` bytes. -/
  length_rootBytes : ∀ root, (rootBytes root).length = rootLength
  /-- A root takes at least one byte. -/
  rootLength_pos : 0 < rootLength
  /-- A digest is no wider than the sponge's capacity. -/
  width_le : w ≤ 9

/-- The state of a run at a hash kit: the sponge, the bytes not yet read, and the roots read so
far, each with its tree's height and leaf width. -/
structure RunState (w : ℕ) where
  sponge : Sponge
  /-- The bytes not yet read: absorbed items are read from the front, openings from the back. -/
  proof : Bytes
  roots : List (Digest w × ℕ × ℕ)

end LeanPcs.Protocol.Compile
end

namespace LeanVM.Protocol.Compile

@[expose] public section

open LeanPcs.Protocol.Compile
open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A stock opening as an opening of the tree at any width. -/
def Opening.wide (o : Opening) : Merkle.Opening 4 := ⟨o.leafIndex, o.leaf, o.path⟩

end
end LeanVM.Protocol.Compile

@[expose] public section
namespace LeanPcs.Protocol.Compile

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- An opening of the tree of four-word digests as a stock opening. -/
def Merkle.Opening.stock (o : Merkle.Opening 4) : LeanVM.Protocol.Compile.Opening :=
  ⟨o.leafIndex, o.leaf, o.path⟩

end LeanPcs.Protocol.Compile
end

namespace LeanVM.Protocol.Compile

@[expose] public section

open LeanPcs.Protocol.Compile
open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

@[simp] theorem Opening.stock_wide (o : Opening) : o.wide.stock = o := rfl

end
end LeanVM.Protocol.Compile

@[expose] public section
namespace LeanPcs.Protocol.Compile

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

@[simp] theorem Merkle.Opening.wide_stock (o : Merkle.Opening 4) : o.stock.wide = o := rfl

end LeanPcs.Protocol.Compile

end
