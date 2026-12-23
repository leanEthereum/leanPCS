module

public import Spec.Frame.Frame

/-!
# Membership: the relation

`crates/membership/quotient/src/statement.rs`: a Keccak-256 Merkle tree of depth 32; the statement `(y, root)` and the
PIOP contract's key; the witness `x`, its siblings and directions.
-/

@[expose] public section

namespace Spec.Membership

open LeanVM.Parameters

/-- The tree's depth (`DEPTH`). -/
def depth : Nat := 32

/-- The pad of `y` (`Y_PAD`). -/
def yPad : UInt8 := 0x11

/-- The pad of a leaf (`LEAF_PAD`). -/
def leafPad : UInt8 := 0x22

/-- The bytes of the frame's key (`KEY_BYTES`). -/
def keyBytes : Nat := 32

/-- `H(left ‖ right)` (`statement::pair`). -/
def pair (left right : Bytes) : Bytes := keccak256 (left ++ right)

/-- **The statement**: `y`, the Merkle root, and the proof frame's key (the PIOP contract's address, then its
`piop_key`). -/
structure Statement where
  y : Bytes
  root : Bytes
  piop : Bytes
  deriving Inhabited, DecidableEq

/-- The frame's message `y ‖ root`. -/
def Statement.msg (s : Statement) : Bytes := s.y ++ s.root

/-- The frame's resolved claim `32 ‖ 64 ‖ piop ‖ y ‖ root`. -/
def Statement.resolvedClaim (s : Statement) : Frame.ResolvedClaim := ⟨s.piop, s.msg⟩

/-- `y`'s and `root`'s eight `K`-words, the circuit's pinned words (`Statement::words`). -/
def Statement.words (s : Statement) : List K := wordsOf32 s.y ++ wordsOf32 s.root

/-- **The witness** (`Secret`): `x`, the siblings, and the directions (bit `i`: the sibling is on the left at level
`i`). -/
structure Witness where
  x : Bytes
  siblings : List Bytes
  directions : Nat
  deriving Inhabited, DecidableEq

/-- The root the witness hashes to. -/
def Witness.root (w : Witness) : Bytes :=
  w.siblings.zipIdx.foldl
    (fun node (sibling, i) ↦ if w.directions.testBit i then pair sibling node else pair node sibling)
    (pair w.x (List.replicate 32 leafPad))

/-- The statement the witness proves for the key `piop` (`Secret::statement_for`). -/
def Witness.statementFor (w : Witness) (piop : Bytes) : Statement :=
  ⟨pair w.x (List.replicate 32 yPad), w.root, piop⟩

/-- **The relation**: 32-byte values, `depth` siblings, and `y`, `root` the witness's. -/
def Relation (s : Statement) (w : Witness) : Prop :=
  w.x.length = 32 ∧ w.siblings.length = depth ∧ (∀ sibling ∈ w.siblings, sibling.length = 32) ∧
    w.directions < 2 ^ depth ∧ s.y = pair w.x (List.replicate 32 yPad) ∧ s.root = w.root

end Spec.Membership

end
