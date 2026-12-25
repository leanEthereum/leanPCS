module

public import Spec.Frame.Frame

/-!
# Membership: the relation

`crates/membership/quotient/src/statement.rs`: a Merkle tree of depth 32 of `h40` (`Spec.Frame.h40`, SHAKE256-320 of
the 32-byte tag and the data, 40 bytes), three tags keeping its uses apart: `y = h40("membership-y", x)`, a leaf
`h40("membership-leaf", x)`, a node `h40("membership-node", left ‖ right)`, and `y` the first 24 bytes of
`h40("membership-y", x)`; the statement `(y, root)` (24 and 40 bytes) and the PIOP contract's key; the witness `x` (32
bytes), its siblings (40 bytes each) and directions.
-/

@[expose] public section

namespace Spec.Membership

open Spec.Field

/-- The tree's depth (`DEPTH`). -/
def depth : Nat := 32

/-- The tag of `y` (`Y_TAG`). -/
def yTag : Bytes := ascii "membership-y"

/-- The tag of a leaf (`LEAF_TAG`). -/
def leafTag : Bytes := ascii "membership-leaf"

/-- The tag of a node (`NODE_TAG`). -/
def nodeTag : Bytes := ascii "membership-node"

/-- The bytes of the frame's key (`KEY_BYTES`). -/
def keyBytes : Nat := 32

/-- The bytes of `y` (`Y_BYTES`): `y ‖ root` is the frame's 64-byte message. -/
def yBytes : Nat := 24

/-- `y`: the first `24` bytes of `h40("membership-y", x)` (`statement::y_of`). -/
def yOf (x : Bytes) : Bytes := (Frame.h40 yTag x).take 24

/-- A leaf `h40("membership-leaf", x)` (`statement::leaf`). -/
def leafOf (x : Bytes) : Bytes := Frame.h40 leafTag x

/-- A node `h40("membership-node", left ‖ right)` (`statement::pair`). -/
def pair (left right : Bytes) : Bytes := Frame.h40 nodeTag (left ++ right)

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

/-- The message `y ‖ root` as eight `K`-words (`y`'s three, then `root`'s five), the circuit's pinned words
(`Statement::words`). -/
def Statement.words (s : Statement) : List K := wordsOf 8 s.msg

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
    (leafOf w.x)

/-- The statement the witness proves for the key `piop` (`Secret::statement_for`). -/
def Witness.statementFor (w : Witness) (piop : Bytes) : Statement :=
  ⟨yOf w.x, w.root, piop⟩

/-- **The relation**: a 32-byte `x`, `depth` siblings of 40 bytes, and `y`, `root` the witness's. -/
def Relation (s : Statement) (w : Witness) : Prop :=
  w.x.length = 32 ∧ w.siblings.length = depth ∧ (∀ sibling ∈ w.siblings, sibling.length = 40) ∧
    w.directions < 2 ^ depth ∧ s.y = yOf w.x ∧ s.root = w.root

end Spec.Membership

end
