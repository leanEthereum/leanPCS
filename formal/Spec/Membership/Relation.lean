module

public import Spec.Frame.Frame

/-!
# Membership: the relation

`crates/membership/quotient/src/statement.rs`: a Merkle tree of depth 32 of `h40` (`Spec.Frame.h40`, SHAKE256-320 of
the 32-byte tag and the data, 40 bytes), four tags keeping its uses apart: a leaf `h40("membership-leaf", x)`, a node
`h40("membership-node", left ‖ right)`, `y = h40("membership-y", x)`, and the statement's one public value, the
message `msg = h40("membership-msg", y ‖ root)`; the statement `msg` (40 bytes) and the PIOP contract's key; the
witness `x` (32 bytes), its siblings (40 bytes each) and directions.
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

/-- The tag of the message (`MSG_TAG`). -/
def msgTag : Bytes := ascii "membership-msg"

/-- The bytes of the frame's key (`KEY_BYTES`). -/
def keyBytes : Nat := 32

/-- The bytes of the frame's message `msg`, an `h40` (`MSG_BYTES`). -/
def msgBytes : Nat := 40

/-- The bytes of the frame's resolved claim `32 ‖ 40 ‖ piop ‖ msg` (`RESOLVED_CLAIM_BYTES`). -/
def claimLen : Nat := 2 + keyBytes + msgBytes

/-- `y = h40("membership-y", x)` (`Secret::y`). -/
def yOf (x : Bytes) : Bytes := Frame.h40 yTag x

/-- A leaf `h40("membership-leaf", x)` (`statement::leaf`). -/
def leafOf (x : Bytes) : Bytes := Frame.h40 leafTag x

/-- A node `h40("membership-node", left ‖ right)` (`statement::pair`). -/
def pair (left right : Bytes) : Bytes := Frame.h40 nodeTag (left ++ right)

/-- The message `h40("membership-msg", y ‖ root)` (`Statement::of`). -/
def msgOf (y root : Bytes) : Bytes := Frame.h40 msgTag (y ++ root)

/-- **The statement**: the message `msg` and the proof frame's key (the PIOP contract's address, then its
`piop_key`). -/
structure Statement where
  msg : Bytes
  piop : Bytes
  deriving Inhabited, DecidableEq

/-- The frame's resolved claim `32 ‖ 40 ‖ piop ‖ msg`. -/
def Statement.resolvedClaim (s : Statement) : Frame.ResolvedClaim := ⟨s.piop, s.msg⟩

/-- The message as five `K`-words, the circuit's pinned words (`Statement::words`). -/
def Statement.words (s : Statement) : List K := wordsOf 5 s.msg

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
  ⟨msgOf (yOf w.x) w.root, piop⟩

/-- **The relation**: a 32-byte `x`, `depth` siblings of 40 bytes, and the message the witness's. -/
def Relation (s : Statement) (w : Witness) : Prop :=
  w.x.length = 32 ∧ w.siblings.length = depth ∧ (∀ sibling ∈ w.siblings, sibling.length = 40) ∧
    w.directions < 2 ^ depth ∧ s.msg = msgOf (yOf w.x) w.root

end Spec.Membership

end
