module

public import Spec.Frame.Frame
public import Spec.Chain

/-!
# Membership: the relation

`crates/membership/quotient/src/statement.rs`: `x`'s hash `xh = SHAKE256(tag32("membership-x") ‖ x)`, its first 80
bytes (`xhOf`, one Keccak-f[1600]): the leaf its first 40 bytes, which are `h40("membership-x", x)` (`leafOf_eq`), and
the tag `y` its last 40; a Merkle tree of depth 32 of `h40` (`Spec.Frame.h40`, SHAKE256-320 of the 32-byte tag and the
data, 40 bytes), each node `h40("membership-node", left ‖ right)`; the statement's one public value, the message
`msg = h40("membership-msg", y ‖ root)`. Three tags keep the hashes apart. The statement is `msg` (40 bytes) and the
PIOP contract's key; the witness `x` (32 bytes), its siblings (40 bytes each) and directions.
-/

@[expose] public section

namespace Spec.Membership

open LeanVM.Parameters

/-- The tree's depth (`DEPTH`). -/
def depth : Nat := 32

/-- The tag of `x`'s hash (`X_TAG`). -/
def xTag : Bytes := ascii "membership-x"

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

/-- The bytes of `x`'s hash, the leaf then `y` (`XH_BYTES`). -/
def xhBytes : Nat := 80

section With

variable {m : Type → Type} [Monad m] (π : LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState)

/-- **`x`'s hash** over `π` (`statement::xh`): SHAKE256 (the sponge with SHAKE256's domain byte `0x1F`,
`Spec.Chain.spongeStateWith`) of `tag32("membership-x") ‖ x`, read to `xhBytes` bytes: the rate's first 80 bytes after
the permutation of its one block. -/
def xhWith (x : Bytes) : m Bytes :=
  (fun s ↦ (rateBytes s).take xhBytes) <$> Chain.spongeStateWith π 0x1F (Frame.tag32 xTag ++ x)

end With

/-- `x`'s hash at Keccak-f[1600]. -/
def xhOf (x : Bytes) : Bytes := Id.run (xhWith keccakPerm x)

/-- A leaf, `x`'s hash's first 40 bytes (`statement::leaf`). -/
def leafOf (x : Bytes) : Bytes := (xhOf x).take 40

/-- The tag `y`, `x`'s hash's last 40 bytes (`statement::tag_of`, `Secret::y`). -/
def yOf (x : Bytes) : Bytes := (xhOf x).drop 40

/-- The sponge with SHAKE256's domain byte `0x1F` is SHAKE256's (`Spec.LeanPcs.shakeAbsorbWith`). -/
theorem spongeAbsorbWith_shake {m : Type → Type} [Monad m]
    (π : LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) :
    ∀ (n : Nat) (s : LeanVM.Semantics.KeccakState) (d : Bytes),
      Chain.spongeAbsorbWith π 0x1F n s d = Spec.LeanPcs.shakeAbsorbWith π n s d
  | 0, _, _ => rfl
  | n + 1, s, d => by
    rw [Chain.spongeAbsorbWith, Spec.LeanPcs.shakeAbsorbWith]
    congr 1
    funext st
    exact spongeAbsorbWith_shake π n st _

/-- **The leaf is `h40("membership-x", x)`**: the first 40 bytes of SHAKE256 of the same input. -/
theorem leafOf_eq (x : Bytes) : leafOf x = Frame.h40 xTag x := by
  have h : ∀ S : LeanVM.Semantics.KeccakState, ((rateBytes S).take xhBytes).take 40 =
      Spec.LeanPcs.digestBytes (Spec.LeanPcs.digest320Of S) := by
    intro S
    simp [rateBytes, xhBytes, Spec.LeanPcs.digestBytes, List.range_succ, LeanVM.Protocol.KeccakHash.wordBytes]
  show ((rateBytes (Id.run (Chain.spongeStateWith keccakPerm 0x1F (Frame.tag32 xTag ++ x)))).take xhBytes).take 40 =
    Spec.LeanPcs.digestBytes (Spec.LeanPcs.digest320Of
      (Id.run (Spec.LeanPcs.shakeStateWith keccakPerm (Frame.tag32 xTag ++ x))))
  rw [h, Chain.spongeStateWith, Spec.LeanPcs.shakeStateWith, spongeAbsorbWith_shake]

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
