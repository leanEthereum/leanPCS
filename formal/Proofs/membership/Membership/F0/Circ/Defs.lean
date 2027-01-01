-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import LeanPCS.Spec.Membership.Relation

open LeanPCS

@[expose] public section

/-!
# The statement, bit-level helpers and the wiring's join

* `join`: one step of `finish`'s wiring, a cell joining the cycle of its slot after its last cell;
* the statement the circuit computes, natively: `Secret` (`x`, the siblings, the directions), `Secret.y`,
  `Secret.root`, `Secret.msg`, by `Spec.Membership`'s `yOf`, `leafOf` (`x`'s hash `xhOf`, SHAKE256 with the tag
  `membership-x` read to 80 bytes), `pair` and `msgOf` (`h40` with the tags `membership-node`, `membership-msg`), and
  the secret of the circuit's input bits (`secretOfBits`).
-/

namespace Membership.F0.PcsCircuit

/-- The tree's depth. -/
def depth : Nat := 32

/-- The state of the wiring's construction: each slot's first and last cell so far (`NONE` as `none`), and σ. -/
structure Joins where
  first : Array (Option Nat)
  last : Array (Option Nat)
  sigma : Array Nat

/-- `finish`'s `join`: `cell` joins the cycle of slot `slotAt`, after its last cell, before its first. -/
def join (st : Joins) (slotAt cell : Nat) : Joins :=
  match st with
  | ⟨first, last, sigma⟩ =>
    match first.getD slotAt none with
    | none => ⟨first.set! slotAt (some cell), last.set! slotAt (some cell), sigma.set! cell cell⟩
    | some f =>
      let prev := (last.getD slotAt none).getD 0
      ⟨first, last.set! slotAt (some cell), (sigma.set! prev cell).set! cell f⟩

/-! ## The statement -/

/-- What the prover knows: `x`, the `32` siblings (`40` bytes each), and the directions, bit `i` saying that the
sibling is on the left at level `i`. -/
structure Secret where
  x : List UInt8
  siblings : List (List UInt8)
  directions : Nat

/-- The node above `node` at level `i`: the hash of the ordered pair (`Spec.Membership.pair`). -/
def Secret.up (s : Secret) (node : List UInt8) (i : Nat) : List UInt8 :=
  if s.directions.testBit i then Spec.Membership.pair (s.siblings.getD i []) node
  else Spec.Membership.pair node (s.siblings.getD i [])

/-- `y`, `x`'s hash's last 40 bytes. -/
def Secret.y (s : Secret) : List UInt8 := Spec.Membership.yOf s.x

/-- `root`: from the leaf, `x`'s hash's first 40 bytes, up the `32` levels. -/
def Secret.root (s : Secret) : List UInt8 :=
  (List.range depth).foldl s.up (Spec.Membership.leafOf s.x)

/-- The message `h40("membership-msg", y ‖ root)`. -/
def Secret.msg (s : Secret) : List UInt8 := Spec.Membership.msgOf s.y s.root

/-! ## The secret of the circuit's input bits -/

/-- A little-endian list of bits as a number. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- The byte whose bit `t` is `f t`. -/
def byteOfBits (f : Nat → Bool) : UInt8 := (bitsToNat ((List.range 8).map f)).toUInt8

/-- The `n` bytes whose bits are `f 0, f 1, …, f (8n − 1)`, byte order, low bit first. -/
def bytesOfBits (n : Nat) (f : Nat → Bool) : List UInt8 :=
  (List.range n).map fun p => byteOfBits fun t => f (8 * p + t)

/-- The bits a level takes: the sibling's `320`, then the direction. -/
def levelBits : Nat := 321

/-- The secret whose input bits are `bits`: `x`'s `256`, then each level's `320` sibling bits and its direction
bit. -/
def secretOfBits (bits : Nat → Bool) : Secret where
  x := bytesOfBits 32 bits
  siblings := (List.range depth).map fun i => bytesOfBits 40 fun j => bits (256 + 321 * i + j)
  directions := bitsToNat ((List.range depth).map fun i => bits (256 + 321 * i + 320))

end Membership.F0.PcsCircuit

end
