-- Ported from b928045d:formal/legacy/Circuit/Circuit/Defs.lean: leanVM module style, namespace `PcsCircuit` as
-- `Membership.F0.PcsCircuit`; only what the membership circuit's proofs use (ρ and π's inverse lane map, the
-- wiring's `join`, the statement over Keccak-256), declarations unchanged.
module

public import Spec.Bytes
public import Mathlib

@[expose] public section

/-!
# The statement, bit-level helpers and the wiring's join

* `Builder.piInv`, `Builder.rho`: the lane `π` sends to lane `j`, and lane `i`'s rotation (`keccakPi`, `keccakRho`
  inverted and tabulated);
* `join`: one step of `finish`'s wiring, a cell joining the cycle of its slot after its last cell;
* the statement the circuit computes, natively: `Secret` (`x`, the siblings, the directions), `H` (Keccak-256,
  Spec's `keccak256`), `Secret.y`, `Secret.root`.
-/

namespace Membership.F0.PcsCircuit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol

/-- The tree's depth. -/
def depth : Nat := 32
/-- The pad of `y`. -/
def yPad : UInt8 := 0x11
/-- The pad of a leaf. -/
def leafPad : UInt8 := 0x22

namespace Builder

/-- The lane π sends to lane `j` (`PI` inverted: `PI[piInv j] = j`). -/
def piInv : Nat → Nat
  | 0 => 0 | 1 => 6 | 2 => 12 | 3 => 18 | 4 => 24
  | 5 => 3 | 6 => 9 | 7 => 10 | 8 => 16 | 9 => 22
  | 10 => 1 | 11 => 7 | 12 => 13 | 13 => 19 | 14 => 20
  | 15 => 4 | 16 => 5 | 17 => 11 | 18 => 17 | 19 => 23
  | 20 => 2 | 21 => 8 | 22 => 14 | 23 => 15 | 24 => 21
  | _ => 0

/-- `RHO`: the left rotation of lane `i` (`keccakRho`, `rho_eq`). -/
def rho : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 62 | 3 => 28 | 4 => 27
  | 5 => 36 | 6 => 44 | 7 => 6 | 8 => 55 | 9 => 20
  | 10 => 3 | 11 => 10 | 12 => 43 | 13 => 25 | 14 => 39
  | 15 => 41 | 16 => 45 | 17 => 15 | 18 => 21 | 19 => 8
  | 20 => 18 | 21 => 2 | 22 => 61 | 23 => 56 | 24 => 14
  | _ => 0

end Builder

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

/-- `H`: Keccak-256 of a byte string, its `32` bytes. -/
def H (data : List UInt8) : List UInt8 := KeccakHash.digestBytes (KeccakHash.keccak256 data)

/-- What the prover knows: `x`, the `32` siblings (`32` bytes each), and the directions, bit `i` saying that the
sibling is on the left at level `i`. -/
structure Secret where
  x : List UInt8
  siblings : List (List UInt8)
  directions : Nat

/-- The node above `node` at level `i`: the hash of the ordered pair. -/
def Secret.up (s : Secret) (node : List UInt8) (i : Nat) : List UInt8 :=
  if s.directions.testBit i then H (s.siblings.getD i [] ++ node) else H (node ++ s.siblings.getD i [])

/-- `y = H(x ‖ 0x11^32)`. -/
def Secret.y (s : Secret) : List UInt8 := H (s.x ++ List.replicate 32 yPad)

/-- `root`: from the leaf `H(x ‖ 0x22^32)` up the `32` levels. -/
def Secret.root (s : Secret) : List UInt8 :=
  (List.range depth).foldl s.up (H (s.x ++ List.replicate 32 leafPad))

/-- The `256` bits of `32` bytes, byte order, low bit first. -/
def bytesBits (bytes : List UInt8) : List Bool :=
  (List.range 256).map fun i => (bytes.getD (i / 8) 0).toNat.testBit (i % 8)

/-- The free inputs of the circuit for a secret: `x`, then each level's sibling and direction. -/
def Secret.inputs (s : Secret) : Array Bool :=
  (bytesBits s.x ++ (List.range depth).flatMap fun i =>
    bytesBits (s.siblings.getD i []) ++ [s.directions.testBit i]).toArray

/-- `H` is Spec's `keccak256`. -/
theorem H_eq (data : List UInt8) : H data = Spec.keccak256 data := rfl

end Membership.F0.PcsCircuit

end
