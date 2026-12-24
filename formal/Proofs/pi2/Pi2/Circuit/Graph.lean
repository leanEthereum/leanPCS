module

public import Pi2.Circuit.Sponge
public import Pi2.Circuit.Pack
public import Spec.Pi2.Compile
public import Pi2.Circuit.XSem
public import Pi2.Eval.Circuit.Graph

/-!
# π2's compiled circuit: the expanded graph's nodes

`crates/leanvm/rec/src/circuit/compile.rs`'s node loop, checked against the circuit: every live node of the expanded
graph (`Spec.Pi2.Compile.expand`) has its value in the circuit, on any satisfying witness. An element node's three
limbs (the trace's `limbs`) hold its element; a seed's or a hash's digest bits (and the rate's, for a wide draw) hold
its rate's bits. The graph is read on the public input the statement port spells (`Facts.statementBytes`) and the
stream the witness's free bits and free limbs spell (`streamOf`).

`nodeCheck`, evaluable, asks of each live node what the compiler does: a constant's limbs evaluate to its words; a
statement word is its packed limb; a hashed read's limbs pack its stream bytes' bits, a read never hashed is a
24-byte scalar owning its bytes; a sum's limbs are the operands' sums (an `e-add` unit), a product's an `e-mul` unit's
of the operands' limbs; a challenge's limbs pack its digest's (or rate's) bytes; a bit field packs the field's
bits; a seed's or a hash's Keccak-256 is a checked chain of Keccak-f instances (`Sponge.chainOk`) on its message, its
digest bits the last instance's outputs. `nodes_ok` proves every live node holds its value, by induction over the
nodes.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters LeanVM.Semantics Spec.Pi1 Spec.Pi2 Spec.Pi2.Compile Lay

/-! ## Bytes of bits -/

/-- The byte of eight bits, low bit first. -/
def byteOf (f : Nat → Bool) : UInt8 :=
  UInt8.ofNat ((List.range 8).foldl (fun acc j ↦ acc + if f j then 2 ^ j else 0) 0)

/-! ## What the checks read -/

/-! ## The stream and the values -/

section Stream

variable (c : Layout.Circuit) (F : Flow) (tr : Trace) (w : Nat → K)

/-- **Byte `i` of π1's stream as the witness holds it**: a hashed byte's eight free bits; a byte a read never hashed
owns, its limb's big-endian byte; zero else. -/
def streamByte (owner : Array Nat) (i : Nat) : UInt8 :=
  if tr.hashed.getD i false then byteOf fun j ↦ toBool (F.val c w (tr.bitSelf.getD (8 * i + j) 0))
  else
    let id := owner.getD i noneV
    match tr.nodes.getD id default with
    | .input o _ =>
      let q := i - o
      ((F.val c w ((limbsOf tr id).getD (2 - q / 8) 0)).lane >>> (8 * (7 - q % 8)).toUInt64).toUInt8
    | _ => 0

/-- **π1's stream as the witness holds it.** -/
def streamOf : Spec.Bytes := (List.range tr.hashed.size).map (streamByte c F tr w (freeOwner tr))

end Stream

/-! ## The checks -/

end Pi2.Circuit

end
