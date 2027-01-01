-- Transcribed from `crates/leanvm/rec_1/src/layout.rs`.
module

public import Spec.Pi1.Keccak

/-!
# π1's layout

`crates/leanvm/rec_1/src/layout.rs`, the data that the verifier reads (`Column`, `Block`, `Records`, `Layout`). A
column is `2^vars` words of `K` at an offset of one of three stacks. The stacks are the first commitment `C1`, the
second commitment `C2` and the fixed commitment `F`. A fixed-size array of the Rust is a list of the same length here.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The stack of the first commitment (`C1`). -/
def c1 : Nat := 0

/-- The stack of the second commitment (`C2`). -/
def c2 : Nat := 1

/-- The stack of the fixed commitment (`F`). -/
def f : Nat := 2

/-- The slot variables of the columns of `B` and the raw lanes in the first commitment (`SLOT_VARS`). -/
def slotVars : Nat := 3

/-- The ports of a call, its 25 input lanes and then its 25 output lanes (`PORTS`). -/
def ports : Nat := 2 * 25

/-- The public values before the bytecode's point, the four words of the public input (`INPUT_PORTS`). -/
def inputPorts : Nat := 4

/-- A column of `2^vars` words of `K` at `offset` of stack `stack` (`Column`). Columns are in the order of
`(stack, offset, vars)`. -/
structure Column where
  stack : Nat
  offset : Nat
  vars : Nat
  deriving DecidableEq, Ord, Repr, Inhabited

/-- A column of `E` as its three limb columns, `c0` first (`Limbs`). -/
abbrev Limbs := List Column

/-- A copy block (`Block`). It has the positions `offset … offset + 2^vars`, the value polynomial
`Σ_j y^j value[j]`, the tags of `σ` in `F`, and `b`, `q` in `C2`. -/
structure Block where
  offset : Nat
  vars : Nat
  value : List Column
  sigma : Column
  b : Limbs
  q : Limbs

/-- The record table of `2^(vars+1)` rows (`Records`). It has the shuffle numbers in `F`, the two fields in `C1`, the
ordinals of the second half in `C1`, the tags of the shuffle at `offset … offset + 2^vars`, and the `b` and `q` of the
shuffle in `C2`. -/
structure Records where
  vars : Nat
  lev : Column
  fields : List Limbs
  ord : Column
  offset : Nat
  b : Limbs
  q : Limbs

/-- What the verifier knows of a setup (`Layout`). -/
structure Layout where
  packs : Keccak.Packs
  gateVars : Nat
  /-- The operands `a, b, c, d` of the gate table, in `C1`. -/
  operands : List Limbs
  /-- The limbs of the pack table, in `C1`. -/
  pack : Limbs
  /-- The masks of the word operands, in `F`. -/
  masks : List Column
  /-- `Q_W`, in `C2`. -/
  quotient : Limbs
  /-- The lanes in basis `B`, in `C1`. -/
  lanes : List Column
  /-- The lanes as values, in `C1`. -/
  raw : List Column
  blocks : List Block
  records : Records
  /-- The first public port. -/
  «public» : Nat
  /-- The tag of `σ` of each port. -/
  ports : List K
  bytecode : Column
  /-- The variables of each stack. -/
  stacks : List Nat
  /-- The root of `F`, 40 bytes. -/
  fixed : Bytes

/-- The row variables of the joint sumcheck, `d` (`Layout::rows`). -/
def Layout.rows (layout : Layout) : Nat := layout.packs.rowVars

/-- The slot variables of the joint sumcheck (`Layout::slots`). These are the variables of the longest stack past `d`,
and at least the three of `B`. -/
def Layout.slots (layout : Layout) : Nat := max (layout.stacks.foldl max 0 - layout.rows) slotVars

end Spec.Pi1

end
