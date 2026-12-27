-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Circ.Bytes

@[expose] public section

/-!
# The membershipT circuit's builder, in the form the proofs read

A second transcription of `quotient::circuit::Builder` (`crates/membership/quotient/src/circuit.rs`), next to the
Statement's (`formal/Spec/Membership/Circuit.lean`): the same rows in the same order, its loops written as
`mapM` over `List.range` (the Statement's as `for` loops filling arrays). `BridgeSim.lean`, `BridgeLoops.lean`,
`BridgeKeccak.lean`, `BridgeBuild.lean` prove the two make the same rows; `Semantics.lean`, `KeccakGadget.lean`,
`Membership.lean` prove what these rows compute.

The sources are the Statement's five (`zero`, `one`, `three`, `row r`, `free`); the builder before `finishT` reads
only `zero`, `one` and rows. A row `(X, Y, C)` computes `Y ⊕ (C ∧ ¬X)` on bits: a NOT is `(0, 1, a)`, an XOR
`(0, a, b)`, a χ `a ⊕ (¬b ∧ c)` the row `(b, a, c)`. The builder starts with the `8` anchor rows, idle until
`finishT`.
-/

namespace Membership.F0.ChiCircuit

open _root_.Spec.Field Spec.Keccak Spec.LeanIsa

/-! ## Rows -/

/-- What a cell reads (`circuit::Src`): a constant, row `r`'s `V` cell, or nothing (a free cell). -/
inductive Src where
  | zero
  | one
  | three
  | row (r : Nat)
  | free
  deriving DecidableEq, Repr, Inhabited

/-- One gate, `V = Y + C + X·C`, by what its three input cells read (`circuit::Row`). -/
structure Row where
  x : Src
  y : Src
  c : Src
  deriving DecidableEq, Repr, Inhabited

/-- A row reading zeros (`IDLE`). -/
def Row.idle : Row := ⟨.zero, .zero, .zero⟩

/-- The anchor rows (`PUBLIC_ROWS`): the builder's first rows, idle until `finishT`. -/
def publicRows : Nat := 8

/-- The gate on bits: `y ⊕ (c ∧ ¬x)` (`gate_bits`). -/
def gateBits (x y c : Bool) : Bool := y ^^ (c && !x)

/-! ## The builder -/

/-- The rows made so far, the `8` anchor rows first (idle until `finishT`), and the rows that are free input
bits, in the order they were made (`circuit::Builder`). -/
structure Builder where
  rows : Array Row
  inputs : Array Nat

/-- `Builder::new`: the anchor rows, idle. -/
def Builder.new : Builder := { rows := Array.replicate publicRows Row.idle, inputs := #[] }

/-- The builder's monad: a state of rows. -/
abbrev BuildM := StateM Builder

namespace Builder

/-- `Builder::row`: a new row, read as its output. -/
def row (x y c : Src) : BuildM Src :=
  modifyGet fun b => (.row b.rows.size, { b with rows := b.rows.push ⟨x, y, c⟩ })

/-- `Builder::input`: a free bit, a row reading its own output three times. -/
def input : BuildM Src :=
  modifyGet fun b =>
    let here := Src.row b.rows.size
    (here, { rows := b.rows.push ⟨here, here, here⟩, inputs := b.inputs.push b.rows.size })

/-- `Gates::not`: `¬a`, folded on constants; otherwise the row `(0, 1, a)`. -/
def notG : Src → BuildM Src
  | .zero => pure .one
  | .one => pure .zero
  | a => row .zero .one a

/-- `Gates::xor`: `a ⊕ b`, folded when either is a constant; otherwise the row `(0, a, b)`. The match arms
are the Rust's, tried in the same order. -/
def xorG : Src → Src → BuildM Src
  | .zero, v => pure v
  | v, .zero => pure v
  | .one, v => notG v
  | v, .one => notG v
  | a, b => row .zero a b

/-- `Gates::chi` on the XOR `xor`: `a ⊕ (¬b ∧ c)`, Keccak's χ, in one row `(b, a, c)` unless a constant makes it
cheaper. -/
def chiOf (xor : Src → Src → BuildM Src) (a b c : Src) : BuildM Src :=
  match b, c with
  | .one, _ => pure a
  | _, .zero => pure a
  | .zero, _ => xor a c
  | _, .one => do
    let notB ← notG b
    xor a notB
  | _, _ => row b a c

/-- `Gates::chi` on `xorG`. -/
abbrev chiG : Src → Src → Src → BuildM Src := chiOf xorG

/-! ## Keccak-f[1600]

On an XOR `xor` (membership's `xorG`, or ML-DSA's, which folds more), as `Gates::keccak_f` on a builder's `xor`. -/

/-- A Keccak state of wires: lane `i = x + 5y`, bit `z` at index `64 i + z`. -/
abbrev State := Array Src

/-- Bit `z` of lane `i`. -/
def State.get (a : State) (i z : Nat) : Src := a.getD (64 * i + z) .zero

section

variable (xor : Src → Src → BuildM Src)

/-- θ: the column parities (`c`, each a chain of four XORs), their mixes (`d`), then each lane XORed with its
column's mix; the loops in the Rust's order (`x`, then `z`, then `y`). -/
def thetaOf (a : State) : BuildM State := do
  let c ← (List.range 320).mapM fun k =>
    [1, 2, 3, 4].foldlM (fun acc y => xor acc (a.get (k / 64 + 5 * y) (k % 64))) (a.get (k / 64) (k % 64))
  let c := c.toArray
  let d ← (List.range 320).mapM fun k =>
    xor (State.get c ((k / 64 + 4) % 5) (k % 64)) (State.get c ((k / 64 + 1) % 5) ((k % 64 + 63) % 64))
  let d := d.toArray
  let a ← (List.range 1600).mapM fun k => xor (a.get (k / 64) (k % 64)) (State.get d (k / 64 % 5) (k % 64))
  pure a.toArray

/-- ρ and π, wiring only: lane `j` bit `z` reads lane `piInv j` bit `z - rho (piInv j)` (mod `64`). -/
def rhoPi (a : State) : State :=
  ((List.range 1600).map fun k =>
    a.get (Base.Keccak.piInv (k / 64)) ((k % 64 + 64 - Base.Keccak.rho (Base.Keccak.piInv (k / 64))) % 64)).toArray

/-- χ: one gadget a bit, in the Rust's order (`y`, then `x`, then `z`, that is `64 i + z`). -/
def chiStepOf (b : State) : BuildM State := do
  let a ← (List.range 1600).mapM fun k =>
    chiOf xor (b.get (k / 64) (k % 64)) (b.get ((k / 64 % 5 + 1) % 5 + 5 * (k / 64 / 5)) (k % 64))
      (b.get ((k / 64 % 5 + 2) % 5 + 5 * (k / 64 / 5)) (k % 64))
  pure a.toArray

/-- ι: a NOT where the round constant has a one, lane `0` only. -/
def iota (a : State) (rc : UInt64) : BuildM State := do
  let lane ← (List.range 64).mapM fun z =>
    if rc.toNat.testBit z then notG (a.get 0 z) else pure (a.get 0 z)
  let lane := lane.toArray
  pure ((List.range 1600).map fun k => if k < 64 then lane.getD k .zero else a.getD k .zero).toArray

/-- One round: θ, ρ and π, χ, ι. -/
def roundOf (a : State) (rc : UInt64) : BuildM State := do
  let a ← thetaOf xor a
  let b := rhoPi a
  let a ← chiStepOf xor b
  iota a rc

/-- `Gates::keccak_f`: Keccak-f[1600], the `24` rounds of leanerVM's `keccakRC`. -/
def keccakFOf (a : State) : BuildM State := keccakRC.foldlM (roundOf xor) a

end

/-- θ on `xorG`. -/
abbrev theta : State → BuildM State := thetaOf xorG

/-- χ on `xorG`. -/
abbrev chiStep : State → BuildM State := chiStepOf xorG

/-- A round on `xorG`. -/
abbrev round : State → UInt64 → BuildM State := roundOf xorG

/-- Keccak-f[1600] on `xorG`. -/
abbrev keccakF : State → BuildM State := keccakFOf xorG

/-- `Gates::shake`: SHAKE256 of a message of one block (`L ≤ 135` bytes), its `8 L` bits in byte order and low bit
first; SHAKE256's padding (bits `8L … 8L + 4` and `1087` one); read to `out ≤ 136` bytes, the output's `8 out` bits
likewise. -/
def shakeBlock (message : Array Src) (out : Nat) : BuildM (Array Src) := do
  let state : State := ((List.range 1600).map fun k =>
    if k < message.size then message.getD k .zero
    else if k < message.size + 5 then .one
    else if k = 64 * 16 + 63 then .one
    else .zero).toArray
  let digest ← keccakF state
  pure ((List.range (8 * out)).map fun k => digest.getD k .zero).toArray

/-- `n` free bits. -/
def freeBits (n : Nat) : BuildM (Array Src) := do
  let l ← (List.range n).mapM fun _ => input
  pure l.toArray

end Builder

/-! ## The membershipT statement -/

open Builder

/-- `tag_block`: `tag32 tag` as `256` constant wires, byte order, low bit first. -/
def tagBlock (tag : List UInt8) : Array Src :=
  ((List.range 256).map fun i =>
    if ((Spec.Frame.tag32 tag).getD (i / 8) 0).toNat.testBit (i % 8) then Src.one else Src.zero).toArray

/-- One level of the path: the sibling's `320` bits and the direction bit as inputs, the ordered pair by a swap
(`keep = ¬direction`, `left = χ(node, keep, differ) = node ⊕ (direction ∧ differ)`, `right = left ⊕ differ`,
`differ = node ⊕ sibling`), then its hash `h40("membership-node", left ‖ right)`, SHAKE256 read to 40 bytes. -/
def level (node : Array Src) : BuildM (Array Src) := do
  let sibling ← freeBits 320
  let direction ← input
  let keep ← notG direction
  let lr ← (List.range 320).mapM fun i => do
    let differ ← xorG (node.getD i .zero) (sibling.getD i .zero)
    let l ← chiG (node.getD i .zero) keep differ
    let r ← xorG l differ
    pure (l, r)
  shakeBlock (tagBlock Spec.Membership.nodeTag ++ (lr.map Prod.fst).toArray ++ (lr.map Prod.snd).toArray) 40

/-- The rows of `membershipT` before `finishT`: `x`, its hash `xh` (SHAKE256 of `tag32("membership-x") ‖ x` read to
80 bytes, one Keccak-f[1600]), the leaf its first `320` wires and `y` its last `320`, the `32` levels, the message
`h40("membership-msg", y ‖ root)`; the result is the message's wires. -/
def membershipBuild : BuildM (Array Src) := do
  let x ← freeBits 256
  let xh ← shakeBlock (tagBlock Spec.Membership.xTag ++ x) Spec.Membership.xhBytes
  let root ← (List.range PcsCircuit.depth).foldlM (fun node _ => level node) (xh.toList.take 320).toArray
  shakeBlock (tagBlock Spec.Membership.msgTag ++ (xh.toList.drop 320).toArray ++ root) 40

/-- Run a builder program from a builder: its result and the grown builder. -/
def runBuild {α : Type} (m : BuildM α) (b : Builder) : α × Builder := (m.run b).run

end Membership.F0.ChiCircuit

end
