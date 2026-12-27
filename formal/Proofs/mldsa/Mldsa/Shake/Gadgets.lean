-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Chi.Defs

@[expose] public section

/-!
# The ML-DSA circuit's Keccak-f and SHAKE256 rows, transcribed

`Gb::xor` (`crates/mldsa/circuit/src/gadgets.rs`) and `Gates::chi`, `Gates::keccak_f`, `Gates::shake`
(`crates/membership/quotient/src/circuit.rs`) on `Gb`, in membership's builder monad (`Membership.F0.ChiCircuit.BuildM`,
a state of rows): `Gb::finish` replays every row of a `Gb` into `quotient::circuit::Builder` in order (a bit as
`Builder::input`, any other row as `Builder::row`), which is the builder `BuildM` transcribes, so a row of `Gb` is a row
of that builder at the same index.

Against membership's gadgets (`Membership.F0.ChiCircuit.Builder`): `Gb::not` is `Builder::not` (`notG`), and χ,
Keccak-f[1600] and its steps are membership's on `Gb::xor` (`chiOf`, `thetaOf`, `chiStepOf`, `roundOf`, `keccakFOf`),
which has one more arm, `a = b` gives the constant zero: the rows differ from membership's when a source repeats.
`Gb.shake256`: SHAKE256 of a message of bits (byte order, low bit first), pad10*1 with SHAKE's suffix (`padSrc`: ones at
bits `len … len + 4` and at bit `1088 · blocks − 1`, `blocks = len / 1088 + 1`), each `1088`-bit block XORed into the
rate lanes one bit at a time (`Gb.absorb`), Keccak-f after each block, the first `outBits` bits of the state read.
What these rows compute: `Mldsa.Shake.KeccakF`, `Mldsa.Shake.Shake256`.
-/

namespace Mldsa.Shake

open Membership.F0.ChiCircuit
open Membership.F0.ChiCircuit.Builder (row notG chiOf thetaOf chiStepOf roundOf keccakFOf State)
open Spec.Keccak (keccakRC)

namespace Gb

/-- `Gb::xor`: `a ⊕ b`, folded when either is a constant (a NOT when either is one), the constant zero when the two
sources are one, otherwise the row `(0, a, b)`; the arms in the Rust's order. -/
def xor : Src → Src → BuildM Src
  | .zero, v => pure v
  | v, .zero => pure v
  | .one, v => notG v
  | v, .one => notG v
  | a, b => if a = b then pure .zero else row .zero a b

/-- `Gb::chi`: Keccak's χ on `Gb::xor`. -/
abbrev chi : Src → Src → Src → BuildM Src := chiOf xor

/-- θ on `Gb::xor`. -/
abbrev theta : State → BuildM State := thetaOf xor

/-- χ on `Gb::xor`. -/
abbrev chiStep : State → BuildM State := chiStepOf xor

/-- A round on `Gb::xor`. -/
abbrev round : State → UInt64 → BuildM State := roundOf xor

/-- `Gb::keccak_f`: Keccak-f[1600] on `Gb::xor`. -/
abbrev keccakF : State → BuildM State := keccakFOf xor

/-- The rate in bits (`RATE`). -/
def rateBits : Nat := 1088

/-- The blocks of a message of `len` bits once padded: `len / 1088 + 1`. -/
def blocks (len : Nat) : Nat := len / rateBits + 1

/-- Bit `k` of the padded message (`padded`): the message's, ones at `len … len + 4` (`0x1F` at the byte after a
whole-byte message), one at the last bit of the last block (`0x80` in its last byte), zeros elsewhere. -/
def padSrc (message : Array Src) (k : Nat) : Src :=
  if k < message.size then message.getD k .zero
  else if k < message.size + 5 then .one
  else if k = rateBits * blocks message.size - 1 then .one
  else .zero

/-- Absorb block `blk` of the padded message: its `1088` bits XORed into the rate, bit `k` into state bit `k`, in
order; the capacity kept. -/
def absorb (message : Array Src) (state : State) (blk : Nat) : BuildM State := do
  let rate ← (List.range rateBits).mapM fun k => xor (state.getD k .zero) (padSrc message (rateBits * blk + k))
  let rate := rate.toArray
  pure ((List.range 1600).map fun k => if k < rateBits then rate.getD k .zero else state.getD k .zero).toArray

/-- One block: absorbed, then Keccak-f. -/
def block (message : Array Src) (state : State) (blk : Nat) : BuildM State := do
  let state ← absorb message state blk
  keccakF state

/-- The zero state. -/
def zeroState : State := Array.replicate 1600 .zero

/-- `Gates::shake(message, out)` on `Gb`: the blocks of the padded message, absorbed in order from the zero state, then
the state's first `outBits` bits (at most `1088`, one block). -/
def shake256 (message : Array Src) (outBits : Nat) : BuildM (Array Src) := do
  let state ← (List.range (blocks message.size)).foldlM (block message) zeroState
  pure ((List.range outBits).map fun k => state.getD k .zero).toArray

end Gb

end Mldsa.Shake

end
