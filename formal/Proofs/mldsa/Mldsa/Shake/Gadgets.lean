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

Against membership's gadgets (`Membership.F0.ChiCircuit.Builder`): `Gb::not` is `Builder::not` (`notG`, reused) and
ρ and π are wiring as there (`rhoPi`, reused); `Gb::xor` has one more arm, `a = b` gives the constant zero, so its
rows, and those of `Gb::chi` and `Gb::keccak_f` built on it, differ when a source repeats (`Gb.xor`, `Gb.chi`,
`Gb.theta`, `Gb.chiStep`, `Gb.iota`, `Gb.round`, `Gb.keccakF`, the loops in the Rust's order). `Gb.shake256`:
SHAKE256 of a message of bits (byte order, low bit first), pad10*1 with SHAKE's suffix (`padSrc`: ones at bits
`len … len + 4` and at bit `1088 · blocks − 1`, `blocks = len / 1088 + 1`), each `1088`-bit block XORed into the
rate lanes one bit at a time (`Gb.absorb`), Keccak-f after each block, the first `outBits` bits of the state read.
What these rows compute: `Mldsa.Shake.KeccakF`, `Mldsa.Shake.Shake256`.
-/

namespace Mldsa.Shake

open Membership.F0.ChiCircuit
open Membership.F0.ChiCircuit.Builder (row notG rhoPi State)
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

/-- `Gb::chi`: Keccak's χ `a ⊕ (¬b ∧ c)`, the row `(b, a, c)` unless a constant makes it cheaper. -/
def chi (a b c : Src) : BuildM Src :=
  match b, c with
  | .one, _ => pure a
  | _, .zero => pure a
  | .zero, _ => xor a c
  | _, .one => do
    let notB ← notG b
    xor a notB
  | _, _ => row b a c

/-- θ: the column parities (each a chain of four XORs), their mixes, then each lane XORed with its column's mix; the
loops in the Rust's order (`x`, then `z`, then `y`). -/
def theta (a : State) : BuildM State := do
  let c ← (List.range 320).mapM fun k =>
    [1, 2, 3, 4].foldlM (fun acc y => xor acc (a.get (k / 64 + 5 * y) (k % 64))) (a.get (k / 64) (k % 64))
  let c := c.toArray
  let d ← (List.range 320).mapM fun k =>
    xor (Builder.State.get c ((k / 64 + 4) % 5) (k % 64))
      (Builder.State.get c ((k / 64 + 1) % 5) ((k % 64 + 63) % 64))
  let d := d.toArray
  let a ← (List.range 1600).mapM fun k =>
    xor (a.get (k / 64) (k % 64)) (Builder.State.get d (k / 64 % 5) (k % 64))
  pure a.toArray

/-- χ: one gadget a bit, in the Rust's order (`y`, then `x`, then `z`, that is `64 i + z`). -/
def chiStep (b : State) : BuildM State := do
  let a ← (List.range 1600).mapM fun k =>
    chi (b.get (k / 64) (k % 64)) (b.get ((k / 64 % 5 + 1) % 5 + 5 * (k / 64 / 5)) (k % 64))
      (b.get ((k / 64 % 5 + 2) % 5 + 5 * (k / 64 / 5)) (k % 64))
  pure a.toArray

/-- ι: a NOT where the round constant has a one, lane `0` only. -/
def iota (a : State) (rc : UInt64) : BuildM State := do
  let lane ← (List.range 64).mapM fun z =>
    if rc.toNat.testBit z then notG (a.get 0 z) else pure (a.get 0 z)
  let lane := lane.toArray
  pure ((List.range 1600).map fun k => if k < 64 then lane.getD k .zero else a.getD k .zero).toArray

/-- One round: θ, ρ and π, χ, ι. -/
def round (a : State) (rc : UInt64) : BuildM State := do
  let a ← theta a
  let b := rhoPi a
  let a ← chiStep b
  iota a rc

/-- `Gb::keccak_f`: Keccak-f[1600], the `24` rounds of `keccakRC`. -/
def keccakF (a : State) : BuildM State := keccakRC.foldlM round a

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
