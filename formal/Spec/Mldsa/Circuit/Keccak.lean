module

public import Spec.Mldsa.Circuit.Gb

/-!
# ML-DSA-87's circuit: Keccak-f[1600] and SHAKE256

`Gates::keccak_f`, `Gates::shake` (`crates/membership/quotient/src/circuit.rs`) on the ML-DSA builder `Gb`: membership's
rows of Keccak-f[1600] (`Spec.Membership.Build.round`) built with the gadgets' `xor`, `not` and `chi` (whose `xor` also
folds equal sources), and SHAKE256 of a message of any number of bytes, read to at most one block.

A state of wires is lane `x + 5y`, bit `z` at index `64 (x + 5y) + z` (`Spec.Membership.Build.WireState`).
-/

@[expose] public section

namespace Spec.Mldsa.Circuit

open Spec.Membership

namespace Gb

/-- One round of Keccak-f[1600] with the round constant `rc` (`keccak_f`'s loop body), the rows in the Rust's order:
θ's column parities, its `d`, each lane XORed with its `d`; ρ and π as wiring; χ, one row a bit, `y`, `x`, `z`; ι, a
NOT where `rc` has a one. -/
def round (a : Build.WireState) (rc : UInt64) : GbM Build.WireState := do
  let mut c : Array Src := Array.replicate (5 * 64) .zero
  for x in [0:5] do
    for z in [0:64] do
      let mut acc := a.at x z
      for y in [1:5] do
        acc ← xor acc (a.at (x + 5 * y) z)
      c := c.set! (64 * x + z) acc
  let cAt (x z : Nat) : Src := c.getD (64 * x + z) .zero
  let mut d : Array Src := Array.replicate (5 * 64) .zero
  for x in [0:5] do
    for z in [0:64] do
      d := d.set! (64 * x + z) (← xor (cAt ((x + 4) % 5) z) (cAt ((x + 1) % 5) ((z + 63) % 64)))
  let mut a := a
  for i in [0:25] do
    for z in [0:64] do
      a := a.set! (64 * i + z) (← xor (a.at i z) (d.getD (64 * (i % 5) + z) .zero))
  let mut b : Build.WireState := Array.replicate 1600 .zero
  for i in [0:25] do
    let r := Spec.Keccak.keccakRho.getD i 0
    for z in [0:64] do
      b := b.set! (64 * Spec.Keccak.keccakPi i + (z + r) % 64) (a.at i z)
  for y in [0:5] do
    for x in [0:5] do
      for z in [0:64] do
        a := a.set! (64 * (x + 5 * y) + z)
          (← chi (b.at (x + 5 * y) z) (b.at ((x + 1) % 5 + 5 * y) z) (b.at ((x + 2) % 5 + 5 * y) z))
  for z in [0:64] do
    if (rc >>> z.toUInt64) &&& 1 = 1 then
      a := a.set! z (← not (a.at 0 z))
  return a

/-- `keccak_f`: Keccak-f[1600] on wires, the `24` rounds. -/
def keccakF (a : Build.WireState) : GbM Build.WireState :=
  Spec.Keccak.keccakRC.foldlM round a

/-- `RATE`: SHAKE256's rate in bits. -/
def shakeRate : Nat := 1088

/-- `shake256`'s padded message: the message's bits, zeros to `blocks · 1088` bits (`blocks = ⌊len / 1088⌋ + 1`),
SHAKE256's padding with its suffix, `0x1F` at the message's end (bits `len … len + 4` one) and `0x80` in the last
block's last byte (bit `blocks · 1088 − 1` one). -/
def shakePad (message : Array Src) : Array Src :=
  let len := message.size
  let total := (len / shakeRate + 1) * shakeRate
  Array.ofFn (n := total) fun i ↦
    if i.val < len then message.getD i.val .zero
    else if i.val < len + 5 then .one
    else if i.val = total - 1 then .one
    else .zero

/-- `shake256`: SHAKE256 of `message` (its bits in byte order, low bit first; the Rust asserts whole bytes), read to
`outBits ≤ 1088` bits (at most one block, asserted): each block XORed into the state (lane `b / 64`, bit `b % 64`),
then Keccak-f[1600]; the output the state's first `outBits` bits. -/
def shake256 (message : Array Src) (outBits : Nat) : GbM (Array Src) := do
  require (message.size % 8 == 0 && outBits ≤ shakeRate)
  let padded := shakePad message
  let mut state : Build.WireState := Array.replicate 1600 .zero
  for k in [0:padded.size / shakeRate] do
    for b in [0:shakeRate] do
      state := state.set! b (← xor (state.getD b .zero) (padded.getD (k * shakeRate + b) .zero))
    state ← keccakF state
  return (Array.range outBits).map fun b ↦ state.getD b .zero

end Gb

end Spec.Mldsa.Circuit

end
