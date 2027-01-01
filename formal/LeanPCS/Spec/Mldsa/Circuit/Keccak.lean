module

public import LeanPCS.Spec.Mldsa.Circuit.Gb

/-!
# ML-DSA-87's circuit: Keccak-f[1600] and SHAKE256

`Gates::keccak_f`, `Gates::shake` (`crates/membership/quotient/src/circuit.rs`) on the ML-DSA builder `Gb`: membership's
Keccak-f[1600] (`Spec.Membership.Gates.keccakF`) on `Gb`'s gadgets (`Gb.gates`), and SHAKE256 of a message of any
number of bytes, read to at most one block.

A state of wires is lane `x + 5y`, bit `z` at index `64 (x + 5y) + z` (`Spec.Membership.Build.WireState`).
-/

@[expose] public section

namespace LeanPCS.Spec.Mldsa.Circuit

open Spec.Membership

namespace Gb

/-- One round of Keccak-f[1600] with the round constant `rc` (`keccak_f`'s loop body): membership's
(`Spec.Membership.Gates.round`) on the gadgets. -/
abbrev round : Build.WireState → UInt64 → GbM Build.WireState := gates.round

/-- `keccak_f`: Keccak-f[1600] on wires, the `24` rounds (membership's, `Spec.Membership.Gates.keccakF`, on the
gadgets). -/
abbrev keccakF : Build.WireState → GbM Build.WireState := gates.keccakF

/-- `RATE`: SHAKE256's rate in bits. -/
def shakeRate : Nat := 1088

/-- `Gates::shake`'s padded message: the message's bits, zeros to `blocks · 1088` bits (`blocks = ⌊len / 1088⌋ + 1`),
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

/-- `Gates::shake`: SHAKE256 of `message` (its bits in byte order, low bit first; the Rust asserts whole bytes), read to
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

end LeanPCS.Spec.Mldsa.Circuit

end
