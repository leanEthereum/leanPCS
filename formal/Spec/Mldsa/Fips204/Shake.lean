module

public import Spec.Bytes

/-!
# ML-DSA-87: SHAKE128 and SHAKE256

FIPS 204 §3.7 (the XOFs `G = SHAKE128` and `H = SHAKE256`), on FIPS 202's sponge over Keccak-f[1600]
(`LeanVM.Semantics.keccakF1600`): the rate `r` bytes (168 for SHAKE128, 136 for SHAKE256), the message padded with
`0x1F ‖ 0^* ‖ 0x80` (FIPS 202's `SHAKE` suffix `1111` then pad10*1), each block XORed into the first `r/8` lanes
little-endian and the state permuted; then the output read from the first `r` bytes of the state, the state permuted
between blocks. Bytes throughout, as the Rust's `sha3` crate (`crates/mldsa/circuit/src/mldsa.rs`).

FIPS 204's incremental API (`Init`, `Absorb`, `Squeeze`) reads the same stream: `xof r data len` is its first `len`
bytes, and a run of squeezes reads consecutive pieces of it (`Mldsa.Fips.xof_prefix`).
-/

@[expose] public section

namespace Spec.Mldsa.Fips204

open LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState keccakF1600)

/-- SHAKE128's rate in bytes (`G`). -/
def rate128 : Nat := 168

/-- SHAKE256's rate in bytes (`H`). -/
def rate256 : Nat := 136

/-- One block absorbed: XORed into the first `rate / 8` lanes little-endian, then Keccak-f[1600]. -/
def absorbBlock (rate : Nat) (state : KeccakState) (block : Bytes) : KeccakState :=
  keccakF1600 (Vector.ofFn fun i ↦
    if i.val < rate / 8 then LeanVM.Semantics.Keccak.lane state i ^^^ littleEndianLane block i
    else LeanVM.Semantics.Keccak.lane state i)

/-- The last block: the remaining `0` to `rate − 1` bytes, `0x1F` after them, zeros, and `0x80` XORed into the
block's last byte. -/
def padBlock (rate : Nat) (remainingBytes : Bytes) : Bytes :=
  ((remainingBytes ++ List.replicate (rate - remainingBytes.length) 0).modify
      remainingBytes.length (· ^^^ 0x1F)).modify (rate - 1) (· ^^^ 0x80)

/-- Absorb `data`: `wholeBlockCount` whole blocks of `rate` bytes, then the padded last block. -/
def absorb (rate : Nat) : (wholeBlockCount : Nat) → KeccakState → Bytes → KeccakState
  | 0, state, data => absorbBlock rate state (padBlock rate data)
  | wholeBlockCount + 1, state, data => absorb rate wholeBlockCount (absorbBlock rate state (data.take rate))
      (data.drop rate)

/-- The sponge's state after absorbing `data` from the zero state: the state the output is read from. -/
def spongeState (rate : Nat) (data : Bytes) : KeccakState :=
  absorb rate (data.length / rate) (Vector.replicate 25 0) data

/-- The first `rate` bytes of a state: one block of output, lanes little-endian. -/
def outputBlock (rate : Nat) (state : KeccakState) : Bytes :=
  (List.range rate).map fun i ↦ (LeanVM.Semantics.Keccak.lane state (i / 8) >>> (8 * (i % 8)).toUInt64).toUInt8

/-- `blocks` blocks of output from `state`: its block, then the blocks of the permuted state. -/
def squeezeBlocks (rate : Nat) : (blocks : Nat) → KeccakState → Bytes
  | 0, _ => []
  | blocks + 1, state => outputBlock rate state ++ squeezeBlocks rate blocks (keccakF1600 state)

/-- The XOF of rate `rate`: its first `len` bytes on `data`. -/
def xof (rate : Nat) (data : Bytes) (len : Nat) : Bytes :=
  (squeezeBlocks rate ((len + rate - 1) / rate) (spongeState rate data)).take len

/-- `G(data, len)`: SHAKE128's first `len` bytes. -/
def shake128 (data : Bytes) (len : Nat) : Bytes := xof rate128 data len

/-- `H(data, len)`: SHAKE256's first `len` bytes. -/
def shake256 (data : Bytes) (len : Nat) : Bytes := xof rate256 data len

end Spec.Mldsa.Fips204

end
