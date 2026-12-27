-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Ball.Gadgets

/-!
# FIPS 204's SampleInBall, on the first block of its stream

FIPS 204, Algorithm 29, at `τ = 60`: `s ← H(ρ)` squeezed for 8 bytes, `h ← BytesToBits(s)`; `c ← 0`; for
`i = 256 − τ, …, 255`: `j ← H.Squeeze(1)` while `j > i`; `c_i ← c_j`; `c_j ← (−1)^{h[i + τ − 256]}`. The stream is
given as its bits (`s n`, bit `n mod 8` of byte `n / 8`), so `h[n] = s n` for `n < 64` and byte `p` is
`bitsFrom (fun k ↦ s (8p + k)) 0 8`. Only the first 136 bytes (one SHAKE256 block, 1088 bits) are read:
`sampleInBall` is `none` when the loop needs more (`crates/mldsa/circuit/src/mldsa.rs`, `sample_in_ball`, reads on;
its result is this one whenever this one is `some`).
-/

@[expose] public section

namespace Mldsa.Ball

/-- Byte `p` of the stream. -/
def byteVal (s : Nat → Bool) (p : Nat) : Nat := bitsFrom (fun k ↦ s (8 * p + k)) 0 8

/-- The bytes SampleInBall's loop may read: `8 … 135`. -/
def streamBytes (s : Nat → Bool) : List Nat := (List.range 128).map (fun q ↦ byteVal s (8 + q))

/-- `j ← byte; while j > i: j ← byte`: the first byte `≤ i` and the bytes after it. -/
def nextJ (i : Nat) : List Nat → Option (Nat × List Nat)
  | [] => none
  | b :: bs => if b ≤ i then some (b, bs) else nextJ i bs

/-- The body after `j`: `c_i ← c_j`, `c_j ← (−1)^{h[i + τ − 256]}`. -/
def fipsStep (s : Nat → Bool) (i : Nat) (c : Nat → Int) (j : Nat) : Nat → Int :=
  Function.update (Function.update c i (c j)) j (if s (i + 60 - 256) then -1 else 1)

/-- The loop `for i, …` with `n` iterations left, on the bytes `bs` left. -/
def fipsLoop (s : Nat → Bool) : Nat → Nat → (Nat → Int) → List Nat → Option (Nat → Int)
  | 0, _, c, _ => some c
  | n + 1, i, c, bs =>
    match nextJ i bs with
    | none => none
    | some (j, bs') => fipsLoop s n (i + 1) (fipsStep s i c j) bs'

/-- SampleInBall (FIPS 204, Algorithm 29, `τ = 60`) on the stream's first 136 bytes: `c_k` for `k < 256`, or `none`
if the loop reads past byte 135. -/
def sampleInBall (s : Nat → Bool) : Option (Nat → Int) := fipsLoop s 60 196 (fun _ ↦ 0) (streamBytes s)

end Mldsa.Ball
