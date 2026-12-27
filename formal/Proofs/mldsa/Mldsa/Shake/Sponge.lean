-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Circ.Shake320Spec
import Base.Facts

@[expose] public section

/-!
# SHAKE256 of a byte string, block by block and bit by bit

`shake256 data n`: SHAKE256 (FIPS 202) of `data` read to `n ≤ 136` bytes, the first `n` bytes of the rate after the
last block of `Spec.LeanPcs.shakeStateWith` at Keccak-f[1600] (the sponge of the transcript chain and of
SHAKE256-320, `h40`). It is the state after `data.length / 136 + 1` blocks (`shakeState_eq`): `stateAfter`, each
block (`blockOf`: a whole one, or the padded last one, `0x1F` after the message and `0x80` XORed into its last byte)
XORed into the rate (`laneBits_absorbInput`), then Keccak-f. Bit `i` of block `b` is bit `1088 b + i` of the padded
message (`bitOf_blockOf`, `padBit`: the message's bits, low bit first, then ones at `8 L … 8 L + 4` and at
`1088 (L / 136 + 1) − 1`, an `L`-byte message), and bit `k < 8 n` of `shake256 data n` is the state's bit
(`bitOf_shake256`). Adapted from `Pi2.Circuit.SpongeMath` (π2's sponges), for SHAKE256's suffix alone.
-/

namespace Mldsa.Shake

open Spec.Keccak Base.Keccak
export Spec (bitOf)

/-- SHAKE256's state after the last block of `data`, at Keccak-f[1600]. -/
def shakeState (data : Spec.Bytes) : KeccakState := Id.run (Spec.LeanPcs.shakeStateWith Spec.keccakPerm data)

/-- **SHAKE256** (FIPS 202) of `data`, read to `n ≤ 136` bytes: the first `n` bytes of the rate after the last
block. -/
def shake256 (data : Spec.Bytes) (n : Nat) : Spec.Bytes := (Spec.rateBytes (shakeState data)).take n

/-- Bit `i` of SHAKE256's padded message of `data`: the message's bits (low bit first), then `0x1F`'s five ones
after it and the last bit of the last block (`0x80` in its last byte), zeros elsewhere. -/
def padBit (data : Spec.Bytes) (i : Nat) : Bool :=
  if i < 8 * data.length then bitOf data i
  else if i < 8 * data.length + 5 then true
  else if i = 1088 * (data.length / 136 + 1) - 1 then true
  else false

/-- Block `b` of the padded message: a whole block of the message, or the padded last one. -/
def blockOf (data : Spec.Bytes) (b : Nat) : Spec.Bytes :=
  if 136 * (b + 1) ≤ data.length then (data.drop (136 * b)).take 136
  else Spec.LeanPcs.shakePadBlock (data.drop (136 * b))

/-- **The sponge's state after `b` blocks.** -/
def stateAfter (data : Spec.Bytes) : Nat → KeccakState
  | 0 => Vector.replicate 25 0
  | b + 1 => keccakF1600 (absorbInput (stateAfter data b) (blockOf data b))

/-- Absorbing from block `b` on reaches the state after the last block. -/
theorem shakeAbsorb_from (data : Spec.Bytes) :
    ∀ k b, k + b = data.length / 136 →
      Id.run (Spec.LeanPcs.shakeAbsorbWith Spec.keccakPerm k (stateAfter data b) (data.drop (136 * b))) =
        stateAfter data (data.length / 136 + 1) := by
  intro k
  induction k with
  | zero =>
    intro b hkb
    have hb : b = data.length / 136 := by omega
    subst hb
    have hblk : blockOf data (data.length / 136) =
        Spec.LeanPcs.shakePadBlock (data.drop (136 * (data.length / 136))) := by
      unfold blockOf
      rw [ite_eq_right (by omega)]
    show keccakF1600 (absorbInput _ _) = keccakF1600 (absorbInput _ _)
    rw [hblk]
  | succ k ih =>
    intro b hkb
    have e : (data.drop (136 * b)).drop 136 = data.drop (136 * (b + 1)) := by
      rw [List.drop_drop]; exact congrArg (List.drop · data) (by omega)
    have hblk : blockOf data b = (data.drop (136 * b)).take 136 := by
      unfold blockOf
      rw [ite_eq_left (by omega)]
    have step : Id.run (Spec.LeanPcs.shakeAbsorbWith Spec.keccakPerm (k + 1) (stateAfter data b)
          (data.drop (136 * b))) =
        Id.run (Spec.LeanPcs.shakeAbsorbWith Spec.keccakPerm k (stateAfter data (b + 1))
          (data.drop (136 * (b + 1)))) := by
      rw [← e]
      show Id.run (Spec.LeanPcs.shakeAbsorbWith Spec.keccakPerm k (keccakF1600 (absorbInput (stateAfter data b)
        ((data.drop (136 * b)).take 136))) ((data.drop (136 * b)).drop rate)) = _
      rw [← hblk]
      rfl
    rw [step]
    exact ih (b + 1) (by omega)

/-- **SHAKE256's state is the state after `data.length / 136 + 1` blocks.** -/
theorem shakeState_eq (data : Spec.Bytes) : shakeState data = stateAfter data (data.length / 136 + 1) := by
  have := shakeAbsorb_from data (data.length / 136) 0 (by omega)
  rw [Nat.mul_zero, List.drop_zero] at this
  exact this

/-! ## Bits -/

/-- The zero state's bits. -/
theorem laneBits_zero (i z : Nat) : laneBits (Vector.replicate 25 0) i z = false := by
  unfold laneBits F1600.lane
  by_cases h : i < 25
  · simp [Array.getD, h]
  · simp [Array.getD, h]

/-- **A block's input, bit by bit**: the state's bit, XOR the block's in the rate. -/
theorem laneBits_absorbInput (s : KeccakState) (block : Spec.Bytes) {i z : Nat} (hi : i < 25) (hz : z < 64) :
    laneBits (absorbInput s block) i z = (laneBits s i z ^^ (decide (i < 17) && bitOf block (64 * i + z))) := by
  have hl : F1600.lane (absorbInput s block) i =
      if i < 17 then F1600.lane s i ^^^ littleEndianLane block i else F1600.lane s i := by
    simp [absorbInput, F1600.lane, Array.getD, hi]
  unfold laneBits
  rw [hl]
  by_cases h : i < 17
  · simp only [h, ↓reduceIte, UInt64.toBitVec_xor, BitVec.getLsbD_xor, leLane_bit _ _ hz, decide_true,
      Bool.true_and]
  · simp only [h, ↓reduceIte, decide_false, Bool.false_and, Bool.xor_false]

/-- Byte `q < 136` of the block at `a` is byte `a + q` of the data. -/
theorem getD_take_drop (d : Spec.Bytes) (a q : Nat) (hq : q < 136) :
    ((d.drop a).take 136).getD q 0 = d.getD (a + q) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hq, ↓reduceIte, List.getElem?_drop]

/-- Byte `q` after dropping `a` bytes is byte `a + q`. -/
theorem getD_drop (d : Spec.Bytes) (a q : Nat) : (d.drop a).getD q 0 = d.getD (a + q) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **Block `b`'s bits are the padded message's.** -/
theorem bitOf_blockOf (data : Spec.Bytes) {b i : Nat} (hb : b ≤ data.length / 136) (hi : i < 1088) :
    bitOf (blockOf data b) i = padBit data (1088 * b + i) := by
  unfold blockOf padBit
  split
  next hwhole =>
    rw [ite_eq_left (by omega)]
    unfold bitOf
    rw [getD_take_drop _ _ _ (by omega), show (1088 * b + i) / 8 = 136 * b + i / 8 by omega,
      show (1088 * b + i) % 8 = i % 8 by omega]
  next hlast =>
    have hb' : b = data.length / 136 := by omega
    subst hb'
    have hlen : (data.drop (136 * (data.length / 136))).length = data.length - 136 * (data.length / 136) :=
      List.length_drop
    rw [Membership.F0.PcsCircuit.padBit_shake _ (by omega) hi, hlen]
    generalize hq : data.length / 136 = q at hlen hlast ⊢
    by_cases h1 : i < 8 * (data.length - 136 * q)
    · rw [ite_eq_left h1, ite_eq_left (show 1088 * q + i < 8 * data.length by omega)]
      unfold bitOf
      rw [getD_drop, show (1088 * q + i) / 8 = 136 * q + i / 8 by omega,
        show (1088 * q + i) % 8 = i % 8 by omega]
    rw [ite_eq_right h1, ite_eq_right (show ¬ 1088 * q + i < 8 * data.length by omega)]
    by_cases h2 : i < 8 * (data.length - 136 * q) + 5
    · rw [ite_eq_left h2, ite_eq_left (show 1088 * q + i < 8 * data.length + 5 by omega)]
    rw [ite_eq_right h2, ite_eq_right (show ¬ 1088 * q + i < 8 * data.length + 5 by omega)]
    by_cases h3 : i = 64 * 16 + 63
    · rw [ite_eq_left h3, ite_eq_left (show 1088 * q + i = 1088 * (q + 1) - 1 by omega)]
    rw [ite_eq_right h3, ite_eq_right (show ¬ 1088 * q + i = 1088 * (q + 1) - 1 by omega)]

/-- Bit `i < 1088` of a state's rate bytes is the state's. -/
theorem bitOf_rateBytes (s : KeccakState) {i : Nat} (hi : i < 1088) :
    bitOf (Spec.rateBytes s) i = laneBits s (i / 64) (i % 64) := by
  unfold bitOf Spec.rateBytes laneBits
  rw [flatMap_chunk_getD _ (fun _ ↦ rfl) 17 _ (by omega), wordBytes_bit _ (by omega) (by omega),
    show i / 8 / 8 = i / 64 by omega, show 8 * (i / 8 % 8) + i % 8 = i % 64 by omega]

/-- **SHAKE256's output, bit by bit**: bit `k < 8 n` of `shake256 data n` is the final state's bit. -/
theorem bitOf_shake256 (data : Spec.Bytes) {n k : Nat} (hn : n ≤ 136) (hk : k < 8 * n) :
    bitOf (shake256 data n) k = laneBits (shakeState data) (k / 64) (k % 64) := by
  have e : bitOf (shake256 data n) k = bitOf (Spec.rateBytes (shakeState data)) k := by
    unfold shake256 bitOf
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show k / 8 < n by omega, ↓reduceIte]
  rw [e, bitOf_rateBytes _ (by omega)]

/-- `shake256 data n` has `n` bytes (`n ≤ 136`). -/
theorem shake256_length (data : Spec.Bytes) {n : Nat} (hn : n ≤ 136) : (shake256 data n).length = n := by
  have h : (Spec.rateBytes (shakeState data)).length = 136 := by
    simp [Spec.rateBytes, List.length_flatMap, wordBytes]
  simp [shake256, h, hn]

end Mldsa.Shake

end
