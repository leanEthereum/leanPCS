-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Circ.Defs
public import Base.Keccak.Bits

@[expose] public section

/-!
# SHAKE256-320 of a one-block message, bit by bit

`shake320_bits`: bit `k < 320` of SHAKE256-320 (`Spec.LeanPcs.shake256_320With` at Keccak-f[1600], its digest's
`40` bytes) of a message of `L ≤ 135` bytes is bit `k` of Keccak-f[1600] on `ShakeBits.init L` of the message's bits:
one block, the message, `0x1F` at byte `L`, zeros, `0x80` XORed into byte `135` (`shakePadBlock`), the digest the
first five lanes, little-endian (`digestBytes`). `h40 tag x` is SHAKE256-320 of `tag32 tag ‖ x` (`h40_eq_S320`).
-/


namespace Membership.F0.PcsCircuit

open Spec.Field Spec.Keccak
open Base.Keccak

/-- SHAKE256-320 of a byte string at Keccak-f[1600], its `40` bytes. -/
def S320 (data : List UInt8) : List UInt8 :=
  Spec.LeanPcs.digestBytes (Id.run (Spec.LeanPcs.shake256_320With Spec.keccakPerm data))

/-- `h40 tag x` is SHAKE256-320 of `tag32 tag ‖ x`. -/
theorem h40_eq_S320 (tag x : List UInt8) : Spec.Frame.h40 tag x = S320 (Spec.Frame.tag32 tag ++ x) := rfl

/-- `S320` returns `40` bytes. -/
theorem S320_length (data : List UInt8) : (S320 data).length = 40 := by
  unfold S320 Spec.LeanPcs.digestBytes
  generalize Id.run (Spec.LeanPcs.shake256_320With Spec.keccakPerm data) = d
  have hw : ∀ w, (wordBytes w).length = 8 := fun w => by simp [wordBytes]
  obtain ⟨⟨l⟩, hl⟩ := d
  simp only [List.size_toArray] at hl
  match l, hl with
  | [a, b, c, e, f], _ => simp [Vector.toList, hw]

/-- The state SHAKE256 of a short message (one block) applies Keccak-f[1600] to. -/
def absorbState (data : List UInt8) : KeccakState :=
  Vector.ofFn fun i => if i.val < 17 then
    F1600.lane (Vector.replicate 25 0) i ^^^ littleEndianLane (Spec.LeanPcs.shakePadBlock data) i
    else F1600.lane (Vector.replicate 25 0) i

theorem shake_eq (data : List UInt8) (h : data.length < 136) :
    Id.run (Spec.LeanPcs.shake256_320With Spec.keccakPerm data) =
      #v[F1600.lane (keccakF1600 (absorbState data)) 0, F1600.lane (keccakF1600 (absorbState data)) 1,
        F1600.lane (keccakF1600 (absorbState data)) 2, F1600.lane (keccakF1600 (absorbState data)) 3,
        F1600.lane (keccakF1600 (absorbState data)) 4] := by
  have h0 : data.length / rate = 0 := Nat.div_eq_of_lt (by simpa [rate] using h)
  simp only [Spec.LeanPcs.shake256_320With, Spec.LeanPcs.shakeStateWith, h0]
  rfl

theorem testBit_toNat8 (b : UInt8) (t : Nat) : b.toNat.testBit t = b.toBitVec.getLsbD t := by
  rw [← UInt8.toNat_toBitVec, BitVec.testBit_toNat]

theorem leLane_bit (bytes : List UInt8) (i z : Nat) (hz : z < 64) :
    (littleEndianLane bytes i).toBitVec.getLsbD z = (bytes.getD (8 * i + z / 8) 0).toNat.testBit (z % 8) := by
  rw [testBit_toNat8]
  simp only [littleEndianLane, List.range, List.range.loop, List.foldl]
  interval_cases z <;> simp [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft]

/-- Byte `q` of SHAKE256's padded block of `data`, `L ≤ 135` bytes: the message, then `0x1F` at `L`, zeros, `0x80`
XORed into byte `135`. -/
theorem shakePadBlock_getD (data : List UInt8) (h : data.length ≤ 135) (q : Nat) (hq : q < 136) :
    (Spec.LeanPcs.shakePadBlock data).getD q 0 =
      ((if q < data.length then data.getD q 0 else 0) ^^^ (if q = data.length then 0x1F else 0)) ^^^
        (if q = 135 then 0x80 else 0) := by
  simp only [Spec.LeanPcs.shakePadBlock, rate, padLast, List.getD_eq_getElem?_getD, List.getElem?_modify,
    List.getElem?_append, List.getElem?_replicate]
  by_cases hql : q < data.length
  · have h1 : ¬ 135 = q := by omega
    have h2 : ¬ data.length = q := by omega
    have h3 : ¬ q = data.length := by omega
    have h4 : ¬ q = 135 := by omega
    simp [hql, h1, h2, h3, h4]
  · have hr : q - data.length < 136 - data.length := by omega
    by_cases hL : q = data.length
    · subst hL
      by_cases h135 : data.length = 135
      · simp [h135]
      · have h1 : ¬ 135 = data.length := fun e => h135 e.symm
        simp [h135, h1, hq]
    · have h2 : ¬ data.length = q := fun e => hL e.symm
      by_cases h135 : q = 135
      · subst h135; simp [hql, hL, hr, h2]
      · have h1 : ¬ 135 = q := fun e => h135 e.symm
        simp [hql, hL, hr, h1, h2, h135]

/-- Bit `q` of a byte string: bit `q % 8` of byte `q / 8`. -/
def bitOf (bytes : List UInt8) (q : Nat) : Bool := (bytes.getD (q / 8) 0).toNat.testBit (q % 8)

/-- The state SHAKE256-320 of an `L`-byte message (`L ≤ 135`) starts Keccak-f[1600] from, as bits: the message's
`8 L` bits, low bit first, then the padding, bits `8L … 8L + 4` (`0x1F` at byte `L`) and bit `1087` (`0x80` at
byte `135`); the circuit's `shake320` state. -/
def ShakeBits.init (L : Nat) (m : Nat → Bool) : Bits := fun i z =>
  if 64 * i + z < 8 * L then m (64 * i + z) else if 64 * i + z < 8 * L + 5 then true
  else if 64 * i + z = 64 * 16 + 63 then true else false

/-- The bits of SHAKE256's padded byte `q` of an `L`-byte message. -/
theorem padByte_bit (data : List UInt8) (h : data.length ≤ 135) (q t : Nat) (hq : q < 136) (ht : t < 8) :
    ((Spec.LeanPcs.shakePadBlock data).getD q 0).toNat.testBit t =
      (if 8 * q + t < 8 * data.length then bitOf data (8 * q + t)
      else if 8 * q + t < 8 * data.length + 5 then true
      else if 8 * q + t = 64 * 16 + 63 then true else false) := by
  rw [shakePadBlock_getD data h q hq]
  have hb : (8 * q + t) / 8 = q := by omega
  have hm : (8 * q + t) % 8 = t := by omega
  by_cases hql : q < data.length
  · rw [ite_eq_left hql, ite_eq_right (show ¬ q = data.length by omega), ite_eq_right (show ¬ q = 135 by omega),
      ite_eq_left (show 8 * q + t < 8 * data.length by omega), bitOf, hb, hm]
    simp
  · rw [ite_eq_right hql, ite_eq_right (show ¬ 8 * q + t < 8 * data.length by omega)]
    by_cases hL : q = data.length
    · rw [ite_eq_left hL]
      by_cases h135 : q = 135
      · rw [ite_eq_left h135]
        have hL' : data.length = 135 := by omega
        rw [hL', h135]
        interval_cases t <;> decide
      · rw [ite_eq_right h135, ite_eq_right (show ¬ 8 * q + t = 64 * 16 + 63 by omega), ← hL]
        by_cases h5 : t < 5
        · rw [ite_eq_left (show 8 * q + t < 8 * q + 5 by omega)]
          interval_cases t <;> decide
        · rw [ite_eq_right (show ¬ 8 * q + t < 8 * q + 5 by omega)]
          interval_cases t <;> decide
    · rw [ite_eq_right hL, ite_eq_right (show ¬ 8 * q + t < 8 * data.length + 5 by omega)]
      by_cases h135 : q = 135
      · rw [ite_eq_left h135, h135]
        interval_cases t <;> decide
      · rw [ite_eq_right h135, ite_eq_right (show ¬ 8 * q + t = 64 * 16 + 63 by omega)]
        simp

theorem absorb_bits (data : List UInt8) (h : data.length ≤ 135) :
    BitsEq (laneBits (absorbState data)) (ShakeBits.init data.length (bitOf data)) := by
  intro i hi z hz
  simp only [laneBits, absorbState, F1600.lane]
  simp only [Vector.toArray_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi, dite_true,
    Option.getD_some, Vector.toArray_replicate, Array.getElem?_replicate, ite_true, UInt64.zero_xor]
  unfold ShakeBits.init
  by_cases h17 : i < 17
  · rw [ite_eq_left h17, leLane_bit _ _ _ hz, padByte_bit data h _ _ (by omega) (Nat.mod_lt _ (by decide)),
      show 8 * (8 * i + z / 8) + z % 8 = 64 * i + z by omega]
  · rw [ite_eq_right h17]
    have e1 : ¬ 64 * i + z < 8 * data.length := by omega
    have e2 : ¬ 64 * i + z < 8 * data.length + 5 := by omega
    have e3 : ¬ 64 * i + z = 64 * 16 + 63 := by omega
    rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right e3]
    simp

/-- SHAKE256-320 of an `L`-byte message, as bits: bit `k` of the digest. -/
def ShakeBits.hash (L : Nat) (m : Nat → Bool) (k : Nat) : Bool :=
  KeccakBits.keccakF (ShakeBits.init L m) (k / 64) (k % 64)

theorem digestBytes_getD (w0 w1 w2 w3 w4 : UInt64) (p : Nat) (hp : p < 40) :
    (Spec.LeanPcs.digestBytes #v[w0, w1, w2, w3, w4]).getD p 0 =
      (wordBytes (#[w0, w1, w2, w3, w4].getD (p / 8) 0)).getD (p % 8) 0 := by
  have hl : ∀ w, (wordBytes w).length = 8 := fun w => by simp [wordBytes]
  have e : Spec.LeanPcs.digestBytes #v[w0, w1, w2, w3, w4] =
      wordBytes w0 ++ (wordBytes w1 ++ (wordBytes w2 ++ (wordBytes w3 ++ wordBytes w4))) := by
    simp [Spec.LeanPcs.digestBytes]
  rw [e]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, hl]
  interval_cases p <;> simp

/-- **SHAKE256-320 of a one-block message, bit by bit.** -/
theorem shake320_bits (data : List UInt8) (h : data.length ≤ 135) (k : Nat) (hk : k < 320) :
    bitOf (S320 data) k = ShakeBits.hash data.length (bitOf data) k := by
  have hS := keccakF_bits (absorbState data) (k / 64) (by omega) (k % 64) (mod64_lt k)
  have hI := foldl_round_congr keccakRC (absorb_bits data h) (k / 64) (by omega) (k % 64) (mod64_lt k)
  simp only [ShakeBits.hash, KeccakBits.keccakF] at hS ⊢
  rw [← hI, ← hS]
  unfold S320 bitOf
  rw [shake_eq data (by omega), digestBytes_getD _ _ _ _ _ _ (by omega),
    wordBytes_bit _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  have e : 8 * (k / 8 % 8) + k % 8 = k % 64 := by omega
  rw [e, show k / 8 / 8 = k / 64 by omega]
  have hj : k / 64 < 5 := by omega
  simp only [laneBits]
  generalize k / 64 = j at hj ⊢
  have g : ∀ (w0 w1 w2 w3 w4 : UInt64) (j : Nat), j < 5 →
      #[w0, w1, w2, w3, w4].getD j 0 = [w0, w1, w2, w3, w4].getD j 0 :=
    fun _ _ _ _ _ _ _ => by simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  rw [g _ _ _ _ _ _ hj]
  interval_cases j <;> simp only [List.getD_cons_zero, List.getD_cons_succ]

end Membership.F0.PcsCircuit

end
