-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Circ.Defs
public import Base.Keccak.Sponge

@[expose] public section

/-!
# SHAKE256 of a one-block message, bit by bit

`shake320_bits`: bit `k < 320` of SHAKE256-320 (`Spec.LeanPcs.shake256_320With` at Keccak-f[1600], its digest's
`40` bytes) of a message of `L ≤ 135` bytes is bit `k` of Keccak-f[1600] on `ShakeBits.init L` of the message's bits:
one block, the message, `0x1F` at byte `L`, zeros, `0x80` XORed into byte `135` (`padBit_shake`), the digest the
first five lanes, little-endian (`Base.Keccak.bitOf_digestBytes`). `h40 tag x` is SHAKE256-320 of `tag32 tag ‖ x`
(`h40_eq_S320`). `shakeRate_bits`: likewise bit `k < 1088` of the rate after the one permutation
(`Spec.Chain.spongeStateWith` at `0x1F`, as `x`'s hash `Spec.Membership.xhWith` reads it).
-/

namespace Spec.Frame

/-- `tag32 tag` has `32` bytes. -/
theorem tag32_length (tag : Bytes) : (tag32 tag).length = 32 := by
  simp only [tag32, tagBytes, List.length_append, List.length_take, List.length_replicate]
  omega

end Spec.Frame

namespace Spec.Membership

open LeanVM.Parameters

/-- The sponge with SHAKE256's domain byte `0x1F` is SHAKE256's (`Spec.LeanPcs.shakeAbsorbWith`). -/
theorem spongeAbsorbWith_shake {m : Type → Type} [Monad m]
    (π : LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState) :
    ∀ (n : Nat) (s : LeanVM.Semantics.KeccakState) (d : Bytes),
      Chain.spongeAbsorbWith π 0x1F n s d = Spec.LeanPcs.shakeAbsorbWith π n s d
  | 0, _, _ => rfl
  | n + 1, s, d => by
    rw [Chain.spongeAbsorbWith, Spec.LeanPcs.shakeAbsorbWith]
    congr 1
    funext st
    exact spongeAbsorbWith_shake π n st _

/-- **The leaf is `h40("membership-x", x)`**: the first 40 bytes of SHAKE256 of the same input. -/
theorem leafOf_eq (x : Bytes) : leafOf x = Frame.h40 xTag x := by
  have h : ∀ S : LeanVM.Semantics.KeccakState, ((rateBytes S).take xhBytes).take 40 =
      Spec.LeanPcs.digestBytes (Spec.LeanPcs.digest320Of S) := by
    intro S
    simp [rateBytes, xhBytes, Spec.LeanPcs.digestBytes, List.range_succ, LeanVM.Protocol.KeccakHash.wordBytes]
  show ((rateBytes (Id.run (Chain.spongeStateWith keccakPerm 0x1F (Frame.tag32 xTag ++ x)))).take xhBytes).take 40 =
    Spec.LeanPcs.digestBytes (Spec.LeanPcs.digest320Of
      (Id.run (Spec.LeanPcs.shakeStateWith keccakPerm (Frame.tag32 xTag ++ x))))
  rw [h, Chain.spongeStateWith, Spec.LeanPcs.shakeStateWith, spongeAbsorbWith_shake]

end Spec.Membership

namespace Membership.F0.PcsCircuit

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState keccakF1600)
open Base.Keccak

-- Bit `q` of a byte string: `Spec.bitOf`.
export Spec (bitOf)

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

theorem shake_eq (data : List UInt8) (h : data.length < 136) :
    Id.run (Spec.LeanPcs.shake256_320With Spec.keccakPerm data) =
      Spec.LeanPcs.digest320Of
        (keccakF1600 (absorbInput (Vector.replicate 25 0) (Spec.LeanPcs.shakePadBlock data))) := by
  have h0 : data.length / rate = 0 := Nat.div_eq_of_lt (by simpa [rate] using h)
  simp only [Spec.LeanPcs.shake256_320With_eq, Spec.LeanPcs.shakeStateWith, h0]
  rfl

/-- The state SHAKE256-320 of an `L`-byte message (`L ≤ 135`) starts Keccak-f[1600] from, as bits: the message's
`8 L` bits, low bit first, then the padding, bits `8L … 8L + 4` (`0x1F` at byte `L`) and bit `1087` (`0x80` at
byte `135`); the circuit's `shake320` state. -/
def ShakeBits.init (L : Nat) (m : Nat → Bool) : Bits := fun i z =>
  if 64 * i + z < 8 * L then m (64 * i + z) else if 64 * i + z < 8 * L + 5 then true
  else if 64 * i + z = 64 * 16 + 63 then true else false

/-- **Bit `j` of SHAKE256's padded block** of an `L`-byte message (`L ≤ 135`): the message's, then `0x1F` at byte
`L` (bits `8L … 8L + 4`) and `0x80` at byte `135` (bit `1087`). -/
theorem padBit_shake (data : List UInt8) (h : data.length ≤ 135) {j : Nat} (hj : j < 1088) :
    bitOf (Spec.LeanPcs.shakePadBlock data) j =
      (if j < 8 * data.length then bitOf data j
      else if j < 8 * data.length + 5 then true
      else if j = 64 * 16 + 63 then true else false) := by
  have h1F : (0x1F : UInt8).toNat.testBit (j % 8) = decide (j % 8 < 5) := by
    have := Nat.mod_lt j (show 8 > 0 by decide)
    generalize j % 8 = t at this ⊢
    interval_cases t <;> decide
  show ((padBlockWith 0x1F data).getD (j / 8) 0).toNat.testBit (j % 8) = _
  rw [padBlock_bit 0x1F (by decide) data (by omega) _ _ (by omega) (Nat.mod_lt _ (by decide)), h1F]
  by_cases hl : j < 8 * data.length
  · rw [ite_eq_left (show j / 8 < data.length by omega), ite_eq_left hl]
    rfl
  rw [ite_eq_right (show ¬ j / 8 < data.length by omega), ite_eq_right hl]
  by_cases a : j < 8 * data.length + 5
  · rw [ite_eq_left a]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [ite_eq_right a]
  by_cases b : j = 64 * 16 + 63
  · rw [ite_eq_left b]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [ite_eq_right b]
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem absorb_bits (data : List UInt8) (h : data.length ≤ 135) :
    BitsEq (laneBits (absorbInput (Vector.replicate 25 0) (Spec.LeanPcs.shakePadBlock data)))
      (ShakeBits.init data.length (bitOf data)) := by
  intro i hi z hz
  simp only [laneBits, absorbInput, LeanVM.Semantics.Keccak.lane]
  simp only [Vector.toArray_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi, dite_true,
    Option.getD_some, Vector.toArray_replicate, Array.getElem?_replicate, ite_true, UInt64.zero_xor]
  unfold ShakeBits.init
  by_cases h17 : i < 17
  · rw [ite_eq_left h17, leLane_bit _ _ hz, padBit_shake data h (by omega)]
  · rw [ite_eq_right h17]
    have e1 : ¬ 64 * i + z < 8 * data.length := by omega
    have e2 : ¬ 64 * i + z < 8 * data.length + 5 := by omega
    have e3 : ¬ 64 * i + z = 64 * 16 + 63 := by omega
    rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right e3]
    simp

/-- SHAKE256-320 of an `L`-byte message, as bits: bit `k` of the digest. -/
def ShakeBits.hash (L : Nat) (m : Nat → Bool) (k : Nat) : Bool :=
  KeccakBits.keccakF (ShakeBits.init L m) (k / 64) (k % 64)

/-- **SHAKE256-320 of a one-block message, bit by bit.** -/
theorem shake320_bits (data : List UInt8) (h : data.length ≤ 135) (k : Nat) (hk : k < 320) :
    bitOf (S320 data) k = ShakeBits.hash data.length (bitOf data) k := by
  have hS := keccakF_bits (absorbInput (Vector.replicate 25 0) (Spec.LeanPcs.shakePadBlock data)) (k / 64)
    (by omega) (k % 64) (mod64_lt k)
  have hI := foldl_round_congr keccakRC (absorb_bits data h) (k / 64) (by omega) (k % 64) (mod64_lt k)
  simp only [ShakeBits.hash, KeccakBits.keccakF] at hS ⊢
  rw [← hI, ← hS]
  unfold S320
  rw [shake_eq data (by omega)]
  exact bitOf_digestBytes _ hk

/-- Bit `p < 1088` of a state's rate bytes is bit `p % 64` of lane `p / 64`. -/
theorem bitOf_rateBytes (s : KeccakState) {p : Nat} (hp : p < 1088) :
    bitOf (Spec.rateBytes s) p = laneBits s (p / 64) (p % 64) := by
  unfold Spec.rateBytes Spec.bitOf laneBits
  rw [flatMap_chunk_getD _ (fun _ ↦ rfl) 17 _ (by omega), wordBytes_bit _ (by omega) (Nat.mod_lt _ (by decide)),
    show p / 8 / 8 = p / 64 by omega, show 8 * (p / 8 % 8) + p % 8 = p % 64 by omega]

/-- **SHAKE256 of a one-block message, its rate bit by bit**: bit `k < 1088` of the rate after the permutation. -/
theorem shakeRate_bits (data : List UInt8) (h : data.length ≤ 135) (k : Nat) (hk : k < 1088) :
    bitOf (Spec.rateBytes (Id.run (Spec.Chain.spongeStateWith Spec.keccakPerm 0x1F data))) k =
      ShakeBits.hash data.length (bitOf data) k := by
  have h0 : data.length / rate = 0 := Nat.div_eq_of_lt (by simp [rate]; omega)
  have e : Id.run (Spec.Chain.spongeStateWith Spec.keccakPerm 0x1F data) =
      keccakF1600 (absorbInput (Vector.replicate 25 0) (Spec.LeanPcs.shakePadBlock data)) := by
    simp only [Spec.Chain.spongeStateWith, Spec.Membership.spongeAbsorbWith_shake, h0]
    rfl
  have hS := keccakF_bits (absorbInput (Vector.replicate 25 0) (Spec.LeanPcs.shakePadBlock data)) (k / 64)
    (by omega) (k % 64) (mod64_lt k)
  have hI := foldl_round_congr keccakRC (absorb_bits data h) (k / 64) (by omega) (k % 64) (mod64_lt k)
  simp only [ShakeBits.hash, KeccakBits.keccakF] at hS ⊢
  rw [← hI, ← hS, e]
  exact bitOf_rateBytes _ hk

end Membership.F0.PcsCircuit

end
