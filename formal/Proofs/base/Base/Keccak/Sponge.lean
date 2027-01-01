-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Base.Keccak.Bits
public import Spec.Bytes
public import LeanPcs.Protocol.Rpm.Lanes
public import Mathlib.Tactic.Ring

/-!
# A sponge's bytes, bit by bit

The state a sponge calls its permutation at (`absorbInput`), and a byte string's bits (`Spec.bitOf`): a block's lanes
(`leLane_bit`), a padded last block's (`padBlock_bit`), a SHAKE256-320 digest's (`bitOf_digestBytes`), which the
membership circuit's and π2's sponges read.
-/

@[expose] public section

namespace Base.Keccak

open LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState)

/-- **The state a sponge calls its permutation at** to absorb a block (`absorbBlockWith`'s input): the block's lanes
XORed into the rate. -/
def absorbInput (s : KeccakState) (block : List UInt8) : KeccakState :=
  Vector.ofFn fun i ↦
    if i.val < 17 then LeanVM.Semantics.Keccak.lane s i ^^^ littleEndianLane block i
    else LeanVM.Semantics.Keccak.lane s i

/-- Bit `j` of a byte `x ^^^ y`. -/
theorem testBit_xor8 (x y : UInt8) (j : Nat) :
    (x ^^^ y).toNat.testBit j = (x.toNat.testBit j ^^ y.toNat.testBit j) := by
  rw [UInt8.toNat_xor, Nat.testBit_xor]

/-- Bit `j < 8` of `0x80`. -/
theorem testBit_x80 {j : Nat} (hj : j < 8) : (0x80 : UInt8).toNat.testBit j = decide (j = 7) := by
  interval_cases j <;> decide

/-- Byte `q` of concatenated 8-byte chunks is byte `q % 8` of chunk `q / 8`. -/
theorem flatMap_chunk_getD (f : Nat → List UInt8) (hf : ∀ l, (f l).length = 8) :
    ∀ (n q : Nat), q < 8 * n → ((List.range n).flatMap f).getD q 0 = (f (q / 8)).getD (q % 8) 0 := by
  intro n
  induction n with
  | zero => intro q hq; omega
  | succ n ih =>
    intro q hq
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hl : ((List.range n).flatMap f).length = 8 * n := by
      rw [List.length_flatMap]; simp [hf]; ring
    by_cases h : q < 8 * n
    · rw [List.getD_append _ _ _ _ (by omega), ih q h]
    · rw [List.getD_append_right _ _ _ _ (by omega), hl, show q / 8 = n by omega, show q - 8 * n = q % 8 by omega]

/-- Bit `i` of a concatenation. -/
theorem bitOf_append (A B : List UInt8) (i : Nat) :
    Spec.bitOf (A ++ B) i = if i < 8 * A.length then Spec.bitOf A i else Spec.bitOf B (i - 8 * A.length) := by
  unfold Spec.bitOf
  split
  · rw [List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega), show i / 8 - A.length = (i - 8 * A.length) / 8 by omega,
      show i % 8 = (i - 8 * A.length) % 8 by omega]

/-- **A little-endian lane's bit `z`** is its bytes' bit `64 i + z`. -/
theorem leLane_bit (bs : List UInt8) (i : Nat) {z : Nat} (hz : z < 64) :
    (littleEndianLane bs i).toBitVec.getLsbD z = Spec.bitOf bs (64 * i + z) := by
  have e := wordBytes_bit (littleEndianLane bs i) (k := z / 8) (t := z % 8) (by omega) (by omega)
  rw [show 8 * (z / 8) + z % 8 = z by omega,
    LeanVM.RpmVcv.wordBytes_leLane_getD _ _ _ (by omega)] at e
  rw [← e]
  unfold Spec.bitOf
  rw [show (64 * i + z) / 8 = 8 * i + z / 8 by omega, show (64 * i + z) % 8 = z % 8 by omega]

/-- Byte `q` of the padded last block of `0` to `135` bytes, its suffix byte `t`. -/
theorem padBlock_getD (t : UInt8) (rest : List UInt8) (hr : rest.length < 136) (q : Nat) (hq : q < 136) :
    (padBlockWith t rest).getD q 0 = if q < rest.length then rest.getD q 0
      else (if q = rest.length then t else 0) ^^^ (if q = 135 then (0x80 : UInt8) else 0) := by
  simp only [padBlockWith, rate, padLast, List.getD_eq_getElem?_getD,
    List.getElem?_modify, List.getElem?_append, List.getElem?_replicate]
  generalize rest.length = r at hr ⊢
  by_cases hqr : q < r
  · have h1 : ¬ r = q := by omega
    have h2 : ¬ 135 = q := by omega
    simp [hqr, h1, h2]
  · have hq2 : q - r < 136 - r := by omega
    simp only [hqr, hq2, ite_false, ite_true]
    by_cases h1 : q = r <;> by_cases h2 : q = 135
    · subst h1; subst h2
      simp
    · subst h1
      simp [h2, Ne.symm h2]
    · subst h2
      simp [h1, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- **Bit `t` of byte `q` of the padded last block**, the suffix byte's top bit clear. -/
theorem padBlock_bit (s : UInt8) (hs : s.toNat < 128) (rest : List UInt8) (hr : rest.length < 136) (q t : Nat)
    (hq : q < 136) (ht : t < 8) :
    ((padBlockWith s rest).getD q 0).toNat.testBit t =
      if q < rest.length then (rest.getD q 0).toNat.testBit t
      else ((decide (q = rest.length) && s.toNat.testBit t) || (decide (q = 135) && decide (t = 7))) := by
  rw [padBlock_getD s rest hr q hq]
  generalize rest.length = r at hr ⊢
  have hs7 : s.toNat.testBit 7 = false := Nat.testBit_lt_two_pow (by omega)
  by_cases hqr : q < r
  · rw [ite_eq_left hqr, ite_eq_left hqr]
  · rw [ite_eq_right hqr, ite_eq_right hqr, testBit_xor8]
    by_cases h1 : q = r <;> by_cases h2 : q = 135
    · rw [ite_eq_left h1, ite_eq_left h2, decide_eq_true h1, decide_eq_true h2, testBit_x80 ht]
      by_cases h7 : t = 7
      · subst h7; rw [hs7]; rfl
      · simp [h7]
    · rw [ite_eq_left h1, ite_eq_right h2, decide_eq_true h1, decide_eq_false h2]
      simp
    · rw [ite_eq_right h1, ite_eq_left h2, decide_eq_false h1, decide_eq_true h2, testBit_x80 ht]
      simp
    · rw [ite_eq_right h1, ite_eq_right h2, decide_eq_false h1, decide_eq_false h2]
      simp

/-- **SHAKE256-320's digest, bit by bit**: bit `p < 320` of a state's digest bytes is the state's. -/
theorem bitOf_digestBytes (s : KeccakState) {p : Nat} (hp : p < 320) :
    Spec.bitOf (Spec.LeanPcs.digestBytes (Spec.LeanPcs.digest320Of s)) p = laneBits s (p / 64) (p % 64) := by
  have e : Spec.LeanPcs.digestBytes (Spec.LeanPcs.digest320Of s) =
      (List.range 5).flatMap fun i ↦ wordBytes (LeanVM.Semantics.Keccak.lane s i) := rfl
  rw [e]
  unfold Spec.bitOf laneBits
  rw [flatMap_chunk_getD _ (fun _ ↦ rfl) 5 _ (by omega), wordBytes_bit _ (by omega) (Nat.mod_lt _ (by decide)),
    show p / 8 / 8 = p / 64 by omega, show 8 * (p / 8 % 8) + p % 8 = p % 64 by omega]

end Base.Keccak

end
