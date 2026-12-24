module

public import Pi2.Circuit.Rounds
public import Common.Lanes
public import Spec.Bytes

/-!
# Keccak-256's sponge, bit by bit

Spec's Keccak-256 (`Spec.keccakStateWith` at Keccak-f[1600], `LeanVM.Protocol.KeccakHash.absorbWith`) block by block
(`spongeAfter`: the state after each block, `keccakStateWith_eq`), and each block's input bit by bit: the state before
XOR the padded message's bit (`padBit`, pad10*1 with `0x01 … 0x80` as `crates/leanvm/rec/src/circuit/keccak.rs`'s
`bit_of` writes it) in the rate (`sbit_absorbInput`, `msgBit_blockOf`). A byte string's bit `i` is bit `i mod 8` of
byte `i / 8` (`msgBit`), as the circuit's messages hold them.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM LeanVM.RpmVcv LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.KeccakGkr

/-- Bit `i` of a byte string: bit `i mod 8` of byte `i / 8` (zero past its end). -/
def msgBit (data : Spec.Bytes) (i : Nat) : Bool := (data.getD (i / 8) 0).toNat.testBit (i % 8)

/-- Keccak-256's padded message, bit `i`: the message's, then `0x01`'s bit after it and `0x80`'s at the end of the
last block (`Sponge::absorb`'s `bit_of`). -/
def padBit (data : Spec.Bytes) (i : Nat) : Bool :=
  if i < 8 * data.length then msgBit data i
  else decide (i = 8 * data.length) || decide (i = 1088 * (data.length / 136 + 1) - 1)

/-- Block `b` of the padded message: a whole block, or the padded last one. -/
def blockOf (data : Spec.Bytes) (b : Nat) : Spec.Bytes :=
  if 136 * (b + 1) ≤ data.length then (data.drop (136 * b)).take 136 else padBlock (data.drop (136 * b))

/-- A block XORed into a state's rate (`absorbBlockWith`'s input). -/
def absorbInput (s : KeccakState) (block : Spec.Bytes) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val < 17 then Keccak.lane s i ^^^ littleEndianLane block i else Keccak.lane s i

/-- The zero state. -/
def zeroState : KeccakState := Vector.replicate 25 0

/-- **The sponge's state after block `b`**. -/
def spongeAfter (data : Spec.Bytes) : Nat → KeccakState
  | 0 => keccakF1600 (absorbInput zeroState (blockOf data 0))
  | b + 1 => keccakF1600 (absorbInput (spongeAfter data b) (blockOf data (b + 1)))

/-- The sponge's state before block `b`. -/
def spongeBefore (data : Spec.Bytes) : Nat → KeccakState
  | 0 => zeroState
  | b + 1 => spongeAfter data b

/-- The state after block `b` is Keccak-f of the state before with block `b` absorbed. -/
theorem spongeAfter_eq (data : Spec.Bytes) (b : Nat) :
    spongeAfter data b = keccakF1600 (absorbInput (spongeBefore data b) (blockOf data b)) := by
  cases b <;> rfl

/-! ## Spec's sponge is `spongeAfter` -/

theorem absorbWith_from (data : Spec.Bytes) :
    ∀ k b, k + b = data.length / 136 →
      Id.run (absorbWith Spec.keccakPerm k (spongeBefore data b) (data.drop (136 * b))) =
        spongeAfter data (data.length / 136) := by
  intro k
  induction k with
  | zero =>
    intro b hkb
    have hb : b = data.length / 136 := by omega
    subst hb
    rw [spongeAfter_eq]
    have hblk : blockOf data (data.length / 136) = padBlock (data.drop (136 * (data.length / 136))) := by
      unfold blockOf
      rw [ite_eq_right (by omega)]
    rw [hblk]
    rfl
  | succ k ih =>
    intro b hkb
    have e : (data.drop (136 * b)).drop 136 = data.drop (136 * (b + 1)) := by
      rw [List.drop_drop]; exact congrArg (List.drop · data) (by omega)
    have hblk : blockOf data b = (data.drop (136 * b)).take 136 := by
      unfold blockOf
      rw [ite_eq_left (by omega)]
    have step : Id.run (absorbWith Spec.keccakPerm (k + 1) (spongeBefore data b) (data.drop (136 * b))) =
        Id.run (absorbWith Spec.keccakPerm k (spongeBefore data (b + 1)) (data.drop (136 * (b + 1)))) := by
      rw [← e]
      show Id.run (absorbWith Spec.keccakPerm k (keccakF1600 (absorbInput (spongeBefore data b)
        ((data.drop (136 * b)).take 136))) ((data.drop (136 * b)).drop rate)) = _
      rw [← hblk, ← spongeAfter_eq]
      rfl
    rw [step]
    exact ih (b + 1) (by omega)

/-- **Spec's Keccak-256 sponge is `spongeAfter` at the last block.** -/
theorem keccakStateWith_eq (data : Spec.Bytes) :
    Id.run (Spec.keccakStateWith Spec.keccakPerm data) = spongeAfter data (data.length / 136) := by
  have := absorbWith_from data (data.length / 136) 0 (by omega)
  rw [Nat.mul_zero, List.drop_zero] at this
  exact this

/-! ## Bits -/

/-- Bit `t` of byte `k` of a lane's little-endian bytes is the lane's bit `8k + t`. -/
theorem wordBytes_bit (w : UInt64) {k t : Nat} (hk : k < 8) (ht : t < 8) :
    ((wordBytes w).getD k 0).toNat.testBit t = w.toBitVec.getLsbD (8 * k + t) := by
  have h8 : ((8 * k).toUInt64).toNat = 8 * k := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  rw [wordBytes_getD w k hk, ← BitVec.testBit_toNat, UInt64.toNat_toBitVec, UInt64.toNat_toUInt8,
    UInt64.toNat_shiftRight, h8, Nat.mod_eq_of_lt (by omega : 8 * k < 64), Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, decide_eq_true (by omega : t < 8), Bool.true_and]

/-- A little-endian lane's bit `z` is its bytes' bit. -/
theorem leLane_bit (bs : Spec.Bytes) (i : Nat) {z : Nat} (hz : z < 64) :
    (littleEndianLane bs i).toBitVec.getLsbD z = msgBit bs (64 * i + z) := by
  have e := wordBytes_bit (littleEndianLane bs i) (k := z / 8) (t := z % 8) (by omega) (by omega)
  rw [show 8 * (z / 8) + z % 8 = z by omega, wordBytes_leLane_getD _ _ _ (by omega)] at e
  rw [← e]
  unfold msgBit
  rw [show (64 * i + z) / 8 = 8 * i + z / 8 by omega, show (64 * i + z) % 8 = z % 8 by omega]

theorem lane_ofFn (f : Fin 25 → UInt64) {i : Nat} (hi : i < 25) : Keccak.lane (Vector.ofFn f) i = f ⟨i, hi⟩ := by
  simp [Keccak.lane, Array.getD, hi]

/-- **A block's input, bit by bit**: the state's bit, XOR the block's in the rate. -/
theorem sbit_absorbInput (s : KeccakState) (block : Spec.Bytes) {l z : Nat} (hl : l < 25) (hz : z < 64) :
    sbit (absorbInput s block) (64 * l + z) = (sbit s (64 * l + z) ^^ (decide (l < 17) && msgBit block (64 * l + z))) := by
  rw [sbit_lane _ _ hz, sbit_lane _ _ hz]
  unfold absorbInput
  rw [lane_ofFn _ hl]
  by_cases h : l < 17
  · simp only [h, ↓reduceIte, UInt64.toBitVec_xor, BitVec.getLsbD_xor, leLane_bit _ _ hz, decide_true,
      Bool.true_and]
  · simp only [h, ↓reduceIte, decide_false, Bool.false_and, Bool.xor_false]

theorem getD_take_drop (d : Spec.Bytes) (a q : Nat) (hq : q < 136) :
    ((d.drop a).take 136).getD q 0 = d.getD (a + q) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hq, ↓reduceIte, List.getElem?_drop]

theorem getD_drop (d : Spec.Bytes) (a q : Nat) : (d.drop a).getD q 0 = d.getD (a + q) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Byte `q` of the padded last block of `0` to `135` bytes. -/
theorem padBlock_getD (rest : Spec.Bytes) (hr : rest.length < 136) (q : Nat) (hq : q < 136) :
    (padBlock rest).getD q 0 = if q < rest.length then rest.getD q 0
      else (if q = rest.length then (1 : UInt8) else 0) ^^^ (if q = 135 then (0x80 : UInt8) else 0) := by
  simp only [padBlock, rate, padFirst, padLast, List.getD_eq_getElem?_getD, List.getElem?_modify,
    List.getElem?_append, List.getElem?_replicate]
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

/-- Bit `t` of byte `q` of the padded last block. -/
theorem padBlock_bit (rest : Spec.Bytes) (hr : rest.length < 136) (q t : Nat) (hq : q < 136) (ht : t < 8) :
    ((padBlock rest).getD q 0).toNat.testBit t = if q < rest.length then (rest.getD q 0).toNat.testBit t
      else ((decide (q = rest.length) && decide (t = 0)) || (decide (q = 135) && decide (t = 7))) := by
  rw [padBlock_getD rest hr q hq]
  generalize rest.length = r at hr ⊢
  by_cases hqr : q < r
  · rw [ite_eq_left hqr, ite_eq_left hqr]
  · rw [ite_eq_right hqr, ite_eq_right hqr]
    by_cases h1 : q = r <;> by_cases h2 : q = 135
    · rw [ite_eq_left h1, ite_eq_left h2, decide_eq_true h1, decide_eq_true h2]
      interval_cases t <;> decide
    · rw [ite_eq_left h1, ite_eq_right h2, decide_eq_true h1, decide_eq_false h2]
      interval_cases t <;> decide
    · rw [ite_eq_right h1, ite_eq_left h2, decide_eq_false h1, decide_eq_true h2]
      interval_cases t <;> decide
    · rw [ite_eq_right h1, ite_eq_right h2, decide_eq_false h1, decide_eq_false h2]
      interval_cases t <;> decide

/-- **Block `b`'s bits are the padded message's.** -/
theorem msgBit_blockOf (data : Spec.Bytes) {b i : Nat} (hb : b ≤ data.length / 136) (hi : i < 1088) :
    msgBit (blockOf data b) i = padBit data (1088 * b + i) := by
  unfold blockOf msgBit padBit
  split
  · rename_i hwhole
    rw [getD_take_drop _ _ _ (by omega), ite_eq_left (by omega)]
    unfold msgBit
    rw [show (1088 * b + i) / 8 = 136 * b + i / 8 by omega, show (1088 * b + i) % 8 = i % 8 by omega]
  · rename_i hlast
    have hb' : b = data.length / 136 := by omega
    subst hb'
    have hlen : (data.drop (136 * (data.length / 136))).length = data.length - 136 * (data.length / 136) :=
      List.length_drop
    have hr : (data.drop (136 * (data.length / 136))).length < 136 := by omega
    rw [padBlock_bit _ hr _ _ (by omega) (Nat.mod_lt _ (by decide)), hlen]
    by_cases hqr : i / 8 < data.length - 136 * (data.length / 136)
    · rw [ite_eq_left hqr, ite_eq_left (by omega), getD_drop]
      unfold msgBit
      rw [show (1088 * (data.length / 136) + i) / 8 = 136 * (data.length / 136) + i / 8 by omega,
        show (1088 * (data.length / 136) + i) % 8 = i % 8 by omega]
    · rw [ite_eq_right hqr, ite_eq_right (by omega)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega

/-- The zero state's bits. -/
theorem sbit_zeroState (j : Nat) : sbit zeroState j = false := by
  unfold sbit zeroState Keccak.lane
  by_cases h : j / 64 < 25
  · simp [Array.getD, h]
  · simp [Array.getD, h]

/-! ## Bytes of a state's rate -/

/-- Bit `i` of a state's rate bytes (`Spec.rateBytes`, `i < 1088`) is the state's bit. -/
theorem msgBit_rateBytes (s : KeccakState) {i : Nat} (hi : i < 1088) :
    msgBit (Spec.rateBytes s) i = sbit s i := by
  unfold msgBit Spec.rateBytes
  have hlen : ∀ j, (wordBytes (Keccak.lane s j)).length = 8 := fun _ ↦ rfl
  have hget : (((List.range 17).flatMap fun j ↦ wordBytes (Keccak.lane s j)).getD (i / 8) 0) =
      (wordBytes (Keccak.lane s (i / 64))).getD (i / 8 % 8) 0 := by
    have key : ∀ (n q : Nat), q < 8 * n → (((List.range n).flatMap fun j ↦ wordBytes (Keccak.lane s j)).getD q 0) =
        (wordBytes (Keccak.lane s (q / 8))).getD (q % 8) 0 := by
      intro n
      induction n with
      | zero => intro q hq; omega
      | succ n ih =>
        intro q hq
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hl : ((List.range n).flatMap fun j ↦ wordBytes (Keccak.lane s j)).length = 8 * n := by
          rw [List.length_flatMap]
          simp only [hlen, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
          ring
        by_cases hq' : q < 8 * n
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD,
            ih q hq']
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, ← List.getD_eq_getElem?_getD,
            show q / 8 = n by omega, show q - 8 * n = q % 8 by omega]
    rw [key 17 (i / 8) (by omega), show i / 8 / 8 = i / 64 by omega]
  rw [hget, wordBytes_bit _ (by omega) (by omega), sbit_eq, show 8 * (i / 8 % 8) + i % 8 = i % 64 by omega]

end Pi2.Circuit

end

/-- info: 'Pi2.Circuit.keccakStateWith_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.keccakStateWith_eq

/-- info: 'Pi2.Circuit.sbit_absorbInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.sbit_absorbInput

/-- info: 'Pi2.Circuit.msgBit_blockOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.msgBit_blockOf
