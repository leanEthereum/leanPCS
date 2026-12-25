module

public import Pi2.Circuit.Rounds
public import LeanPcs.Protocol.Rpm.Lanes
public import LeanPcs.RpmCalls
public import Spec.Bytes
public import Base.Keccak.Bits
public import Pi2.Eval.Circuit.SpongeMath

/-!
# The Keccak sponges, bit by bit

Spec's sponges at Keccak-f[1600] with a suffix byte `t` (`LeanPcs.Protocol.Rpm.absorbSuffixWith`: Keccak-256's
`Spec.keccakStateWith` at `0x01`, `keccakStateWith_eq`; the transcript chain's SHAKE256, `Spec.LeanPcs.shakeStateWith`,
at `0x1F`, `shakeStateWith_eq`) block by block (`spongeAfter`: the state after each block), and each block's input bit
by bit: the state before XOR the padded message's bit (`padBit`, pad10*1 with `t … 0x80` as
`crates/leanvm/rec/src/circuit/keccak.rs`'s `bit_of` writes it) in the rate (`sbit_absorbInput`, `msgBit_blockOf`).
A byte string's bit `i` is bit `i mod 8` of byte `i / 8` (`msgBit`), as the circuit's messages hold them.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanPcs Spec.Keccak LeanPcs.Protocol.Rpm Spec.LeanIsa LeanPcs.Protocol LeanPcs.Protocol.KeccakGkr

/-- The sponge's padded message, its suffix byte `t`, bit `i`: the message's, then `t`'s bits after it and `0x80`'s
at the end of the last block (`Sponge::absorb`'s `bit_of`). -/
def padBit (t : UInt8) (data : Spec.Bytes) (i : Nat) : Bool :=
  if i < 8 * data.length then msgBit data i
  else (decide (i < 8 * data.length + 8) && t.toNat.testBit (i - 8 * data.length)) ||
    decide (i = 1088 * (data.length / 136 + 1) - 1)

/-- Block `b` of the padded message: a whole block, or the padded last one. -/
def blockOf (t : UInt8) (data : Spec.Bytes) (b : Nat) : Spec.Bytes :=
  if 136 * (b + 1) ≤ data.length then (data.drop (136 * b)).take 136 else padBlockWith t (data.drop (136 * b))

/-- A block XORed into a state's rate (`absorbBlockWith`'s input). -/
def absorbInput (s : KeccakState) (block : Spec.Bytes) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val < 17 then F1600.lane s i ^^^ littleEndianLane block i else F1600.lane s i

/-- The zero state. -/
def zeroState : KeccakState := Vector.replicate 25 0

/-- **The sponge's state after block `b`**. -/
def spongeAfter (t : UInt8) (data : Spec.Bytes) : Nat → KeccakState
  | 0 => keccakF1600 (absorbInput zeroState (blockOf t data 0))
  | b + 1 => keccakF1600 (absorbInput (spongeAfter t data b) (blockOf t data (b + 1)))

/-- The sponge's state before block `b`. -/
def spongeBefore (t : UInt8) (data : Spec.Bytes) : Nat → KeccakState
  | 0 => zeroState
  | b + 1 => spongeAfter t data b

/-- The state after block `b` is Keccak-f of the state before with block `b` absorbed. -/
theorem spongeAfter_eq (t : UInt8) (data : Spec.Bytes) (b : Nat) :
    spongeAfter t data b = keccakF1600 (absorbInput (spongeBefore t data b) (blockOf t data b)) := by
  cases b <;> rfl

/-! ## Spec's sponges are `spongeAfter` -/

theorem absorbSuffixWith_from (t : UInt8) (data : Spec.Bytes) :
    ∀ k b, k + b = data.length / 136 →
      Id.run (absorbSuffixWith t Spec.keccakPerm k (spongeBefore t data b) (data.drop (136 * b))) =
        spongeAfter t data (data.length / 136) := by
  intro k
  induction k with
  | zero =>
    intro b hkb
    have hb : b = data.length / 136 := by omega
    subst hb
    rw [spongeAfter_eq]
    have hblk : blockOf t data (data.length / 136) =
        padBlockWith t (data.drop (136 * (data.length / 136))) := by
      unfold blockOf
      rw [ite_eq_right (by omega)]
    rw [hblk]
    rfl
  | succ k ih =>
    intro b hkb
    have e : (data.drop (136 * b)).drop 136 = data.drop (136 * (b + 1)) := by
      rw [List.drop_drop]; exact congrArg (List.drop · data) (by omega)
    have hblk : blockOf t data b = (data.drop (136 * b)).take 136 := by
      unfold blockOf
      rw [ite_eq_left (by omega)]
    have step : Id.run (absorbSuffixWith t Spec.keccakPerm (k + 1) (spongeBefore t data b)
          (data.drop (136 * b))) =
        Id.run (absorbSuffixWith t Spec.keccakPerm k (spongeBefore t data (b + 1))
          (data.drop (136 * (b + 1)))) := by
      rw [← e]
      show Id.run (absorbSuffixWith t Spec.keccakPerm k (keccakF1600 (absorbInput (spongeBefore t data b)
        ((data.drop (136 * b)).take 136))) ((data.drop (136 * b)).drop rate)) = _
      rw [← hblk, ← spongeAfter_eq]
      rfl
    rw [step]
    exact ih (b + 1) (by omega)

/-- The sponge with suffix byte `t` is `spongeAfter` at the last block. -/
theorem absorbSuffixWith_eq (t : UInt8) (data : Spec.Bytes) :
    Id.run (absorbSuffixWith t Spec.keccakPerm (data.length / 136) (Vector.replicate 25 0) data) =
      spongeAfter t data (data.length / 136) := by
  have := absorbSuffixWith_from t data (data.length / 136) 0 (by omega)
  rw [Nat.mul_zero, List.drop_zero] at this
  exact this

/-- **Spec's Keccak-256 sponge is `spongeAfter` at `0x01`, at the last block.** -/
theorem keccakStateWith_eq (data : Spec.Bytes) :
    Id.run (Spec.keccakStateWith Spec.keccakPerm data) = spongeAfter padFirst data (data.length / 136) := by
  rw [← absorbSuffixWith_eq]
  exact congrArg Id.run (absorbWith_eq_absorbSuffixWith _ _ _ _)

/-- **Spec's SHAKE256 sponge (the transcript chain's) is `spongeAfter` at `0x1F`, at the last block.** -/
theorem shakeStateWith_eq (data : Spec.Bytes) :
    Id.run (Spec.LeanPcs.shakeStateWith Spec.keccakPerm data) = spongeAfter shakeTag data (data.length / 136) := by
  rw [← absorbSuffixWith_eq]
  exact congrArg Id.run (LeanPcs.shakeAbsorbWith_eq _ _ _ _)

/-! ## Bits -/

/-- A little-endian lane's bit `z` is its bytes' bit. -/
theorem leLane_bit (bs : Spec.Bytes) (i : Nat) {z : Nat} (hz : z < 64) :
    (littleEndianLane bs i).toBitVec.getLsbD z = msgBit bs (64 * i + z) := by
  have e := Base.Keccak.wordBytes_bit (littleEndianLane bs i) (k := z / 8) (t := z % 8) (by omega) (by omega)
  rw [show 8 * (z / 8) + z % 8 = z by omega, wordBytes_leLane_getD _ _ _ (by omega)] at e
  rw [← e]
  unfold msgBit
  rw [show (64 * i + z) / 8 = 8 * i + z / 8 by omega, show (64 * i + z) % 8 = z % 8 by omega]

theorem lane_ofFn (f : Fin 25 → UInt64) {i : Nat} (hi : i < 25) : F1600.lane (Vector.ofFn f) i = f ⟨i, hi⟩ := by
  simp [F1600.lane, Array.getD, hi]

/-- **A block's input, bit by bit**: the state's bit, XOR the block's in the rate. -/
theorem sbit_absorbInput (s : KeccakState) (block : Spec.Bytes) {l z : Nat} (hl : l < 25) (hz : z < 64) :
    sbit (absorbInput s block) (64 * l + z) =
        (sbit s (64 * l + z) ^^ (decide (l < 17) && msgBit block (64 * l + z))) := by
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
theorem padBlock_getD (t : UInt8) (rest : Spec.Bytes) (hr : rest.length < 136) (q : Nat) (hq : q < 136) :
    (padBlockWith t rest).getD q 0 = if q < rest.length then rest.getD q 0
      else (if q = rest.length then t else 0) ^^^ (if q = 135 then (0x80 : UInt8) else 0) := by
  simp only [padBlockWith, rate, padLast, List.getD_eq_getElem?_getD, List.getElem?_modify,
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

/-- Bit `j` of a byte `x ^^^ y`. -/
theorem testBit_xor8 (x y : UInt8) (j : Nat) :
    (x ^^^ y).toNat.testBit j = (x.toNat.testBit j ^^ y.toNat.testBit j) := by
  rw [UInt8.toNat_xor, Nat.testBit_xor]

/-- Bit `j < 8` of `0x80`. -/
theorem testBit_x80 {j : Nat} (hj : j < 8) : (0x80 : UInt8).toNat.testBit j = decide (j = 7) := by
  interval_cases j <;> decide

/-- Bit `t` of byte `q` of the padded last block, the suffix byte's top bit clear. -/
theorem padBlock_bit (s : UInt8) (hs : s.toNat < 128) (rest : Spec.Bytes) (hr : rest.length < 136) (q t : Nat)
    (hq : q < 136) (ht : t < 8) :
    ((padBlockWith s rest).getD q 0).toNat.testBit t = if q < rest.length then (rest.getD q 0).toNat.testBit t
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

/-- **Block `b`'s bits are the padded message's.** -/
theorem msgBit_blockOf (t : UInt8) (ht : t.toNat < 128) (data : Spec.Bytes) {b i : Nat} (hb : b ≤ data.length / 136)
    (hi : i < 1088) : msgBit (blockOf t data b) i = padBit t data (1088 * b + i) := by
  unfold blockOf msgBit padBit
  split
  next hwhole =>
    rw [getD_take_drop _ _ _ (by omega), ite_eq_left (by omega)]
    unfold msgBit
    rw [show (1088 * b + i) / 8 = 136 * b + i / 8 by omega, show (1088 * b + i) % 8 = i % 8 by omega]
  next hlast =>
    have hb' : b = data.length / 136 := by omega
    subst hb'
    have hlen : (data.drop (136 * (data.length / 136))).length = data.length - 136 * (data.length / 136) :=
      List.length_drop
    have hr : (data.drop (136 * (data.length / 136))).length < 136 := by omega
    rw [padBlock_bit t ht _ hr _ _ (by omega) (Nat.mod_lt _ (by decide)), hlen]
    by_cases hqr : i / 8 < data.length - 136 * (data.length / 136)
    · rw [ite_eq_left hqr, ite_eq_left (by omega), getD_drop]
      unfold msgBit
      rw [show (1088 * (data.length / 136) + i) / 8 = 136 * (data.length / 136) + i / 8 by omega,
        show (1088 * (data.length / 136) + i) % 8 = i % 8 by omega]
    · rw [ite_eq_right hqr, ite_eq_right (by omega)]
      have e1 : (decide (1088 * (data.length / 136) + i < 8 * data.length + 8) &&
          t.toNat.testBit (1088 * (data.length / 136) + i - 8 * data.length)) =
          (decide (i / 8 = data.length - 136 * (data.length / 136)) && t.toNat.testBit (i % 8)) := by
        by_cases h1 : i / 8 = data.length - 136 * (data.length / 136)
        · rw [decide_eq_true (by omega : 1088 * (data.length / 136) + i < 8 * data.length + 8), decide_eq_true h1,
            show 1088 * (data.length / 136) + i - 8 * data.length = i % 8 by omega]
        · rw [decide_eq_false (by omega : ¬ (1088 * (data.length / 136) + i < 8 * data.length + 8)),
            decide_eq_false h1, Bool.false_and, Bool.false_and]
      have e2 : decide (1088 * (data.length / 136) + i = 1088 * (data.length / 136 + 1) - 1) =
          (decide (i / 8 = 135) && decide (i % 8 = 7)) := by
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
      rw [e1, e2]

/-- The zero state's bits. -/
theorem sbit_zeroState (j : Nat) : sbit zeroState j = false := by
  unfold sbit zeroState F1600.lane
  by_cases h : j / 64 < 25
  · simp [Array.getD, h]
  · simp [Array.getD, h]

/-! ## Bytes of a state's rate -/

/-- Bit `i` of a state's rate bytes (`Spec.rateBytes`, `i < 1088`) is the state's bit. -/
theorem msgBit_rateBytes (s : KeccakState) {i : Nat} (hi : i < 1088) :
    msgBit (Spec.rateBytes s) i = sbit s i := by
  unfold msgBit Spec.rateBytes
  have hlen : ∀ j, (wordBytes (F1600.lane s j)).length = 8 := fun _ ↦ rfl
  have hget : (((List.range 17).flatMap fun j ↦ wordBytes (F1600.lane s j)).getD (i / 8) 0) =
      (wordBytes (F1600.lane s (i / 64))).getD (i / 8 % 8) 0 := by
    have key : ∀ (n q : Nat), q < 8 * n → (((List.range n).flatMap fun j ↦ wordBytes (F1600.lane s j)).getD q 0) =
        (wordBytes (F1600.lane s (q / 8))).getD (q % 8) 0 := by
      intro n
      induction n with
      | zero => intro q hq; omega
      | succ n ih =>
        intro q hq
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hl : ((List.range n).flatMap fun j ↦ wordBytes (F1600.lane s j)).length = 8 * n := by
          rw [List.length_flatMap]
          simp only [hlen, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
          ring
        by_cases hq' : q < 8 * n
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD,
            ih q hq']
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, ← List.getD_eq_getElem?_getD,
            show q / 8 = n by omega, show q - 8 * n = q % 8 by omega]
    rw [key 17 (i / 8) (by omega), show i / 8 / 8 = i / 64 by omega]
  rw [hget, Base.Keccak.wordBytes_bit _ (by omega) (by omega), sbit_eq, show 8 * (i / 8 % 8) + i % 8 = i % 64 by omega]

end Pi2.Circuit

end
