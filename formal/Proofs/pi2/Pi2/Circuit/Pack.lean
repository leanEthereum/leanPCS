module

public import Pi2.Circuit.SpongeMath
public import Common.KBits
public import Spec.Pi1.Record
public import Spec.Pi2.Compile.Keccak

/-!
# Bits, bytes and words

What the compiler's packings compute (`crates/leanvm/rec/src/circuit/units.rs`, `Packer::pack`: `Σ b x^e` over bits
`b` at distinct exponents `e < 64`) read as `K` words (`sum_bits_eq`), and the byte encodings Spec's π1 reads and
writes: a big-endian word of at most 8 bytes (`Spec.Pi1.beWord`, `beWord_bit`), the circuit's constant bits
(`constantBits_getD`), and an element's 24 bytes (`Spec.Pi1.scalarBytes`, `wordBe_bit`).
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM LeanVM.Parameters Spec.Pi2.Compile

/-! ## Sums of bits -/

/-- `x^e`, a monomial of `K` (`1 << e`). -/
def mono (e : Nat) : K := K.ofLane ((1 : UInt64) <<< e.toUInt64)

theorem mono_bit {e : Nat} (he : e < 64) (j : Nat) : (mono e).toBitVec.getLsbD j = decide (j = e) := by
  unfold mono
  have he' : (e.toUInt64).toNat = e := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  rw [K.toBitVec_ofLane, ← BitVec.testBit_toNat, UInt64.toNat_toBitVec, UInt64.toNat_shiftLeft, he',
    Nat.mod_eq_of_lt he, UInt64.toNat_one, Nat.one_shiftLeft,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) he), Nat.testBit_two_pow]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  exact eq_comm

theorem toBitVec_sum (l : List K) (j : Nat) :
    l.sum.toBitVec.getLsbD j = l.foldr (fun x acc ↦ x.toBitVec.getLsbD j ^^ acc) false := by
  induction l with
  | nil => simp
  | cons x rest ih => rw [List.sum_cons, K.toBitVec_add, BitVec.getLsbD_xor, ih, List.foldr_cons]

/-- **A sum of bits at exponents `0 .. n` is the word of those bits.** -/
theorem sum_bits_bit (f : Nat → Bool) {n : Nat} (hn : n ≤ 64) (j : Nat) :
    (((List.range n).map fun e ↦ mono e * ofBool (f e)).sum).toBitVec.getLsbD j = (decide (j < n) && f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, K.toBitVec_add, BitVec.getLsbD_xor, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    cases hf : f n
    · simp only [ofBool_false, mul_zero, K.toBitVec_zero, BitVec.getLsbD_zero, Bool.xor_false]
      by_cases h : j = n
      · subst h; simp [hf]
      · by_cases h' : j < n
        · simp [h', show j < n + 1 by omega]
        · simp [h', show ¬ j < n + 1 by omega]
    · simp only [ofBool_true, mul_one]
      rw [mono_bit (by omega) j]
      by_cases h : j = n
      · subst h; simp [hf]
      · by_cases h' : j < n
        · simp [h', show j < n + 1 by omega, h]
        · simp [h', show ¬ j < n + 1 by omega, h]

theorem K.eq_of_bits {a b : K} (h : ∀ j < 64, a.toBitVec.getLsbD j = b.toBitVec.getLsbD j) : a = b :=
  K.ext (BitVec.eq_of_getLsbD_eq fun j hj ↦ h j hj)

/-- **A sum of bits is the word with those bits.** -/
theorem sum_bits_eq (f : Nat → Bool) {n : Nat} (hn : n ≤ 64) (x : K)
    (hx : ∀ j < 64, x.toBitVec.getLsbD j = (decide (j < n) && f j)) :
    ((List.range n).map fun e ↦ mono e * ofBool (f e)).sum = x :=
  K.eq_of_bits fun j hj ↦ by rw [sum_bits_bit f hn j, hx j hj]

/-! ## Bytes -/

/-- Bit `t` of byte `q`. -/
def byteBit (B : Spec.Bytes) (q t : Nat) : Bool := (B.getD q 0).toNat.testBit t

theorem msgBit_eq_byteBit (B : Spec.Bytes) (i : Nat) : msgBit B i = byteBit B (i / 8) (i % 8) := rfl

theorem uint8_toUInt64_bit (b : UInt8) (j : Nat) : b.toUInt64.toBitVec.getLsbD j = (decide (j < 8) && b.toNat.testBit j) := by
  rw [← BitVec.testBit_toNat, UInt64.toNat_toBitVec, UInt8.toNat_toUInt64]
  by_cases h : j < 8
  · simp [h]
  · simp only [h, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))

theorem beWord_foldl_bit (B : Spec.Bytes) (acc : UInt64) {j : Nat} (hj : j < 64) :
    (B.foldl (fun (acc : UInt64) (b : UInt8) ↦ (acc <<< 8) ||| b.toUInt64) acc).toBitVec.getLsbD j =
      if j < 8 * B.length then byteBit B (B.length - 1 - j / 8) (j % 8)
      else acc.toBitVec.getLsbD (j - 8 * B.length) := by
  induction B generalizing acc with
  | nil => simp
  | cons b B ih =>
    rw [List.foldl_cons, ih _]
    simp only [List.length_cons]
    by_cases h1 : j < 8 * B.length
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
      unfold byteBit
      rw [show B.length + 1 - 1 - j / 8 = (B.length - 1 - j / 8) + 1 by omega, List.getD_cons_succ]
    · have hs : (acc <<< (8 : UInt64)).toBitVec.getLsbD (j - 8 * B.length) =
          (decide (8 ≤ j - 8 * B.length) && acc.toBitVec.getLsbD (j - 8 * B.length - 8)) := by
        rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec,
          UInt64.toNat_shiftLeft, show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.testBit_mod_two_pow,
          Nat.testBit_shiftLeft, decide_eq_true (by omega : j - 8 * B.length < 64), Bool.true_and]
      rw [ite_eq_right h1, UInt64.toBitVec_or, BitVec.getLsbD_or, uint8_toUInt64_bit, hs]
      by_cases h2 : j < 8 * (B.length + 1)
      · rw [ite_eq_left h2]
        unfold byteBit
        rw [show B.length + 1 - 1 - j / 8 = 0 by omega, List.getD_cons_zero]
        have : j - 8 * B.length < 8 := by omega
        simp [this, show j % 8 = j - 8 * B.length by omega]
      · rw [ite_eq_right h2]
        simp [show ¬ j - 8 * B.length < 8 by omega, show 8 ≤ j - 8 * B.length by omega,
          show j - 8 * B.length - 8 = j - 8 * (B.length + 1) by omega]

/-- **A big-endian word's bits** (`Spec.Pi1.beWord`, at most 8 bytes): bit `j` is bit `j mod 8` of byte
`len − 1 − j / 8`. -/
theorem beWord_bit (B : Spec.Bytes) {j : Nat} (hj : j < 64) :
    (Spec.Pi1.beWord B).toBitVec.getLsbD j =
      (decide (j < 8 * B.length) && byteBit B (B.length - 1 - j / 8) (j % 8)) := by
  unfold Spec.Pi1.beWord
  rw [beWord_foldl_bit B 0 hj]
  by_cases h : j < 8 * B.length
  · simp [h]
  · simp [h]

theorem uint8_bit (b : UInt8) {i : Nat} (hi : i < 8) : ((b >>> i.toUInt8) &&& 1 == 1) = b.toNat.testBit i := by
  have hi' : (i.toUInt8).toNat = i := UInt8.toNat_ofNat_of_lt' (by unfold UInt8.size; omega)
  have e : ((b >>> i.toUInt8) &&& 1).toNat = b.toNat / 2 ^ i % 2 := by
    rw [UInt8.toNat_and, UInt8.toNat_shiftRight, hi', Nat.mod_eq_of_lt hi, Nat.shiftRight_eq_div_pow]
    exact Nat.and_one_is_mod _
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have : (((b >>> i.toUInt8) &&& 1) == 1) = decide (((b >>> i.toUInt8) &&& 1).toNat = 1) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ UInt8.toNat_inj.mp h⟩
  rw [this, e]

/-- The circuit's constant bits of bytes (`constantBits`): bit `i` is `one` iff it is set. -/
theorem constantBits_getD (B : Spec.Bytes) {i : Nat} (hi : i < 8 * B.length) :
    (constantBits B).getD i .zero = if msgBit B i then .one else .zero := by
  unfold constantBits
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  have hb : ∀ (B : Spec.Bytes) (i : Nat), i < 8 * B.length →
      (B.flatMap byteBits)[i]? = some (if msgBit B i then .one else .zero) := by
    intro B
    induction B with
    | nil => intro i hi; simp at hi
    | cons b B ih =>
      intro i hi
      rw [List.flatMap_cons]
      have hl : (byteBits b).length = 8 := by simp [byteBits]
      by_cases h : i < 8
      · rw [List.getElem?_append_left (by omega)]
        unfold msgBit byteBits
        rw [show i / 8 = 0 by omega, List.getD_cons_zero, Nat.mod_eq_of_lt h]
        simp only [List.getElem?_map, List.getElem?_range h, Option.map_some, uint8_bit b h]
      · rw [List.getElem?_append_right (by omega), hl, ih (i - 8) (by simp at hi; omega)]
        unfold msgBit
        rw [show i / 8 = (i - 8) / 8 + 1 by omega, List.getD_cons_succ, show i % 8 = (i - 8) % 8 by omega]
  rw [hb B i hi, Option.getD_some]

end Pi2.Circuit

end

/-- info: 'Pi2.Circuit.sum_bits_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.sum_bits_eq

/-- info: 'Pi2.Circuit.beWord_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.beWord_bit
