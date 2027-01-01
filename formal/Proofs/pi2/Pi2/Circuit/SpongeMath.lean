module

public import Pi2.Circuit.Rounds
public import LeanPcs.Protocol.Rpm.Lanes
public import LeanPcs.RpmCalls
public import Spec.Bytes
public import Spec.Pi2.Compile.Keccak
public import Base.Keccak.Sponge
public import Pi2.Eval.Circuit.SpongeMath

/-!
# The Keccak sponges, bit by bit

Spec's sponges at Keccak-f[1600] with a suffix byte `t` (`LeanPcs.Protocol.Rpm.absorbSuffixWith`: Keccak-256's
`Spec.keccakStateWith` at `0x01`, `keccakStateWith_eq`; SHAKE256, `Spec.LeanPcs.shakeStateWith`, at `0x1F`,
`shakeStateWith_eq`; the transcript chain's at `0x02`, `chainSponge_eq`) block by block (`spongeAfter`: the state
after each block), and each block's input bit by bit: the state before XOR the padded message's bit (`padBit`, pad10*1
with `t … 0x80` as `crates/leanvm/rec_2/src/circuit/keccak.rs`'s `bit_of` writes it) in the rate (`sbit_absorbInput`,
`bitOf_blockOf`). A byte string's bit `i` is bit `i mod 8` of byte `i / 8` (`bitOf`), as the circuit's messages hold
them.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanPcs LeanVM.Protocol.KeccakHash LeanPcs.Protocol.Rpm LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
  LeanPcs.Protocol LeanVM.Protocol LeanVM.Protocol.KeccakGkr
open Base.Keccak (leLane_bit padBlock_bit flatMap_chunk_getD)

export Base.Keccak (absorbInput)

/-- The sponge's padded message, its suffix byte `t`, bit `i`: the message's, then `t`'s bits after it and `0x80`'s
at the end of the last block (`Sponge::absorb`'s `bit_of`). -/
def padBit (t : UInt8) (data : Spec.Bytes) (i : Nat) : Bool :=
  if i < 8 * data.length then bitOf data i
  else (decide (i < 8 * data.length + 8) && t.toNat.testBit (i - 8 * data.length)) ||
    decide (i = 1088 * (data.length / 136 + 1) - 1)

/-- Block `b` of the padded message: a whole block, or the padded last one. -/
def blockOf (t : UInt8) (data : Spec.Bytes) (b : Nat) : Spec.Bytes :=
  if 136 * (b + 1) ≤ data.length then (data.drop (136 * b)).take 136 else padBlockWith t (data.drop (136 * b))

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

/-- **Spec's SHAKE256 sponge (the claim hashes') is `spongeAfter` at `0x1F`, at the last block.** -/
theorem shakeStateWith_eq (data : Spec.Bytes) :
    Id.run (Spec.LeanPcs.shakeStateWith Spec.keccakPerm data) =
      spongeAfter Spec.Pi2.Compile.shakeDomain data (data.length / 136) := by
  rw [← absorbSuffixWith_eq]
  exact congrArg Id.run (LeanPcs.shakeAbsorbWith_eq _ _ _ _)

/-- **Spec's chain sponge (the transcript chain's, `Spec.Chain`) is `spongeAfter` at `0x02`, at the last block.** -/
theorem chainSponge_eq (data : Spec.Bytes) :
    Id.run (Spec.Chain.spongeStateWith Spec.keccakPerm Spec.Chain.chainDomain data) =
      spongeAfter Spec.Chain.chainDomain data (data.length / 136) := by
  rw [← absorbSuffixWith_eq]
  exact congrArg Id.run (LeanPcs.spongeAbsorbWith_eq _ _ _ _ _)

/-! ## Bits -/

theorem lane_ofFn (f : Fin 25 → UInt64) {i : Nat} (hi : i < 25) :
    LeanVM.Semantics.Keccak.lane (Vector.ofFn f) i = f ⟨i, hi⟩ := by
  simp [LeanVM.Semantics.Keccak.lane, Array.getD, hi]

/-- **A block's input, bit by bit**: the state's bit, XOR the block's in the rate. -/
theorem sbit_absorbInput (s : KeccakState) (block : Spec.Bytes) {l z : Nat} (hl : l < 25) (hz : z < 64) :
    sbit (absorbInput s block) (64 * l + z) =
        (sbit s (64 * l + z) ^^ (decide (l < 17) && bitOf block (64 * l + z))) := by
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

/-- **Block `b`'s bits are the padded message's.** -/
theorem bitOf_blockOf (t : UInt8) (ht : t.toNat < 128) (data : Spec.Bytes) {b i : Nat} (hb : b ≤ data.length / 136)
    (hi : i < 1088) : bitOf (blockOf t data b) i = padBit t data (1088 * b + i) := by
  unfold blockOf bitOf padBit
  split
  next hwhole =>
    rw [getD_take_drop _ _ _ (by omega), ite_eq_left (by omega)]
    unfold bitOf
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
      unfold bitOf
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
  unfold sbit zeroState LeanVM.Semantics.Keccak.lane
  by_cases h : j / 64 < 25
  · simp [Array.getD, h]
  · simp [Array.getD, h]

/-! ## Bytes of a state's rate -/

/-- Bit `i` of a state's rate bytes (`Spec.rateBytes`, `i < 1088`) is the state's bit. -/
theorem bitOf_rateBytes (s : KeccakState) {i : Nat} (hi : i < 1088) :
    bitOf (Spec.rateBytes s) i = sbit s i := by
  unfold bitOf Spec.rateBytes
  rw [flatMap_chunk_getD _ (fun _ ↦ rfl) 17 _ (by omega), Base.Keccak.wordBytes_bit _ (by omega) (by omega), sbit_eq,
    show i / 8 / 8 = i / 64 by omega, show 8 * (i / 8 % 8) + i % 8 = i % 64 by omega]

end Pi2.Circuit

end
