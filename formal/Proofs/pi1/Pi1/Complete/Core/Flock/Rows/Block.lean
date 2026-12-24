-- New here: on one honest block, every row's two parities are the bits of `A₀ z` and `B₀ z`.
module

public import Pi1.Complete.Core.Flock.Rows.AB
public import Pi1.Complete.Core.Flock.Rows.Linear
public import Pi1.Complete.Core.Flock.Term.Rows
public import KeccakVmProofs.KeccakFlock.Sound

/-!
# One block's rows

For the block `z = blockWords input` of a 25-lane input (`build_block_witness`), with `β` its bits by position
(`betaOf`): the parity of row `(w, b)`'s left list of the Keccak-f block (`KeccakFlock.rowW`) is bit `b` of word `w`
of `A₀ z` (`blockAB`'s first array), and its right list's that of `B₀ z` (`rowBits`). The lin-id rows' parities are
the next state's bits (`linParity`), the product rows' the `ρπθ` of the state the prover reads from `z`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore.RowsProof

open LeanVM.Parameters LeanVM.Semantics Spec.Pi1.FlockBlock Pi1.Complete.Core.Trace.Copies

/-- **The bits of a block**, by position: bit `p mod 64` of word `p / 64`. -/
def betaOf (z : Array UInt64) : KeccakFlock.Pos → Bool :=
  fun p ↦ (z[p.val / 64]?.getD 0).toBitVec.getLsbD (p.val % 64)

theorem betaOf_pos (z : Array UInt64) {w b : ℕ} (hw : w < 2048) (hb : b < 64) :
    betaOf z (KeccakFlock.pos w b) = (z[w]?.getD 0).toBitVec.getLsbD b := by
  unfold betaOf
  rw [KeccakFlock.pos_val hw hb, show (b + 64 * w) / 64 = w by omega, show (b + 64 * w) % 64 = b by omega]

/-! ## Bits of constants -/

theorem bit_one : ∀ b < 64, (1 : UInt64).toBitVec.getLsbD b = decide (b = 0) := by decide +kernel

theorem bit_two : ∀ b < 64, (2 : UInt64).toBitVec.getLsbD b = decide (b = 1) := by decide +kernel

theorem bit_allOnes : ∀ b < 64, (~~~(0 : UInt64)).toBitVec.getLsbD b = true := by decide +kernel

theorem bit_zero (b : ℕ) : (0 : UInt64).toBitVec.getLsbD b = false := by simp

theorem bit_not (x : UInt64) {b : ℕ} (hb : b < 64) : (~~~x).toBitVec.getLsbD b = !x.toBitVec.getLsbD b := by
  simp [UInt64.toBitVec_not, BitVec.getLsbD_not, hb]

theorem bit_xor (x y : UInt64) (b : ℕ) :
    (x ^^^ y).toBitVec.getLsbD b = (x.toBitVec.getLsbD b ^^ y.toBitVec.getLsbD b) := by
  simp [UInt64.toBitVec_xor, BitVec.getLsbD_xor]

/-! ## The block's words, by the Keccak-f block's names -/

variable (input : Array UInt64)

theorem cpos_true : betaOf (blockWords input) KeccakFlock.cpos = true := by
  unfold betaOf
  rw [KeccakFlock.cpos_val]
  have h := blockWords_y input 0 (by norm_num)
  simp only [Nat.mul_zero, Nat.zero_add] at h
  simp only [show (64 : ℕ) / 64 = 1 from rfl, show (64 : ℕ) % 64 = 0 from rfl, h]
  rfl

/-- The constant position's parity (`cpos_true`), as the rows use it: `simp` with `cpos_true` itself makes the
kernel compare the block's words, closed under the rewriting, for minutes. -/
theorem parity_cpos : KeccakFlock.parity (betaOf (blockWords input)) [KeccakFlock.cpos] = true := by
  rw [KeccakFlock.parity_cons, KeccakFlock.parity_nil, cpos_true]; rfl

/-- **The state before round `j`** at the block's state words (`KeccakFlock.stWord`). -/
theorem state_word (j l : ℕ) (hj : j ≤ 24) (hl : l < 25) :
    (blockWords input)[KeccakFlock.stWord j l]?.getD 0 = (Pi1.Complete.FlockWitness.stateAt input j)[l]?.getD 0 := by
  rcases j with _ | j
  · rw [show KeccakFlock.stWord 0 l = 4 * l + 2 by simp [KeccakFlock.stWord, KeccakFlock.portWord],
      blockWords_in input l hl, bang_eq]
    rfl
  · rw [← stateWord_eq (j + 1) l hj, show ((j + 1 : ℕ) : Int) - 1 = ((j : ℕ) : Int) by omega,
      blockWords_st input j l (by omega) hl, Pi1.Complete.FlockWitness.stateAt_succ, bang_eq]

/-- **Round `j`'s products** at the block's `t` words. -/
theorem t_word (j l : ℕ) (hj : j < 24) (hl : l < 25) :
    (blockWords input)[KeccakFlock.tWord j l]?.getD 0 = (round (Pi1.Complete.FlockWitness.stateAt input j) j).2.1[l]?.getD 0 := by
  rw [show KeccakFlock.tWord j l = Spec.Pi1.Keccak.tWord j l from rfl, blockWords_t input j l hj hl, bang_eq]

set_option maxRecDepth 100000 in
/-- **A lin-id row's parity is the next state's bit.** -/
theorem linParity (j l b : ℕ) (hj : j < 24) (hl : l < 25) (hb : b < 64) :
    KeccakFlock.parity (betaOf (blockWords input)) (KeccakFlock.linForm j l b) =
      ((Pi1.Complete.FlockWitness.stateAt input (j + 1))[l]?.getD 0).toBitVec.getLsbD b := by
  have hS : ∀ l < 25, ∀ z < 64, betaOf (blockWords input) (KeccakFlock.pos (KeccakFlock.stWord j l) z) =
      bitsOf (Pi1.Complete.FlockWitness.stateAt input j) l z := fun l hl z hz ↦ by
    rw [betaOf_pos _ (KeccakFlock.stWord_lt (by omega) hl) hz, state_word input j l (by omega) hl]
    rfl
  unfold KeccakFlock.linForm
  rw [KeccakFlock.parity_append, KeccakFlock.parity_cons, KeccakFlock.parity_bForm hS b hl,
    betaOf_pos _ (KeccakFlock.tWord_lt hj hl) hb, t_word input j l hj hl, Pi1.Complete.FlockWitness.stateAt_succ, round_out _ j l hl,
    bit_xor, bit_xor, piRhoTheta_bit _ l hl b hb]
  have hR : (Spec.Pi1.Keccak.rc j).toBitVec.getLsbD b = KeccakFlock.rcBit j b := rfl
  generalize KeccakFlock.KeccakBits.rhoPi (KeccakFlock.KeccakBits.theta (bitsOf (Pi1.Complete.FlockWitness.stateAt input j))) l b = A
  generalize ((round (Pi1.Complete.FlockWitness.stateAt input j) j).2.1[l]?.getD 0).toBitVec.getLsbD b = T
  by_cases hl0 : l = 0
  · subst hl0
    simp only [eq_self_iff_true, true_and, ↓reduceIte, hR]
    generalize KeccakFlock.rcBit j b = r
    cases r <;> simp [KeccakFlock.parity_nil, parity_cpos]
  · simp only [hl0, false_and, ↓reduceIte, KeccakFlock.parity_nil, bit_zero, Bool.xor_false]

/-! ## The rows -/

/-- **Row `(w, b)`'s two parities are bit `b` of word `w` of `A₀ z` and of `B₀ z`.** -/
def RowBits (w b : ℕ) : Prop :=
  ((blockAB (blockWords input)).1[w]?.getD 0).toBitVec.getLsbD b =
      KeccakFlock.parity (betaOf (blockWords input)) (KeccakFlock.rowW w b).1 ∧
    ((blockAB (blockWords input)).2[w]?.getD 0).toBitVec.getLsbD b =
      KeccakFlock.parity (betaOf (blockWords input)) (KeccakFlock.rowW w b).2

theorem parity_one (w b : ℕ) (hw : w < 2048) (hb : b < 64) :
    KeccakFlock.parity (betaOf (blockWords input)) [KeccakFlock.pos w b] =
      ((blockWords input)[w]?.getD 0).toBitVec.getLsbD b := by
  rw [KeccakFlock.parity_cons, KeccakFlock.parity_nil, betaOf_pos _ hw hb, Bool.xor_false]

/-- The output's lane `q` at the output port's `X` word `4q`. -/
theorem out_word (q : ℕ) (hq : q < 25) :
    (blockWords input)[4 * q]?.getD 0 = (Pi1.Complete.FlockWitness.stateAt input 24)[q]?.getD 0 := by
  have h := blockWords_st input 23 q (by norm_num) hq
  rw [stateWord_nat, ite_eq_left rfl] at h
  rw [h, ← bang_eq]
  exact congrArg (·[q]!) (Pi1.Complete.FlockWitness.stateAt_succ input 23).symm

set_option maxRecDepth 100000 in
/-- **The port region's rows.** -/
theorem rowBits_port (q r b : ℕ) (hq : q < 32) (hr : r < 4) (hb : b < 64) : RowBits input (4 * q + r) b := by
  have hw : 4 * q + r < 128 := by omega
  have hA := blockAB_port_fst (blockWords input) (4 * q + r) hw
  have hB := blockAB_port_snd (blockWords input) (4 * q + r) hw
  simp only [portA, portB, Spec.Pi1.Keccak.roleY, Spec.Pi1.Keccak.roleC, Spec.Pi1.Keccak.xQuad,
    Spec.Pi1.Keccak.lanes, show (4 * q + r) % 4 = r by omega, show (4 * q + r) / 4 = q by omega] at hA hB
  unfold RowBits
  rw [KeccakFlock.rowW_port hq hr, hA, hB]
  unfold KeccakFlock.portRow
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
  · rcases (show q < 25 ∨ q = 25 ∨ 25 < q by omega) with hq25 | rfl | hq25
    · simp only [hq25, or_true, ↓reduceIte, show ¬ (0 = 1) from by decide, false_or, show ¬ (q = 25) from by omega,
        false_and, bang_eq, parity_cpos, Bool.true_xor, Bool.not_false, bit_allOnes b hb, and_true]
      rw [show 4 * q + 0 = 4 * q by omega, out_word input q hq25, linParity input 23 q b (by norm_num) hq25 hb]
    · simp only [show ¬ (0 = 1) from by decide, false_or, true_and, show (0 : ℕ) ≠ 2 from by decide, or_false,
        show ¬ (25 < 25) from by decide, true_or, ↓reduceIte, ne_eq, not_false_eq_true]
      rw [show 4 * 25 + 0 = 100 from rfl, bang_eq, blockWords_x input, bit_two b hb]
      by_cases hb1 : b = 1
      · simp [hb1, parity_cpos]
      · simp [hb1, KeccakFlock.parity_nil]
    · simp only [show ¬ (q < 25) from by omega, show ¬ (q = 25) from by omega, false_and, or_false, false_or,
        show ¬ (0 = 1) from by decide, ↓reduceIte, bit_zero, KeccakFlock.parity_nil, and_self]
  · simp only [true_or, ↓reduceIte, bang_eq]
    rw [blockWords_y input q hq, bit_one b hb]
    by_cases hb0 : b = 0
    · simp [hb0, parity_cpos]
    · simp [hb0, KeccakFlock.parity_nil]
  · rcases (show q < 25 ∨ 25 ≤ q by omega) with hq25 | hq25
    · simp only [hq25, or_true, ↓reduceIte, show ¬ (2 = 1) from by decide, false_or,
        show ¬ (q = 25) from by omega, false_and, bang_eq, parity_cpos, bit_allOnes b hb, and_true,
        show ¬ ((2 : ℕ) = 0) from by decide]
      rw [show KeccakFlock.portWord q 2 = 4 * q + 2 from rfl, parity_one input _ b (by omega) hb]
    · simp only [show ¬ (q < 25) from by omega, show ¬ (2 = 1) from by decide, false_or, ne_eq,
        not_true_eq_false, and_false, or_false, ↓reduceIte, bit_zero, false_and, KeccakFlock.parity_nil, and_self]
  · rcases (show q < 25 ∨ q = 25 ∨ 25 < q by omega) with hq25 | rfl | hq25
    · simp only [hq25, or_true, ↓reduceIte, show ¬ (3 = 1) from by decide, false_or,
        show ¬ (q = 25) from by omega, false_and, bang_eq, parity_cpos, bit_allOnes b hb, and_true,
        show ¬ ((3 : ℕ) = 0) from by decide, show ¬ ((3 : ℕ) = 2) from by decide]
      rw [show KeccakFlock.portWord q 0 = 4 * q from rfl, parity_one input _ b (by omega) hb, out_word input q hq25,
        blockWords_v input q hq25, bang_eq]
    · simp only [show ¬ (3 = 1) from by decide, false_or, true_and, show (3 : ℕ) ≠ 2 from by decide, or_false,
        show ¬ (25 < 25) from by decide, true_or, ↓reduceIte, ne_eq, not_false_eq_true]
      rw [show 4 * 25 + 3 = 103 from rfl, bang_eq, blockWords_xv input, bit_two b hb]
      by_cases hb1 : b = 1
      · simp [hb1, parity_cpos]
      · simp [hb1, KeccakFlock.parity_nil]
    · simp only [show ¬ (q < 25) from by omega, show ¬ (q = 25) from by omega, false_and, or_false, false_or,
        show ¬ (3 = 1) from by decide, ↓reduceIte, bit_zero, KeccakFlock.parity_nil, and_self]

/-- The state words the prover reads, by the block's names. -/
theorem stateOf_bits (Z : Array UInt64) (j : ℕ) (hj : j ≤ 24) :
    ∀ l < 25, ∀ z < 64, betaOf Z (KeccakFlock.pos (KeccakFlock.stWord j l) z) =
      bitsOf (stateOf Z j) l z := fun l hl z hz ↦ by
  rw [betaOf_pos _ (KeccakFlock.stWord_lt hj hl) hz]
  unfold bitsOf stateOf
  have hl' : l < Spec.Pi1.Keccak.lanes := hl
  simp only [Array.getElem?_ofFn, hl', dite_true, Option.getD_some]
  rw [stateWord_eq j l hj, bang_eq]

set_option maxRecDepth 100000 in
/-- **The round region's rows.** -/
theorem rowBits_round (j r b : ℕ) (hj : j < 24) (hr : r < 64) (hb : b < 64) :
    RowBits input (64 * (j + 2) + r) b := by
  unfold RowBits
  rw [KeccakFlock.rowW_round hj hr]
  unfold KeccakFlock.roundRow
  by_cases h25 : r < 25
  · rw [ite_eq_left h25]
    have ht : 64 * (j + 2) + r = Spec.Pi1.Keccak.tWord j r := rfl
    rw [ht, blockAB_t_fst _ j r hj h25, blockAB_t_snd _ j r hj h25]
    unfold gTa gTb
    have hS := stateOf_bits (blockWords input) j (by omega)
    have i1 : (r % 5 + 1) % 5 + 5 * (r / 5) < 25 := by omega
    have i2 : (r % 5 + 2) % 5 + 5 * (r / 5) < 25 := by omega
    rw [bit_not _ hb, bang_eq, bang_eq, piRhoTheta_bit _ _ i1 b hb, piRhoTheta_bit _ _ i2 b hb,
      KeccakFlock.parity_cons, cpos_true, KeccakFlock.parity_bForm hS b i1, KeccakFlock.parity_bForm hS b i2,
      Bool.true_xor]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h25]
    by_cases ha : 32 ≤ r ∧ r < 57 ∧ j < 23
    · rw [ite_eq_left ha]
      obtain ⟨l, hl, rfl⟩ : ∃ l, l < 25 ∧ r = 32 + l := ⟨r - 32, by omega, by omega⟩
      have hw : 64 * (j + 2) + (32 + l) = Spec.Pi1.Keccak.tWord j l + 32 := by
        simp only [Spec.Pi1.Keccak.tWord]; omega
      rw [hw, blockAB_s_fst _ j l ha.2.2 hl, blockAB_s_snd _ j l ha.2.2 hl, show 32 + l - 32 = l by omega,
        parity_cpos, bit_allOnes b hb, linParity input j l b hj hl hb, bang_eq]
      have hst := blockWords_st input j l hj hl
      rw [stateWord_ge j l ha.2.2, show 64 * (j + 2) + 32 + l = Spec.Pi1.Keccak.tWord j l + 32 by
        simp only [Spec.Pi1.Keccak.tWord]; omega] at hst
      rw [hst, ← bang_eq]
      exact ⟨congrArg (fun v : Array UInt64 ↦ (v[l]!).toBitVec.getLsbD b) (Pi1.Complete.FlockWitness.stateAt_succ input j).symm, rfl⟩
    · rw [ite_eq_right ha]
      have hf : RoundFree (64 * (j + 2) + r) := fun j' hj' l' hl' ↦ by
        simp only [Spec.Pi1.Keccak.tWord, Spec.Pi1.Keccak.rounds]
        refine ⟨by omega, fun _ ↦ by omega⟩
      rw [blockAB_other_fst _ _ (by omega) hf, blockAB_other_snd _ _ (by omega) hf, bit_zero,
        KeccakFlock.parity_nil]
      exact ⟨rfl, rfl⟩

/-- **Past the rounds, no row.** -/
theorem rowBits_tail (w b : ℕ) (hw : 1664 ≤ w) : RowBits input w b := by
  unfold RowBits
  have hf : RoundFree w := fun j' hj' l' hl' ↦ by
    simp only [Spec.Pi1.Keccak.tWord, Spec.Pi1.Keccak.rounds]
    refine ⟨by omega, fun _ ↦ by omega⟩
  unfold KeccakFlock.rowW
  rw [ite_eq_right (by omega), ite_eq_right (by omega), blockAB_other_fst _ _ (by omega) hf,
    blockAB_other_snd _ _ (by omega) hf, bit_zero, KeccakFlock.parity_nil]
  exact ⟨rfl, rfl⟩

/-- **Every row of one honest block**: its two parities are the bits of `A₀ z` and `B₀ z`. -/
theorem rowBits (w b : ℕ) (hb : b < 64) : RowBits input w b := by
  by_cases h1 : w < 128
  · have := rowBits_port input (w / 4) (w % 4) b (by omega) (Nat.mod_lt _ (by norm_num)) hb
    rwa [show 4 * (w / 4) + w % 4 = w by omega] at this
  · by_cases h2 : w < 1664
    · have := rowBits_round input (w / 64 - 2) (w % 64) b (by omega) (Nat.mod_lt _ (by norm_num)) hb
      rwa [show 64 * (w / 64 - 2 + 2) + w % 64 = w by omega] at this
    · exact rowBits_tail input w b (by omega)

end Pi1.Complete.FlockCore.RowsProof

end

/-- info: 'Pi1.Complete.FlockCore.RowsProof.linParity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.RowsProof.linParity

/-- info: 'Pi1.Complete.FlockCore.RowsProof.rowBits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.RowsProof.rowBits
