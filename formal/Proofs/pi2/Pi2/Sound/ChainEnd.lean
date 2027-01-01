module

public import Pi2.Sound.ChainMain

/-!
# The chain's bound: the counts and the arithmetic

A round's bad rate answers are at most its bad challenges times `2^896` (`card_rate_roundBad_le`). `chainB` bounds a
message's bad rate answers after `n` evaluations: the chain's, the chain's other bad answers
(`Pi2.Chain.ncard_allBad_le`) and the leaves' starts. **`chain_arith`**: the three events' bounds on
`N = 2^41 + Q + 2^6` calls are below `chainBound Q`.
-/

@[expose] public section

/- The enumerations of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

namespace Pi2.Sound

open Spec LeanVM.Parameters Spec.Pi2 Pi2.Piop
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Pi2.Chain PcsUse.Rate
open PcsUse.Chain (ncard_mono ncard_or_le ncard_exists_mem_le)
open LeanVM (PermutationTranscript)

variable {fold : Fold}

/-! ## Counting a message's bad answers -/

open Classical in
-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- **A round's bad rate answers**: at most its bad challenges (round `0`'s pairs `α, γ`: `card_chals_le` at two
challenges) times `2^896`. -/
theorem card_rate_roundBad_le (inst : Instance) (statement : List E) (s : Bytes) (sts : List Bytes)
    (W : Option (WWords inst)) (Q : Option (QWords inst)) {j : ℕ} (hj : j < roundCount fold) :
    (Finset.univ.filter fun a : RateAns ↦
      roundBad fold badSets inst statement s sts W Q j (chalsOf (chalCount j) a)).card ≤ roundB j * 2 ^ 896 := by
  rcases j with _ | j
  · set S : Finset (List E) :=
      (Finset.univ.filter fun p : E × E ↦ roundBad fold badSets inst statement s sts W Q 0 [p.1, p.2]).image
        fun p ↦ [p.1, p.2]
    have hS : S.card ≤ 2 ^ 27 * 2 ^ 192 :=
      Finset.card_image_le.trans (card_roundBad_zero_le fold inst statement s sts W Q)
    have e2 : ∀ a, chalsOf (chalCount 0) a = [chalAtRate a 0, chalAtRate a 1] := fun a ↦ rfl
    calc _ ≤ (Finset.univ.filter fun a : RateAns ↦ chalsOf 2 a ∈ S).card :=
          Finset.card_le_card fun a ha ↦ by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr
              ⟨(chalAtRate a 0, chalAtRate a 1), ?_, ?_⟩⟩
            · have h := (Finset.mem_filter.mp ha).2
              rw [e2] at h
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            · exact (e2 a).symm
      _ ≤ S.card * 2 ^ (1088 - 192 * 2) := card_chals_le (by norm_num) S
      _ ≤ 2 ^ 27 * 2 ^ 192 * 2 ^ (1088 - 192 * 2) := Nat.mul_le_mul_right _ hS
      _ = roundB 0 * 2 ^ 896 := by norm_num [roundB]
  · set S : Finset (List E) :=
      (Finset.univ.filter fun c ↦ roundBad fold badSets inst statement s sts W Q (j + 1) [c]).image fun c ↦ [c]
    have hS : S.card ≤ roundB (j + 1) :=
      Finset.card_image_le.trans (card_roundBad_succ_le fold inst statement s sts W Q hj)
    have e1 : ∀ a, chalsOf (chalCount (j + 1)) a = [chalAtRate a 0] := fun a ↦ by
      simp [chalsOf, chalCount]
    calc _ ≤ (Finset.univ.filter fun a : RateAns ↦ chalsOf 1 a ∈ S).card :=
          Finset.card_le_card fun a ha ↦ by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨chalAtRate a 0, ?_, ?_⟩⟩
            · have h := (Finset.mem_filter.mp ha).2
              rw [e1] at h
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            · simp [chalsOf]
      _ ≤ S.card * 2 ^ (1088 - 192 * 1) := card_chals_le (by norm_num) S
      _ ≤ roundB (j + 1) * 2 ^ 896 := Nat.mul_le_mul_right _ hS

theorem chainSum_mul (L B : ℕ → ℕ) (n c : ℕ) : chainSum L (fun j ↦ B j * c) n = chainSum L B n * c := by
  simp only [chainSum, Finset.sum_mul, mul_assoc]

/-- **The bound on a message's bad rate answers**, after `n` evaluations: the chain's, the chain's other ones, the
leaves' starts. -/
def chainB (fold : Fold) (n : ℕ) : ℕ :=
  ((2 ^ 29 + 2 ^ 14) * 2 ^ 896 + ((2 * n + 1) * 2 ^ 768 + (n + 1) * roundCount fold * 2 ^ 768)) + 2 ^ 64 * 2 ^ 768

/-! ## The bound -/

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- **The chain's arithmetic**: the three events' bounds on `N = 2^41 + Q + 2^6` calls, below `chainBound`. -/
theorem chain_arith (fold : Fold) {Q N : ℕ} (hN : N = 2 ^ 41 + Q + 2 ^ 6) :
    ((N : ℚ) * ((2 * N : ℕ) : ℚ) / 2 ^ 512 + (N : ℚ) ^ 2 / 2 ^ 508) +
      (((N : ℚ) * (chainB fold N : ℚ) / 2 ^ 1088 + (N : ℚ) ^ 2 / 2 ^ 508) +
        ((N : ℚ) * ((3 * N : ℕ) : ℚ) / 2 ^ 320 + (N : ℚ) ^ 2 / 2 ^ 508)) ≤ chainBound Q := by
  have hn : (roundCount fold : ℚ) ≤ 5 := by cases fold <;> norm_num [roundCount]
  have hq0 : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  have hNe : (N : ℚ) = 2 ^ 41 + Q + 2 ^ 6 := by rw [hN]; push_cast; ring
  have hN0 : (0 : ℚ) ≤ N := Nat.cast_nonneg _
  have hrc : (N : ℚ) * (((N : ℚ) + 1) * (roundCount fold : ℚ) * 2 ^ 768) ≤ N * ((N + 1) * 5 * 2 ^ 768) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity))
      (by positivity)) hN0
  unfold chainBound chainB
  push_cast
  rw [hNe] at hrc ⊢
  have hQ2 : (0 : ℚ) ≤ (Q : ℚ) ^ 2 := sq_nonneg _
  ring_nf
  ring_nf at hrc
  linarith [hrc, hQ2, hq0]

end Pi2.Sound

end
