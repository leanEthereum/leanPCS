-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Inst.Rounds
public import Pi1.Sound.Inst.Cost
public import Pi1.Sound.Link.Bound
import Pi1.Sound.Link.Shapes
import Pi1.Basic

/-!
# π1's bound's arithmetic

With the verifier's `2^8 + 2` calls (`verifierCost`), the chain theorem's sum over rounds at most `2^925` (a call's
error `2^-163`, two words a commitment) and at most 64 rounds: the chain's bound is at most `errChain` of the game's
calls (`chainBound_le`), its out-of-domain events at most `errOod` (`errOod_le`: below `2^-170` a call), and the
three terms (the openings', the setup's, the rounds') are within `Security.Pi1.ksBound` (`arith_le`).
-/

@[expose] public section

namespace Pi1.Sound.Inst

open Spec Spec.Pi1 Pi1.Sound.Link Security.Pi1

/-- The chain's bound at a sum over rounds of `2^925` and 64 rounds. -/
def errChain (Q : ℕ) : ℚ :=
  (Q : ℚ) * (2 ^ 925 + (2 * Q + 1) * 2 ^ 768 + (Q + 1) * 64 * 2 ^ 768) / 2 ^ 1088 + (Q : ℚ) * (3 * Q) / 2 ^ 320 +
    2 * ((Q : ℚ) ^ 2 / 2 ^ 508)

/-- **The out-of-domain events' bound** at 64 rounds and shapes, lists of `171` and `32` variables. -/
def errOod (Q : ℕ) : ℚ := Chain.oodChainBound 64 64 171 32 Q

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- With a chain sum of at most `2^936` over at most `64` rounds, `chainBound` is at most `errChain Q`. -/
theorem chainBound_le {L B : ℕ → ℕ} {n : ℕ} (hcs : Chain.chainSum L B n ≤ 2 ^ 925) (hn : n ≤ 64) (Q : ℕ) :
    Chain.chainBound L B n Q ≤ errChain Q := by
  unfold Chain.chainBound errChain
  have hc : (Chain.chainSum L B n : ℚ) ≤ 2 ^ 925 := by exact_mod_cast hcs
  have hn' : (n : ℚ) ≤ 64 := by exact_mod_cast hn
  have hQ : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  push_cast
  have key : (Q : ℚ) * (Chain.chainSum L B n + (2 * Q + 1) * 2 ^ 768 + (Q + 1) * n * 2 ^ 768) ≤
      (Q : ℚ) * (2 ^ 925 + (2 * Q + 1) * 2 ^ 768 + (Q + 1) * 64 * 2 ^ 768) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hQ
  linarith [div_le_div_of_nonneg_right key (by positivity : (0 : ℚ) ≤ 2 ^ 1088)]

theorem setupN_le {S : Shape} (hd : S ∈ shapes) : ((setupShape S).n : ℚ) ≤ 32 := by
  have : (setupShape S).n = 23 := by
    rcases shape_cases hd with rfl | rfl
    · exact setupVars_reference
    · exact setupVars_bench8
  rw [this]; norm_num

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- **The out-of-domain events' bound**: below `2^-170` a call, and collisions. -/
theorem errOod_le (X : ℕ) :
    errOod X ≤ (X : ℚ) / 2 ^ 170 + (X : ℚ) ^ 2 / 2 ^ 320 + 2 * ((X : ℚ) ^ 2 / 2 ^ 508) := by
  have hch : Nat.choose 171 2 = 14535 := by rw [Nat.choose_two_right]
  unfold errOod Chain.oodChainBound
  rw [hch]
  push_cast
  have hX : (0 : ℚ) ≤ X := Nat.cast_nonneg _
  ring_nf
  linarith [hX, sq_nonneg (X : ℚ)]

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- **The three terms are within the bound**, at every number of calls. -/
theorem arith_le {deployment : Deployment} (hd : deployment.shape ∈ shapes) (Q : ℕ) :
    pcsTerm (2 ^ 8 + 2) Q + setupTerm deployment Q +
      (capTerm (2 ^ 40 + Q + (2 ^ 8 + 2)) + (errChain (2 ^ 40 + Q + (2 ^ 8 + 2)) +
        errOod (2 ^ 40 + Q + (2 ^ 8 + 2)))) ≤ ksBound Q := by
  have hn := setupN_le hd
  have hood := errOod_le (2 ^ 40 + Q + (2 ^ 8 + 2))
  have hmain : pcsTerm (2 ^ 8 + 2) Q + setupTerm deployment Q +
      (capTerm (2 ^ 40 + Q + (2 ^ 8 + 2)) + errChain (2 ^ 40 + Q + (2 ^ 8 + 2))) +
      ((((2 ^ 40 + Q + (2 ^ 8 + 2) : ℕ) : ℚ)) / 2 ^ 170 + (((2 ^ 40 + Q + (2 ^ 8 + 2) : ℕ) : ℚ)) ^ 2 / 2 ^ 320 +
        2 * ((((2 ^ 40 + Q + (2 ^ 8 + 2) : ℕ) : ℚ)) ^ 2 / 2 ^ 508)) ≤ ksBound Q := by
    unfold pcsTerm setupTerm capTerm errChain ksBound Security.LeanPcs.extractionBound
      Security.LeanPcs.completenessBound LeanPcs.verifierCallBound
    push_cast
    have hX : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
    nlinarith [hX, sq_nonneg (Q : ℚ), hn]
  revert hood hmain
  generalize errOod (2 ^ 40 + Q + (2 ^ 8 + 2)) = O
  generalize pcsTerm (2 ^ 8 + 2) Q = a
  generalize setupTerm deployment Q = b
  generalize capTerm (2 ^ 40 + Q + (2 ^ 8 + 2)) = c
  generalize errChain (2 ^ 40 + Q + (2 ^ 8 + 2)) = e
  generalize ksBound Q = K
  intro hood hmain
  linarith

end Pi1.Sound.Inst

end
