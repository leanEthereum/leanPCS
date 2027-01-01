module

public import Middle.Proof.FiatShamir.End

/-!
# M's bound's arithmetic

With a chain sum of at most `2^929` over at most `65` rounds, the chain's bound is at most `errChain` of the game's
calls (`chainBound_le`). With a verifier of at most `2^20` calls, and at most `2^30` calls to commit to `F` and `2^32`
to open it, the four terms are within `ksBound` (`arith_le`).
-/

open LeanPCS

@[expose] public section

namespace Middle.Proof.Knowledge

open Security Security.Middle Middle.Proof.FiatShamir

/-- The chain's bound at a sum over rounds of `2^929` and `65` rounds. -/
def errChain (Q : ℕ) : ℚ :=
  (Q : ℚ) * (2 ^ 929 + (2 * Q + 1) * 2 ^ 768 + (Q + 1) * 65 * 2 ^ 768) / 2 ^ 1088 + (Q : ℚ) * (3 * Q) / 2 ^ 320 +
    2 * ((Q : ℚ) ^ 2 / 2 ^ 508)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- With a chain sum of at most `2^929` over at most `65` rounds, `chainBound` is at most `errChain Q`. -/
theorem chainBound_le {L B : ℕ → ℕ} {n : ℕ} (hcs : Pi2.Chain.chainSum L B n ≤ 2 ^ 929) (hn : n ≤ 65) (Q : ℕ) :
    chainBound L B n Q ≤ errChain Q := by
  unfold chainBound errChain
  have hc : (Pi2.Chain.chainSum L B n : ℚ) ≤ 2 ^ 929 := by exact_mod_cast hcs
  have hn' : (n : ℚ) ≤ 65 := by exact_mod_cast hn
  have hQ : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  push_cast
  have key : (Q : ℚ) * (Pi2.Chain.chainSum L B n + (2 * Q + 1) * 2 ^ 768 + (Q + 1) * n * 2 ^ 768) ≤
      (Q : ℚ) * (2 ^ 929 + (2 * Q + 1) * 2 ^ 768 + (Q + 1) * 65 * 2 ^ 768) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hQ
  linarith [div_le_div_of_nonneg_right key (by positivity : (0 : ℚ) ≤ 2 ^ 1088)]

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- **The four terms are within the bound**, at every number of calls. -/
theorem arith_le {Qv Cc Co : ℕ} (hQv : Qv ≤ 2 ^ 20) (hCc : Cc ≤ 2 ^ 30) (hCo : Co ≤ 2 ^ 32)
    {F : Spec.LeanPcs.Shape} (hn : F.n ≤ 32) (Q : ℕ) :
    pcsTerm Qv Q + setupTerm F Cc Co Q + capTerm (2 ^ 40 + Q + Qv) + errChain (2 ^ 40 + Q + Qv) ≤ ksBound Q := by
  have hn' : (F.n : ℚ) ≤ 32 := by exact_mod_cast hn
  have hv : (Qv : ℚ) ≤ 2 ^ 20 := by exact_mod_cast hQv
  have hc : (Cc : ℚ) ≤ 2 ^ 30 := by exact_mod_cast hCc
  have ho : (Co : ℚ) ≤ 2 ^ 32 := by exact_mod_cast hCo
  have hX : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  have hv0 : (0 : ℚ) ≤ Qv := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ Cc := Nat.cast_nonneg _
  have ho0 : (0 : ℚ) ≤ Co := Nat.cast_nonneg _
  unfold pcsTerm setupTerm capTerm errChain ksBound Security.LeanPcs.extractionBound
    Security.LeanPcs.completenessBound LeanPcs.verifierCallBound
  push_cast
  nlinarith [mul_le_mul hv hv hv0 (by norm_num), mul_le_mul hc hc hc0 (by norm_num),
    mul_le_mul ho ho ho0 (by norm_num), mul_nonneg hX hv0, mul_nonneg hX hc0, mul_nonneg hX ho0,
    mul_le_mul_of_nonneg_left hv hX, mul_le_mul_of_nonneg_left hc hX, mul_le_mul_of_nonneg_left ho hX,
    mul_nonneg hc0 ho0, mul_le_mul hc ho ho0 (by norm_num), sq_nonneg (Q : ℚ)]

end Middle.Proof.Knowledge

end
