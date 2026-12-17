-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-M): the numeric bound of v5z's knowledge-soundness error.
import Soundness5.Final
import SoundPcs5.Bound5

/-!
# The numeric bound of `ksBound5`

**`ksBound5_le`**: for `Q ≤ 2^64` calls of `π`, `π⁻¹`, `ksBound5 Q ≤ (Q + 2^22) · 2^-126 + 2^-378`
(`SoundPcs5.deployedBound5_le` for the deployed run, the transfer's term `(setupPermCalls5 + Q +
verifierPermCalls5)² / 2^508 ≤ 2^130 / 2^508`). So about `2^-104` at `Q = 0`, `2^-86` at `Q = 2^40`, `2^-62` at
`Q = 2^64`: `Q/ε ≥ 2^126` up to the additive `2^22` (the three openings' `2^-128` a query dominate).
-/

open scoped ENNReal NNReal

namespace Soundness5

open SoundPcs5

theorem perm_calls_le : setupPermCalls5 + PcsKS5.VH.verifierPermCalls5 ≤ 2 ^ 64 := by
  decide +kernel

theorem two_inv_pow_mul (a b : ℕ) : (2⁻¹ : ℝ≥0∞) ^ a * 2 ^ (a + b) = 2 ^ b := by
  rw [pow_add, ← mul_assoc, ← ENNReal.inv_pow, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- **The numeric bound**: `ksBound5 Q ≤ (Q + 2^22) · 2^-126 + 2^-378` for `Q ≤ 2^64`. -/
theorem ksBound5_le (Q : ℕ) (hQ : Q ≤ 2 ^ 64) :
    ksBound5 Q ≤ ((Q + 2 ^ 22 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 126 + (2 : ℝ≥0∞)⁻¹ ^ 378 := by
  unfold ksBound5
  refine add_le_add ?_ ?_
  · have h := deployedBound5_le (setupQueries5 + Q) (by unfold setupQueries5; omega)
    refine h.trans (mul_le_mul_left (Nat.cast_le.mpr ?_) _)
    unfold setupQueries5
    omega
  · have hn : setupPermCalls5 + Q + PcsKS5.VH.verifierPermCalls5 ≤ 2 ^ 65 := by
      have := perm_calls_le
      omega
    refine ENNReal.div_le_of_le_mul ?_
    rw [show (508 : ℕ) = 378 + 130 from rfl, two_inv_pow_mul]
    calc ((setupPermCalls5 + Q + PcsKS5.VH.verifierPermCalls5 : ℕ) : ℝ≥0∞) ^ 2
        ≤ ((2 ^ 65 : ℕ) : ℝ≥0∞) ^ 2 := by gcongr
      _ = 2 ^ 130 := by norm_num

end Soundness5

/-- info: 'Soundness5.ksBound5_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Soundness5.ksBound5_le
