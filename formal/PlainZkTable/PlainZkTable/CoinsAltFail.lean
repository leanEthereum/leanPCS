-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: a failed proof of work).
import Zk5FS.OpeningAltPow

/-!
# Every proof-of-work trial failing

`δfail = (1 − 2^-17)^nonceFuel`, the probability that all `nonceFuel = 2^25` ideal trials of the `17`-bit proof of
work fail; **`δfail_le`**: at most `2^-256`, from `(1 − 2^-17)^(2^17) ≤ e^-1 < 1/2`.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM.Parameters Zk5FS.OpeningAlt
open scoped ENNReal

noncomputable section

/-- The failure bound: every proof-of-work trial fails. -/
def δfail : ℝ≥0∞ := (1 - qOk Whir.queryGrindingBits) ^ PcsQuotient.nonceFuel

theorem real_fail : (1 - 1 / (2 : ℝ) ^ 17) ^ (2 ^ 17) ≤ 1 / 2 := by
  have hc : ((2 ^ 17 : ℕ) : ℝ) = (2 : ℝ) ^ 17 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have h := Real.one_sub_div_pow_le_exp_neg (n := 2 ^ 17) (t := 1) (by rw [hc]; norm_num)
  rw [hc] at h
  exact h.trans Real.exp_neg_one_lt_half.le

theorem one_sub_qOk : (1 : ℝ≥0∞) - qOk Whir.queryGrindingBits = ENNReal.ofReal (1 - 1 / (2 : ℝ) ^ 17) := by
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, one_div,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, qOk]
  rfl

/-- **All `2^25` proof-of-work trials fail with probability at most `2^-256`.** -/
theorem δfail_le : δfail ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have hx0 : (0 : ℝ) ≤ 1 - 1 / (2 : ℝ) ^ 17 := by norm_num
  have e1 : δfail = (ENNReal.ofReal ((1 - 1 / (2 : ℝ) ^ 17) ^ (2 ^ 17))) ^ (2 ^ 8) := by
    rw [δfail, one_sub_qOk, ENNReal.ofReal_pow hx0, ← pow_mul]
    rfl
  have e2 : (ENNReal.ofReal (1 / 2)) ^ (2 ^ 8) = ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.inv_pow]
    rfl
  rw [e1, ← e2]
  exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal real_fail) _

end

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.δfail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms δfail_le

end V5zCore.PlainZkTable.CoinsAlt
