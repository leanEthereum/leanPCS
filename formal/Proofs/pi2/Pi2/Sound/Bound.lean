module

public import Pi2.Sound.Core
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# π2's round error and its bound at many calls

π2's round error is at least `(2^29 + 2^15) / 2^192` (`roundError_ge`); from `2^158` calls on, `pi2Bound` is at least
one (`one_le_pi2Bound`).
-/

open LeanPCS

@[expose] public section

namespace Pi2.Sound

open Spec Spec.Pi2
open LeanPCS.Security.Recursion (pi2Bound pi2RoundError)

/-- π2's round error is `(2^29 + 2^15) / 2^192`. -/
theorem roundError_ge (fold : Fold) : (2 ^ 29 + 2 ^ 15) / 2 ^ 192 ≤ pi2RoundError fold := by
  cases fold <;> norm_num [pi2RoundError]

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- From `2^158` calls on, `pi2Bound` is at least one: its quadratic term. -/
theorem one_le_pi2Bound (fold : Fold) {Q : Nat} (hQ : ¬ Q < 2 ^ 158) : 1 ≤ pi2Bound fold Q := by
  have hQ' : (2 : Rat) ^ 158 ≤ Q := by exact_mod_cast Nat.le_of_not_lt hQ
  unfold pi2Bound
  have hr : 0 ≤ pi2RoundError fold := by cases fold <;> norm_num [pi2RoundError]
  have hA : (2 : Rat) ^ 158 ≤ (Q : Rat) + 2 ^ 42 := by linarith [(by positivity : (0 : Rat) ≤ 2 ^ 42)]
  have h1 : 0 ≤ ((Q : Rat) + 2 ^ 42) * (pi2RoundError fold + 3 / 2 ^ 160) := by positivity
  have h2 : 1 ≤ ((Q : Rat) + 2 ^ 42) ^ 2 / 2 ^ 315 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    calc (2 : Rat) ^ 315 ≤ (2 ^ 158) ^ 2 := by norm_num
      _ ≤ ((Q : Rat) + 2 ^ 42) ^ 2 := pow_le_pow_left₀ (by positivity) hA 2
  linarith

end Pi2.Sound

end
