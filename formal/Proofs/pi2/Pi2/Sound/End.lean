module

public import Pi2.Sound.Openings
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public import Pi2.Sound.PcsSplit
import Pi2.Sound.Bound
import PcsUse.Honest

/-!
# π2's soundness bound, term by term

π2 failing is one of its own three openings not extracted (leanPCS's extraction of the frame's last three openings),
a setup whose honest words are not extracted (`setupBound`: `2^-119`, charged within the openings' share of the `2^42`
calls), or a challenge in its bad set (`chainBound`). **`bounds_le`**: the three terms add up below `pi2Bound fold Q`.
-/

open LeanPCS

@[expose] public section

open Security

namespace Pi2.Sound

open Spec Spec.Pi2
open LeanPCS.Security.Recursion (Setup Adversary pi2Bound pi2RoundError)

/-- **The setup's bound**: π2's setup's honest words extracted from the setups' own log (`PcsUse.honest_extracted_of`:
the first commitment's `2^40` calls before π2's, π2's commitment's `2^22` and its honest opening's `2^31`, `setupCosts`;
below `2^-119`), then from the log of the setups and the adversary (no bad step and no fresh answer in
`PcsUse.stableBad`: `PcsUse.capBad_le`, `PcsUse.fresh_le` on their `2^41 + Q` calls). -/
def setupBound (Q : Nat) : Rat := 1 / 2 ^ 119 + ((Q : Rat) + 2 ^ 42) ^ 2 / 2 ^ 318

/-- **The chain's bound**: bad sets of at most `2^29 + 2^15` challenges a call (`Pi2.Sound.chainSum_le`: the rounds
over two words a commitment, `2^29 + 2^14`; a leaf's start and the stream's answers), and the collisions. -/
def chainBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 42) * (2 ^ 29 + 2 ^ 15) / 2 ^ 192 + ((Q : Rat) + 2 ^ 42) ^ 2 / 2 ^ 316

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- **The three bounds add up below `pi2Bound`**: the setup's constant `2^-119` within the openings' share of the
`2^42` calls (their `2^41 + 2^22` calls at `3 / 2^160` leave `3 · (2^41 − 2^22) / 2^160 ≥ 2^41 / 2^160`). -/
theorem bounds_le (fold : Fold) (Q : Nat) :
    3 * Security.LeanPcs.extractionBound (2 ^ 41 + Q + (2 ^ 6 + 64 * LeanPcs.verifierCallBound)) + setupBound Q +
      chainBound Q ≤ pi2Bound fold Q := by
  have hr := roundError_ge fold
  have hq : (0 : Rat) ≤ Q := Nat.cast_nonneg _
  set A : Rat := (Q : Rat) + 2 ^ 42 with hA
  have hA0 : (0 : Rat) ≤ A := by rw [hA]; positivity
  have hE : 3 * Security.LeanPcs.extractionBound (2 ^ 41 + Q + (2 ^ 6 + 64 * LeanPcs.verifierCallBound)) +
      1 / 2 ^ 119 ≤ 3 * A / 2 ^ 160 + 3 * A ^ 2 / 2 ^ 319 := by
    unfold Security.LeanPcs.extractionBound LeanPcs.verifierCallBound
    set Y : Rat := ((2 ^ 41 + Q + (2 ^ 6 + 64 * (2 ^ 15 - 2)) : Nat) : Rat) + 2 ^ 15 with hY
    have hY0 : 0 ≤ Y := by rw [hY]; positivity
    have hYA : 3 * Y + 2 ^ 41 ≤ 3 * A := by rw [hY, hA]; push_cast; norm_num; linarith
    have hY2 : 3 * Y ^ 2 ≤ 3 * A ^ 2 := by
      have := pow_le_pow_left₀ hY0 (by linarith [hYA, (by positivity : (0 : Rat) ≤ 2 ^ 41)] : Y ≤ A) 2
      linarith
    have e : 3 * (Y / 2 ^ 160 + Y ^ 2 / 2 ^ 319) + 1 / 2 ^ 119 = (3 * Y + 2 ^ 41) / 2 ^ 160 + 3 * Y ^ 2 / 2 ^ 319 := by
      ring
    rw [e]
    exact add_le_add (div_le_div_of_nonneg_right hYA (by positivity))
      (div_le_div_of_nonneg_right hY2 (by positivity))
  have h1 : A * (2 ^ 29 + 2 ^ 15) / 2 ^ 192 ≤ A * pi2RoundError fold := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hr hA0
  have hmul : A * (pi2RoundError fold + 3 / 2 ^ 160) = A * pi2RoundError fold + 3 * A / 2 ^ 160 := by ring
  unfold setupBound chainBound pi2Bound
  rw [← hA, hmul]
  have hsq : 3 * A ^ 2 / 2 ^ 319 + A ^ 2 / 2 ^ 318 + A ^ 2 / 2 ^ 316 ≤ A ^ 2 / 2 ^ 315 := by
    have e : A ^ 2 / 2 ^ 315 - (3 * A ^ 2 / 2 ^ 319 + A ^ 2 / 2 ^ 318 + A ^ 2 / 2 ^ 316) =
        A ^ 2 * (1 / 2 ^ 315 - 3 / 2 ^ 319 - 1 / 2 ^ 318 - 1 / 2 ^ 316) := by ring
    have hc : (0 : Rat) ≤ 1 / 2 ^ 315 - 3 / 2 ^ 319 - 1 / 2 ^ 318 - 1 / 2 ^ 316 := by norm_num
    linarith [mul_nonneg (sq_nonneg A) hc]
  linarith [hE, h1, hsq]

end Pi2.Sound

end
