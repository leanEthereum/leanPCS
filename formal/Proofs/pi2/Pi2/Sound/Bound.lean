module

public import Pi2.Sound.Core
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# π2 failing, off two events

π2 failing is a leanPCS break or a challenge in its bad set (`fails_imp`); probabilities add
(`PcsUse.Pr_or_le`) and are at most one (`PcsUse.Honest.Pr_le_one`); from `2^149` calls on, `pi2Bound` is at
least one (`one_le_pi2Bound`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec Spec.Pi2
open Security.Recursion (Setup Adversary StreamCells deployments instanceAt pi2Bound pi2RoundError)

/-- π2's round error is at least `(2^43 + 2^41) / 2^192`. -/
theorem roundError_ge (fold : Fold) : (2 ^ 43 + 2 ^ 41) / 2 ^ 192 ≤ pi2RoundError fold := by
  cases fold <;> norm_num [pi2RoundError]

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- From `2^149` calls on, `pi2Bound` is at least one. -/
theorem one_le_pi2Bound (fold : Fold) {Q : Nat} (hQ : ¬ Q < 2 ^ 149) : 1 ≤ pi2Bound fold Q := by
  have hQ' : (2 : Rat) ^ 149 ≤ Q := by exact_mod_cast Nat.le_of_not_lt hQ
  unfold pi2Bound
  have hr : 1 / 2 ^ 149 ≤ pi2RoundError fold := by cases fold <;> norm_num [pi2RoundError]
  have hA : (2 : Rat) ^ 149 ≤ (Q : Rat) + 2 ^ 42 := by linarith [(by positivity : (0 : Rat) ≤ 2 ^ 42)]
  have h1 : 1 ≤ ((Q : Rat) + 2 ^ 42) * (pi2RoundError fold + 3 / 2 ^ 160) :=
    calc (1 : Rat) = 2 ^ 149 * (1 / 2 ^ 149) := by norm_num
      _ ≤ ((Q : Rat) + 2 ^ 42) * (pi2RoundError fold + 3 / 2 ^ 160) :=
        mul_le_mul hA (by linarith [(by positivity : (0 : Rat) ≤ 3 / 2 ^ 160)]) (by positivity) (by positivity)
  have h2 : 0 ≤ ((Q : Rat) + 2 ^ 42) ^ 2 / 2 ^ 315 := by positivity
  linarith

/-- **π2 failing is one of the two events**, on an outcome whose reads are the verifier's. -/
theorem fails_imp {fold : Fold} {cells : StreamCells} {bad : BadSets} (alg : Algebra fold cells bad)
    {d : Spec.Recursion.Deployment} (hd : d ∈ deployments fold) {o : OutcomeF} (hok : ReadsOk fold d o)
    (h : Pi2Fails cells LeanPcs.pcsExtractor d o.coarse) :
    PcsBreak LeanPcs.pcsExtractor fold d o ∨ ChainHit LeanPcs.pcsExtractor fold bad d o := by
  obtain ⟨hacc, ⟨st, R, hst, hR, hdecl⟩, hng⟩ := h
  obtain ⟨v, hv⟩ := viewed_of_accepted hacc hok
  have hv' := hv
  obtain ⟨hs, -, -, -, hreads, -⟩ := hv'
  have hst' : st = v.st := by
    have : o.coarse.setup = some v.st := hs
    rw [hst] at this
    exact Option.some.inj this
  have hR' : R = v.reduced := by
    have : o.coarse.reduced = some v.reduced := by
      simp [OutcomeF.coarse, TraceOutcome.reduced, hreads, ReadsF.coarse]
    rw [hR] at this
    exact Option.some.inj this
  subst hst' hR'
  by_cases hc : ClaimsHold LeanPcs.pcsExtractor d o.log v
  · right
    by_contra hnc
    refine hng (good_of alg hd hv hc fun W Q hW hQ hb ↦ hnc ⟨hacc, v, W, Q, hv, hW, hQ, hb⟩)
  · exact Or.inl ⟨hacc, v, hv, hdecl, hc⟩

end Pi2.Sound

end
