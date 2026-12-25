module

public import Pi2.Sound.Openings
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public import Pi2.Sound.PcsSplit
import Pi2.Sound.Bound
import PcsUse.Honest

/-!
# π2's soundness in the recursion

π2 failing is one of its own three openings not extracted (`Pr_openingsBroken_le`, proved: leanPCS's extraction of
the frame's last three openings), a setup whose honest words are not extracted (`2^-119`, charged within the
openings' share of the `2^42` calls), or a challenge in its bad set. **`pi2Sound_of`**: with
`Algebra` (π2's PIOP on the compiled circuit) and the games' two bounds (`Needs`: the setup's honest words extracted,
`setupBound`, proved in `NeedsSetup`; the chain's challenges off their bad sets, `chainBound`, proved in `ChainEnd`),
π2's soundness `Pi2Sound fold cells LeanPcs.pcsExtractor` at `pi2Bound fold Q` (`bounds_le`).
-/

@[expose] public section

open Security

namespace Pi2.Sound

open Spec Spec.Pi2
open Security.Recursion (Setup Adversary StreamCells deployments instanceAt pi2Bound pi2RoundError)

/-- **The setup's bound**: π2's setup's honest words extracted from the setups' own log
(`PcsUse.honest_extracted_of`: π1's commitment's `2^40` calls before π2's, π2's commitment's `2^22` and its honest
opening's `2^31`, `setupCosts`; below `2^-119`), then from the log of the setups and the adversary (no bad step and no
fresh answer in `PcsUse.stableBad`: `PcsUse.capBad_le`, `PcsUse.fresh_le` on their `2^41 + Q` calls). -/
def setupBound (Q : Nat) : Rat := 1 / 2 ^ 119 + ((Q : Rat) + 2 ^ 42) ^ 2 / 2 ^ 318

/-- **The chain's bound**: bad sets of at most `2^29 + 2^18` challenges a call (`Pi2.Sound.chainSum_le`: the rounds
over two words a commitment, `2^29 + 2^14`; the out-of-domain events, `oodB` and `lateB`, below `2^17`; a leaf's start
and the stream's answers), and the collisions. -/
def chainBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 42) * (2 ^ 29 + 2 ^ 18) / 2 ^ 192 + ((Q : Rat) + 2 ^ 42) ^ 2 / 2 ^ 316

/-- **What the games must still bound**, below `2^158` calls, at leanPCS's extractor. -/
structure Needs (fold : Fold) (bad : BadSets) : Prop where
  /-- π2's setup's honest words are what leanPCS's extractor reads under its commitment. -/
  setup : ∀ d ∈ deployments fold, ∀ (program : Spec.KeccakVm.Program) (adversary : Adversary) (Q : Nat),
    Budget adversary Q → Q < 2 ^ 158 →
    Rpm.Pr (Rpm.run (experimentF fold d program adversary)) (SetupNotExtracted d) ≤ setupBound Q
  /-- The chain's challenges miss their bad sets, the words extracted at the roots before them. -/
  chain : ∀ d ∈ deployments fold, ∀ (program : Spec.KeccakVm.Program) (adversary : Adversary) (Q : Nat),
    Budget adversary Q → Q < 2 ^ 158 →
    Rpm.Pr (Rpm.run (experimentF fold d program adversary)) (ChainHit LeanPcs.pcsExtractor fold bad d) ≤
      chainBound Q

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- **The three bounds add up below `pi2Bound`**: the setup's constant `2^-119` within the openings' share of the
`2^42` calls (their `2^41 + 2^20` calls at `3 / 2^160` leave `3 · (2^41 − 2^20) / 2^160 ≥ 2^41 / 2^160`). -/
theorem bounds_le (fold : Fold) (Q : Nat) :
    3 * Security.LeanPcs.extractionBound (2 ^ 41 + Q + (2 ^ 6 + 16 * LeanPcs.verifierCallBound)) + setupBound Q +
      chainBound Q ≤ pi2Bound fold Q := by
  have hr := roundError_ge fold
  have hq : (0 : Rat) ≤ Q := Nat.cast_nonneg _
  set A : Rat := (Q : Rat) + 2 ^ 42 with hA
  have hA0 : (0 : Rat) ≤ A := by rw [hA]; positivity
  have hE : 3 * Security.LeanPcs.extractionBound (2 ^ 41 + Q + (2 ^ 6 + 16 * LeanPcs.verifierCallBound)) +
      1 / 2 ^ 119 ≤ 3 * A / 2 ^ 160 + 3 * A ^ 2 / 2 ^ 319 := by
    unfold Security.LeanPcs.extractionBound LeanPcs.verifierCallBound
    set Y : Rat := ((2 ^ 41 + Q + (2 ^ 6 + 16 * (2 ^ 15 - 2)) : Nat) : Rat) + 2 ^ 15 with hY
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
  have h1 : A * (2 ^ 29 + 2 ^ 18) / 2 ^ 192 ≤ A * pi2RoundError fold := by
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

/-- **π2's soundness in the recursion**, from `Algebra` and the games' two remaining bounds. -/
theorem pi2Sound_of {fold : Fold} {cells : StreamCells} {bad : BadSets} (alg : Algebra fold cells bad)
    (needs : Needs fold bad) : Pi2Sound fold cells LeanPcs.pcsExtractor := by
  intro d hd program adversary Q hb
  by_cases hQ : Q < 2 ^ 158
  · rw [Pr_traced (fun st ↦ alg.shaped hd st)]
    refine (PcsUse.Pr_run_le_of_always (always_readsOk fold d program adversary)
      (q := fun o ↦ (OpeningsBroken d o ∨ SetupNotExtracted d o) ∨ ChainHit LeanPcs.pcsExtractor fold bad d o)
      fun o hok h ↦ (fails_imp alg hd hok h).imp_left (pcsBreak_imp alg hd)).trans ?_
    refine (PcsUse.Pr_or_le _ _ _).trans ((add_le_add (PcsUse.Pr_or_le _ _ _) le_rfl).trans ?_)
    exact (add_le_add (add_le_add (Pr_openingsBroken_le (fun st ↦ alg.shaped hd st) program adversary hb)
      (needs.setup d hd program adversary Q hb hQ)) (needs.chain d hd program adversary Q hb hQ)).trans
      (bounds_le fold Q)
  · exact (PcsUse.Honest.Pr_le_one _ _).trans (one_le_pi2Bound fold hQ)

end Pi2.Sound

end
