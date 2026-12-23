module

public import Pi2.Sound.Openings
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# π2's soundness in the recursion

π2 failing is an opening not extracted (`Pr_openingsBroken_le`, proved: leanPCS's extraction of the frame's
openings), a setup whose honest words are not extracted, or a challenge in its bad set. **`pi2Sound_of`**: with
`Algebra` (π2's PIOP on the compiled circuit) and the games' two bounds still taken (`Needs`: the setup's honest words
extracted, `setupBound`; the chain's challenges off their bad sets, `chainBound`), π2's soundness
`Pi2Sound fold cells LeanPcs.pcsExtractor` at `pi2Bound fold Q` (`bounds_le`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics Spec.Pi2
open Security.Recursion (Setup Adversary StreamCells deployments instanceAt pi2Bound pi2RoundError)

/-- **The setup's bound**: the honest words of π2's setup extracted (`PcsUse.honest_extracted`'s form, the setups'
`2^41` calls and the honest opening's `2^60` added). -/
def setupBound (Q : Nat) : Rat :=
  LeanPcs.completenessBound (Q + 2 ^ 42) + LeanPcs.extractionBound (Q + 2 ^ 62) + 1 / 2 ^ 180

/-- **The chain's bound**: bad sets of at most `2^43` challenges a call, and the transcript's collisions. -/
def chainBound (Q : Nat) : Rat := ((Q : Rat) + 2 ^ 42) / 2 ^ 149 + ((Q : Rat) + 2 ^ 42) ^ 2 / 2 ^ 256

/-- **What the games must still bound**, below `2^128` calls, at leanPCS's extractor. -/
structure Needs (fold : Fold) (bad : BadSets) : Prop where
  /-- π2's setup's honest words are what leanPCS's extractor reads under its commitment. -/
  setup : ∀ d ∈ deployments fold, ∀ (program : Spec.KeccakVm.Program) (adversary : Adversary) (Q : Nat),
    Budget adversary Q → Q < 2 ^ 128 →
    Rpm.Pr (Rpm.run (experimentF fold d program adversary)) (SetupNotExtracted d) ≤ setupBound Q
  /-- The chain's challenges miss their bad sets, the words extracted at the roots before them. -/
  chain : ∀ d ∈ deployments fold, ∀ (program : Spec.KeccakVm.Program) (adversary : Adversary) (Q : Nat),
    Budget adversary Q → Q < 2 ^ 128 →
    Rpm.Pr (Rpm.run (experimentF fold d program adversary)) (ChainHit LeanPcs.pcsExtractor fold bad d) ≤
      chainBound Q

set_option exponentiation.threshold 1024 in
/-- **The three bounds add up below `pi2Bound`.** -/
theorem bounds_le (fold : Fold) (Q : Nat) :
    16 * LeanPcs.extractionBound (2 ^ 41 + Q + (2 ^ 6 + 16 * LeanPcs.verifierCallBound)) + setupBound Q +
      chainBound Q ≤ pi2Bound fold Q := by
  have hr := roundError_ge fold
  have hq : (0 : Rat) ≤ Q := Nat.cast_nonneg _
  set A : Rat := (Q : Rat) + 2 ^ 42 with hA
  have hA0 : (2 : Rat) ^ 42 ≤ A := by rw [hA]; linarith
  have h1 : A * ((2 ^ 43 + 2 ^ 41) / 2 ^ 192) ≤ A * pi2RoundError fold := mul_le_mul_of_nonneg_left hr (by positivity)
  unfold setupBound chainBound pi2Bound LeanPcs.extractionBound LeanPcs.completenessBound LeanPcs.verifierCallBound
  rw [← hA]
  push_cast
  have e1 : ((2 : Rat) ^ 41 + Q + (2 ^ 6 + 16 * (2 ^ 15 - 2)) + 2 ^ 15) ≤ A := by rw [hA]; norm_num; linarith
  have e2 : ((Q : Rat) + 2 ^ 42 + 2 ^ 52) ≤ 2 ^ 11 * A := by rw [hA]; nlinarith
  have e3 : ((Q : Rat) + 2 ^ 42 + 2 ^ 82) ≤ 2 ^ 41 * A := by rw [hA]; nlinarith
  have e4 : ((Q : Rat) + 2 ^ 62 + 2 ^ 15) ≤ A + 2 ^ 63 := by rw [hA]; linarith
  have s1 : (2 ^ 41 + Q + (2 ^ 6 + 16 * (2 ^ 15 - 2)) + 2 ^ 15 : Rat) ^ 2 ≤ A ^ 2 :=
    pow_le_pow_left₀ (by positivity) e1 2
  have s2 : ((Q : Rat) + 2 ^ 42 + 2 ^ 82) ^ 2 ≤ (2 ^ 41 * A) ^ 2 := pow_le_pow_left₀ (by positivity) e3 2
  have s3 : ((Q : Rat) + 2 ^ 62 + 2 ^ 15) ^ 2 ≤ (A + 2 ^ 63) ^ 2 := pow_le_pow_left₀ (by positivity) e4 2
  nlinarith [s1, s2, s3, e1, e2, e4, h1, sq_nonneg A, mul_pos (show (0 : Rat) < 2 ^ 42 by norm_num)
    (show (0 : Rat) < 2 ^ 42 by norm_num)]

/-- **π2's soundness in the recursion**, from `Algebra` and the games' two remaining bounds. -/
theorem pi2Sound_of {fold : Fold} {cells : StreamCells} {bad : BadSets} (alg : Algebra fold cells bad)
    (needs : Needs fold bad) : Pi2Sound fold cells LeanPcs.pcsExtractor := by
  intro d hd program adversary Q hb
  by_cases hQ : Q < 2 ^ 128
  · rw [Pr_traced (fun st ↦ alg.shaped hd st)]
    refine (PcsUse.Pr_run_le_of_always (always_readsOk fold d program adversary)
      (q := fun o ↦ (OpeningsBroken d o ∨ SetupNotExtracted d o) ∨ ChainHit LeanPcs.pcsExtractor fold bad d o)
      fun o hok h ↦ (fails_imp alg hd hok h).imp_left (pcsBreak_imp alg hd)).trans ?_
    refine (Pr_or_le _ _ _).trans ((add_le_add (Pr_or_le _ _ _) le_rfl).trans ?_)
    exact (add_le_add (add_le_add (Pr_openingsBroken_le (fun st ↦ alg.shaped hd st) program adversary hb)
      (needs.setup d hd program adversary Q hb hQ)) (needs.chain d hd program adversary Q hb hQ)).trans
      (bounds_le fold Q)
  · exact (Pr_le_one _ _).trans (one_le_pi2Bound fold hQ)

end Pi2.Sound

/-- info: 'Pi2.Sound.bounds_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.bounds_le

/-- info: 'Pi2.Sound.pi2Sound_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.pi2Sound_of

end
