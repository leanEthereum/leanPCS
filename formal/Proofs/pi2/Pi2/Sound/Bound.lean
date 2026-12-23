module

public import Pi2.Sound.Core
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# π2's soundness in the recursion, from two bounds

`Needs fold bad`: the two events of `Pi2.Sound.Core` have probability at most `pcsBound Q` (leanPCS's extraction of
π2's three or four claims, and the setup's honest words: `PcsUse`) and `chainBound Q` (a challenge in its bad set,
the bad sets of at most `2^43` challenges a call: `PcsUse.Fs`, `PcsUse.Stable`), below `2^128` calls.
**`pi2Sound_of`**: with `Algebra`, π2's soundness (`Pi2Sound fold cells LeanPcs.pcsExtractor`): π2 failing is one of
the two events (`fails_imp`), and `pcsBound + chainBound ≤ pi2Bound` (`bounds_le`); from `2^128` calls on, `pi2Bound`
is at least one.
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics Spec.Pi2
open Security.Recursion (Setup Adversary StreamCells deployments instanceAt pi2Bound pi2RoundError)

/-- **leanPCS's bound**: the extraction of π2's claims, four at most, and the setup's honest words. -/
def pcsBound (Q : Nat) : Rat := 4 * LeanPcs.extractionBound (Q + 2 ^ 33) + ((Q : Rat) + 2 ^ 33) / 2 ^ 158

/-- **The chain's bound**: bad sets of at most `2^43` challenges a call, and the transcript's collisions. -/
def chainBound (Q : Nat) : Rat := ((Q : Rat) + 2 ^ 33) / 2 ^ 149 + ((Q : Rat) + 2 ^ 33) ^ 2 / 2 ^ 256

/-- **What the games must bound**, below `2^128` calls, at leanPCS's extractor. -/
structure Needs (fold : Fold) (bad : BadSets) : Prop where
  pcs : ∀ d ∈ deployments fold, ∀ (program : Spec.KeccakVm.Program) (adversary : Adversary) (Q : Nat),
    Budget adversary Q → Q < 2 ^ 128 →
    Rpm.Pr (Rpm.run (experimentF fold d program adversary)) (PcsBreak LeanPcs.pcsExtractor fold d) ≤ pcsBound Q
  chain : ∀ d ∈ deployments fold, ∀ (program : Spec.KeccakVm.Program) (adversary : Adversary) (Q : Nat),
    Budget adversary Q → Q < 2 ^ 128 →
    Rpm.Pr (Rpm.run (experimentF fold d program adversary)) (ChainHit LeanPcs.pcsExtractor fold bad d) ≤
      chainBound Q

/-- **The union bound.** -/
theorem Pr_or_le {α : Type} (c : Rpm.Coins α) (p q : α → Prop) :
    Rpm.Pr c (fun a ↦ p a ∨ q a) ≤ Rpm.Pr c p + Rpm.Pr c q := by
  induction c with
  | pure a =>
    simp only [Rpm.Pr_pure]
    split_ifs <;> simp_all
  | query n k ih =>
    rw [Rpm.Pr_query, Rpm.Pr_query, Rpm.Pr_query, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [List.sum_ofFn, List.sum_ofFn, List.sum_ofFn, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ ih i

/-- **A probability is at most one.** -/
theorem Pr_le_one {α : Type} (c : Rpm.Coins α) (p : α → Prop) : Rpm.Pr c p ≤ 1 := by
  induction c with
  | pure a =>
    simp only [Rpm.Pr_pure]
    split_ifs <;> norm_num
  | query n k ih =>
    rw [Rpm.Pr_query, div_le_one (by positivity), List.sum_ofFn]
    calc ∑ i, Rpm.Pr (k i) p ≤ ∑ _i : Fin (n + 1), (1 : Rat) := Finset.sum_le_sum fun i _ ↦ ih i
      _ = (n : Rat) + 1 := by simp

theorem roundError_ge (fold : Fold) : 2 ^ 43 / 2 ^ 192 ≤ pi2RoundError fold := by
  cases fold <;> norm_num [pi2RoundError]

set_option exponentiation.threshold 1024 in
/-- **The two bounds add up below `pi2Bound`.** -/
theorem bounds_le (fold : Fold) (Q : Nat) : pcsBound Q + chainBound Q ≤ pi2Bound fold Q := by
  have hr := roundError_ge fold
  unfold pcsBound chainBound pi2Bound LeanPcs.extractionBound
  have hq : (0 : Rat) ≤ Q := Nat.cast_nonneg _
  push_cast
  have h1 : ((Q : Rat) + 2 ^ 33) * (2 ^ 43 / 2 ^ 192) ≤ ((Q : Rat) + 2 ^ 33) * pi2RoundError fold :=
    mul_le_mul_of_nonneg_left hr (by positivity)
  nlinarith

/-- From `2^128` calls on, `pi2Bound` is at least one. -/
theorem one_le_pi2Bound (fold : Fold) {Q : Nat} (hQ : ¬ Q < 2 ^ 128) : 1 ≤ pi2Bound fold Q := by
  have hQ' : (2 : Rat) ^ 128 ≤ Q := by exact_mod_cast Nat.le_of_not_lt hQ
  unfold pi2Bound
  have hr : 0 ≤ pi2RoundError fold := by cases fold <;> norm_num [pi2RoundError]
  have h2 : 1 ≤ ((Q : Rat) + 2 ^ 33) ^ 2 / 2 ^ 255 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h3 : 0 ≤ ((Q : Rat) + 2 ^ 33) * (pi2RoundError fold + 1 / 2 ^ 156) := by positivity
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

/-- **π2's soundness in the recursion**, from `Algebra` and the games' two bounds. -/
theorem pi2Sound_of {fold : Fold} {cells : StreamCells} {bad : BadSets} (alg : Algebra fold cells bad)
    (needs : Needs fold bad) : Pi2Sound fold cells LeanPcs.pcsExtractor := by
  intro d hd program adversary Q hb
  by_cases hQ : Q < 2 ^ 128
  · rw [Pr_traced (fun st ↦ alg.shaped hd st)]
    refine (PcsUse.Pr_run_le_of_always (always_readsOk fold d program adversary)
      (q := fun o ↦ PcsBreak LeanPcs.pcsExtractor fold d o ∨ ChainHit LeanPcs.pcsExtractor fold bad d o)
      fun o hok h ↦ fails_imp alg hd hok h).trans ?_
    refine (Pr_or_le _ _ _).trans ?_
    exact (add_le_add (needs.pcs d hd program adversary Q hb hQ) (needs.chain d hd program adversary Q hb hQ)).trans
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
