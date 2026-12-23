module

public import Pi2.Sound.Core
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# π2 failing, off two events

π2 failing is a leanPCS break or a challenge in its bad set (`fails_imp`); probabilities add (`Pr_or_le`) and are at
most one (`Pr_le_one`); from `2^128` calls on, `pi2Bound` is at least one (`one_le_pi2Bound`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics Spec.Pi2
open Security.Recursion (Setup Adversary StreamCells deployments instanceAt pi2Bound pi2RoundError)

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

theorem roundError_ge (fold : Fold) : (2 ^ 43 + 2 ^ 41) / 2 ^ 192 ≤ pi2RoundError fold := by
  cases fold <;> norm_num [pi2RoundError]

/-- From `2^128` calls on, `pi2Bound` is at least one. -/
theorem one_le_pi2Bound (fold : Fold) {Q : Nat} (hQ : ¬ Q < 2 ^ 128) : 1 ≤ pi2Bound fold Q := by
  have hQ' : (2 : Rat) ^ 128 ≤ Q := by exact_mod_cast Nat.le_of_not_lt hQ
  unfold pi2Bound
  have hr : 0 ≤ pi2RoundError fold := by cases fold <;> norm_num [pi2RoundError]
  have h2 : 1 ≤ ((Q : Rat) + 2 ^ 42) ^ 2 / 2 ^ 255 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h3 : 0 ≤ ((Q : Rat) + 2 ^ 42) * (pi2RoundError fold + 1 / 2 ^ 156) := by positivity
  have h4 : (0 : Rat) ≤ 1 / 2 ^ 96 := by positivity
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

/-- info: 'Pi2.Sound.fails_imp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.fails_imp

end
