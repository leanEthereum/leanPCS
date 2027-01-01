module

public import Chain.Sound.ChainEnd
public import Chain.Sound.Checks
public import Pi2.Sound.End
import PcsUse.Honest

/-!
# π2's soundness on a target

This file generalizes `Pi2.Sound.End` to a target. The evaluated check at every first setup commitment gives π2's
soundness on the target (`pi2Sound_of_checks`).
-/

open LeanPCS

@[expose] public section

open Security

namespace Chain.Target

open Spec Spec.Pi2 Pi2.Sound
open LeanPCS.Security.Middle (Budget FrameAdversary probability)

variable {T : Target}

variable (T) in
/-- What the games must still bound, below `2^158` calls, at leanPCS's extractor. -/
structure Needs (bad : BadSets) : Prop where
  /-- π2's setup's honest words are what leanPCS's extractor reads under its commitment. -/
  setup : ∀ (a : FrameAdversary) (Q : Nat), Budget a Q → Q < 2 ^ 158 →
    Rpm.Pr (Rpm.run (T.experimentF a)) T.SetupNotExtracted ≤ setupBound Q
  /-- The chain's challenges miss their bad sets, with the words extracted at the roots before them. -/
  chain : T.NeedsChain bad

/-- π2's soundness on the target follows from the algebra and the games' two remaining bounds. -/
theorem pi2Sound_of {bad : BadSets} (alg : T.Algebra bad) (needs : T.Needs bad) :
    T.Pi2Sound LeanPcs.pcsExtractor := by
  intro a Q hb
  unfold probability
  by_cases hQ : Q < 2 ^ 158
  · rw [T.Pr_traced alg.shaped]
    refine (PcsUse.Pr_run_le_of_always (T.always_readsOk a)
      (q := fun o ↦ (T.OpeningsBroken o ∨ T.SetupNotExtracted o) ∨ T.ChainHit LeanPcs.pcsExtractor bad o)
      fun o hok h ↦ (fails_imp alg hok h).imp_left (pcsBreak_imp alg)).trans ?_
    refine (PcsUse.Pr_or_le _ _ _).trans ((add_le_add (PcsUse.Pr_or_le _ _ _) le_rfl).trans ?_)
    exact (add_le_add (add_le_add (Pr_openingsBroken_le alg.shaped a hb) (needs.setup a Q hb hQ))
      (needs.chain a Q hb hQ)).trans (bounds_le T.fold Q)
  · exact (PcsUse.Honest.Pr_le_one _ _).trans (one_le_pi2Bound T.fold hQ)

/-- `Needs` follows from the algebra, with its setup part proved, and the chain's bound. -/
theorem needs_of {bad : BadSets} (alg : T.Algebra bad) (chain : T.NeedsChain bad) : T.Needs bad :=
  ⟨T.needs_setup fun root ↦ alg.hLogN ⟨root, default, []⟩, chain⟩

/-- π2's soundness on the target follows from the evaluated check at every first setup commitment. -/
theorem pi2Sound_of_checks (T : Target) (h : ∀ c, T.setupCheck c = true) : T.Pi2Sound LeanPcs.pcsExtractor :=
  have alg := algebra_holds (checks_of h)
  pi2Sound_of alg (needs_of alg (needsChain fun root ↦ alg.hLogN ⟨root, default, []⟩))

end Chain.Target

end
