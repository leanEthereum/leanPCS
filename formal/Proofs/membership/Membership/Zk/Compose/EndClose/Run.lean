-- New here: the honest run of `hybT2` is good where its challenges are, by the algebra.
module

public import Membership.Zk.Compose.EndClose.Algebra

/-!
# The honest run's challenges

`HonestRun` (`Close.lean`) asks that the run of `hybT2` up to the verifier's claims be good (`RunGoodS`). By the
algebra (`claims_good`, given the evaluated `wiringCheck`), it is wherever its challenges are (`ChallengesGood`): the
decision is constant, or `α ∉ alphaBad`, `s ∉ K`, and the verifier's claims are `claimsAt` at the prover's `α` and `s`
and the revealed values (the verifier recomputes the prover's challenges and finds no degenerate one).

* `mem_support_preA`: every run's columns are the witness's with some padding words, and its revealed values theirs;
* **`honestRun_of`**: `HonestRun` from `HonestChallenges`, the challenges' statement, and `wiringCheck`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)
open scoped ENNReal

/-- **The run's challenges are good**: the decision is constant, or `α ∉ alphaBad`, `s ∉ K`, and the verifier's
claims are `claimsAt` at the prover's `α` and `s` (some `t`, `r`) and the revealed values. -/
def ChallengesGood (x : Run) : Prop :=
  IsConst x.g ∨ (x.m.alpha ∉ Membership.Completeness.alphaBad ∧ x.m.s ∉ Set.range (algebraMap K E) ∧
    ∃ (t r : E) (cm : Commitments) (cl : Claims), x.r = some (cm, cl) ∧
      claimsAt logRows x.g.1.1.words x.m.alpha x.m.s t r (x.revealed.getD 0 0) (x.revealed.getD 1 0)
        (x.revealed.getD 2 0) (x.revealed.getD 3 0) (x.revealed.getD 4 0) = some cl)

/-- **The honest run's challenges are good, but rarely.** After a first phase in scope of at most `Q` calls, the run
of `hybT2` up to the verifier's claims (`preAWith wCommitLazy`) has good challenges (`ChallengesGood`) except with
probability `runError Q`. Argued, not proved: each challenge is a fresh answer of the indifferentiability simulator
(`α` after `W`'s fresh planted root, `s` after `T`'s, `t` after the fresh chain state `s` leaves), and lands in its
degenerate set (`alphaBad`, `K`, the roots of `claimsAt`'s factors: `Completeness.card_alphaBadC_le`,
`card_sBad_le`) rarely; the verifier's recomputation of `α` and `s` calls `π` at the prover's inputs, edges of the
simulator, answered as before. -/
def HonestChallenges : Prop :=
  ∀ (start : OracleComp ESpec GoodStart) (Q : Nat), StartBudget start (fun s ↦ s.1.2.2) Q →
    Pr{let x ← runRom (simulateQ (lazyImpl plainBase) (preAWith wCommitLazy start))}[¬ ChallengesGood x] ≤
      ENNReal.ofReal (runError Q)

/-- The revealed values are five. -/
theorem revealedAt_five (index : Index) (uC vC : Array K) (s : E) :
    revealedAt index uC vC s = [(revealedAt index uC vC s).getD 0 0, (revealedAt index uC vC s).getD 1 0,
      (revealedAt index uC vC s).getD 2 0, (revealedAt index uC vC s).getD 3 0,
      (revealedAt index uC vC s).getD 4 0] := by
  simp [revealedAt]

/-- **A run's shape**: its columns are the witness's with some padding words, its revealed values theirs at `s`. -/
def RunShape (x : Run) : Prop :=
  (∃ pad : List K, x.cols = columnsFrom x.g.1.2.1 pad.toArray) ∧
    x.revealed = revealedAt deployedIndex x.cols.uC x.cols.vC x.m.s

section W

attribute [local instance] wZkLayout

/-- **Every run of `preAWith` has the shape.** -/
theorem mem_support_preA (wc : WCommit) (start : OracleComp ESpec GoodStart) {σ : RomSim} {c : RomCache}
    {z : (Run × RomSim) × RomCache} (hz : z ∈ support (runR (preAWith wc start) σ c)) : RunShape z.1.1 := by
  simp only [preAWith, runR_bind, runR_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨_, -, _, -, p, -, _, -, _, -, rfl⟩ := hz
  exact ⟨⟨p.1.1, rfl⟩, rfl⟩

end W

/-- **A run of the shape with good challenges is good**, given the evaluated `wiringCheck`. -/
theorem runGoodS_of (hW : Membership.Completeness.wiringCheck = true) {x : Run} (hs : RunShape x)
    (hc : ChallengesGood x) : RunGoodS x := by
  rcases hc with hc | ⟨hα, hsK, t, r, cm, cl, hr, hcl⟩
  · exact ⟨Or.inl hc, Or.inl hc⟩
  refine ⟨?_, Or.inr hsK⟩
  by_cases hconst : IsConst x.g
  · exact Or.inl hconst
  have hrel : Relation x.g.1.1 x.g.1.2.1 := by
    rcases x.g.2 with h | h
    · exact h.1
    · exact absurd h hconst
  obtain ⟨⟨pad, hcols⟩, hrev⟩ := hs
  have hrv : revealedAt deployedIndex (columnsFrom x.g.1.2.1 pad.toArray).uC
      (columnsFrom x.g.1.2.1 pad.toArray).vC x.m.s =
      [x.revealed.getD 0 0, x.revealed.getD 1 0, x.revealed.getD 2 0, x.revealed.getD 3 0, x.revealed.getD 4 0] := by
    rw [← hcols]
    exact (revealedAt_five _ _ _ _).trans (by rw [← hrev])
  obtain ⟨hd, hw, ht⟩ := claims_good hW hrel pad.toArray hα hrv hcl
  refine Or.inr ⟨?_, ?_, ?_⟩
  · show @ZkLayout.value wZkLayout _ (wDataOf x.cols) (wPointR x.r) = wValueR x.r
    rw [hr, hcols]
    exact hw
  · show @ZkLayout.value tZkLayout _ (tWordsOf (tDataAt x.g.1.1 x.cols x.m.alpha)) (tPointR x.r) = tValueR x.r
    rw [hr, hcols]
    exact ht
  · show (tDataAt x.g.1.1 x.cols x.m.alpha).isSome
    rw [hcols]
    exact hd

/-- **`HonestRun` from the challenges' statement**, given the evaluated `wiringCheck`. -/
theorem honestRun_of (hW : Membership.Completeness.wiringCheck = true) (h : HonestChallenges) : HonestRun := by
  intro start Q hQ
  have _ : ZkLayout := wZkLayout
  refine le_trans ?_ (h start Q hQ)
  rw [pr_runRom, pr_runRom]
  refine prEvent_mono_of_support _ _ _ fun z hz hn hg ↦ hn (runGoodS_of hW (mem_support_preA _ _ hz) hg)

/-- **The last step from the challenges' statement**, given the evaluated `wiringCheck`. -/
theorem endClose_of_challenges (hW : Membership.Completeness.wiringCheck = true) (h : HonestChallenges) :
    EndClose :=
  endClose_of_run (honestRun_of hW h)

/-- info: 'Membership.Zk.Compose.honestRun_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms honestRun_of

/--
info: 'Membership.Zk.Compose.endClose_of_challenges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms endClose_of_challenges

end Membership.Zk.Compose

end
