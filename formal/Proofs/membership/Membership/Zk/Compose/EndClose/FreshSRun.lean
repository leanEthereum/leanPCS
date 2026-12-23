-- New here: on the honest run of `hybT2`, `s` is in `K` or degenerate but rarely.
module

public import Membership.Zk.Compose.EndClose.FreshS

/-!
# `s` on the honest run

`s` is drawn after `T`'s Merkle-lazy commitment of two attempts (`midWith`), so it is a uniform coordinate except
with probability `commitBoundF` (`LeanPcs.Zk.Masked.commit_chal_le`), from states of the size the run's calls before
it give (the first phase's `Q`, the index's commitment, `W`'s two attempts, `α`'s chain).

* `pr_preA_s_le`: `s ∈ K` or `s` degenerate at `α` (`Completeness.SBad`), the decision not constant, with probability
  at most `commitBoundF … + 2^-128 + (5 · 2^23 + 12) / 2^192`.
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

section W

attribute [local instance] wZkLayout Membership.Zk.W.w_facts

/-- What the run returns, the computation may return. -/
theorem mem_support_runR_fst {α : Type} {A : OracleComp LSpec α} {σ : RomSim} {c : RomCache}
    {z : (α × RomSim) × RomCache} (hz : z ∈ support (runR A σ c)) : z.1.1 ∈ support A := by
  induction A using OracleComp.inductionOn generalizing σ c with
  | pure a =>
    simp only [runR_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp
  | query_bind t k ih =>
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨w, -, hz⟩ := hz
    rw [mem_support_bind_iff]
    exact ⟨w.1.1, by simp, ih w.1.1 hz⟩

/-- **A step of known cost**: an event after it is bounded by its bound from every state of the size the step
leaves. -/
theorem pr_peel {α β : Type} (A : OracleComp LSpec α) (K : α → OracleComp LSpec β) {N Q : Nat}
    (hA : Common.QueryCostAtMost A callCost Q) {σ : RomSim} {c : RomCache} (hσ : Sized N σ c)
    (E : (β × RomSim) × RomCache → Prop) {ε : ℝ≥0∞}
    (h : ∀ z ∈ support (runR A σ c), Sized (N + Q) z.1.2 z.2 →
      Pr{let w ← runR (K z.1.1) z.1.2 z.2}[E w] ≤ ε) :
    Pr{let w ← runR (A >>= K) σ c}[E w] ≤ ε := by
  rw [runR_bind]
  exact prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz ↦
    h z hz (sized_of_mem_support_runS A hA hσ z hz)

/-- The chain after `α` has a 32-byte state and nothing pending. -/
theorem alphaRun_chain {statement : Statement} {indexCom wCom : Commitment} {σ : RomSim} {c : RomCache}
    {z : ((E × Chain) × RomSim) × RomCache} (hz : z ∈ support (runR (embedE (alphaE statement indexCom wCom)) σ c)) :
    z.1.1.2 = ⟨z.1.1.2.state, []⟩ ∧ z.1.1.2.state.length = 32 := by
  rw [embedE_alphaE_verifier] at hz
  obtain ⟨-, -, hX⟩ := frozen _ σ c z hz
  obtain ⟨H, π, hH, hπ⟩ := exists_ext z.1.2 z.2
  rw [← hX H π hH hπ]
  simp only [hpId_bind, hpId_initWith, hpId_sampleWith]
  exact ⟨rfl, Membership.Contract.length_digestBytes _⟩

/-- An environment's chain challenge in the game is the game's. -/
theorem embedE_sampleWith_lazy (ch : Chain) : embedE (ch.sampleWith envOps.perm) = ch.sampleWith lazyOps.perm := by
  rw [Membership.Completeness.sampleWith_natural (fun {_} x ↦ embedE x) embedE_pure' embedE_bind']
  congr 1

end W

end Membership.Zk.Compose

end
