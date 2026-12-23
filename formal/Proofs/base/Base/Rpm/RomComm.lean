-- Ported from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch `mumbai`, commit
-- 6175f1a07f0dc33bd3d640de0063d1006143ee91, file common/Common/RomComm.lean (MIT OR Apache-2.0): the
-- declarations leanVM `3f48028f`'s `common` dropped. Changes: module style; only those declarations.
module

public import Common.RomComm

@[expose] public section

/-!
# Random-oracle steps: what leanVM `3f48028f`'s `Common.RomComm` lacks

* `le_of_mem_support_roStep`: a hash query keeps every cached answer and caches its own;
* `run_query_bind_evalDistEq`: a discarded hash query commutes with any computation (the
  eager/lazy sampling principle), the joint distribution of output and final cache unchanged.
-/

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Common

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι}
  [∀ t : hs.Domain, SampleableType (hs.Range t)] {α : Type}

/-- A hash query keeps every cached answer and caches its own answer. -/
theorem le_of_mem_support_roStep (t : ι) (c : hs.QueryCache) {z : hs.Range t × hs.QueryCache}
    (hz : z ∈ support (roStep t c)) : c ≤ z.2 ∧ z.2 t = some z.1 := by
  rcases h : c t with _ | u
  · rw [roStep_of_none h] at hz
    simp only [support_bind, support_uniformSample, Set.mem_univ, support_pure,
      Set.iUnion_true, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, rfl⟩ := hz
    exact ⟨QueryCache.le_cacheQuery _ h, by simp⟩
  · rw [roStep_of_some h] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨le_rfl, h⟩

/-- The run of `oa` after a discarded hash query at `t`. -/
private def lhsRun (t : ι) (oa : OracleComp (unifSpec + hs) α) (c : hs.QueryCache) :
    ProbComp (α × hs.QueryCache) :=
  roStep t c >>= fun w ↦ (simulateQ hs.romImpl oa).run w.2

/-- The run of `oa` followed by a discarded hash query at `t`. -/
private def rhsRun (t : ι) (oa : OracleComp (unifSpec + hs) α) (c : hs.QueryCache) :
    ProbComp (α × hs.QueryCache) :=
  (simulateQ hs.romImpl oa).run c >>= fun z ↦ roStep t z.2 >>= fun w ↦ pure (z.1, w.2)

private theorem lhsRun_eq_rhsRun (t : ι) (oa : OracleComp (unifSpec + hs) α)
    (c : hs.QueryCache) : lhsRun t oa c =ᵈ rhsRun t oa c := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a => simp [lhsRun, rhsRun]
  | query_bind q k ih =>
    simp only [lhsRun, rhsRun, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc] at ih ⊢
    rcases q with n | s
    · simp only [roSim.run_apply_inl, bind_map_left]
      exact (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun u ↦ ih u c)
    · simp only [romImpl_inr_run]
      exact (roStep_roStep_comm s t c fun v _ c' ↦
        (simulateQ hs.romImpl (k v)).run c').symm.trans
          (EvalDistEq.bind_right _ fun v ↦ ih v.1 v.2)

/-- **Random-oracle queries commute.** Querying `t` before `oa` and discarding the answer gives
the same joint distribution of output and final cache as querying `t` after `oa`. -/
theorem run_query_bind_evalDistEq (t : ι) (oa : OracleComp (unifSpec + hs) α)
    (c : hs.QueryCache) :
    (simulateQ hs.romImpl (hq t >>= fun _ ↦ oa)).run c =ᵈ
      (simulateQ hs.romImpl (oa >>= fun a ↦ hq t >>= fun _ ↦ pure a)).run c := by
  have e1 : (simulateQ hs.romImpl (hq t >>= fun _ ↦ oa)).run c = lhsRun t oa c := by
    simp only [simulateQ_bind, StateT.run_bind, run_hq, lhsRun]
  have e2 : (simulateQ hs.romImpl (oa >>= fun a ↦ hq t >>= fun _ ↦ pure a)).run c =
      rhsRun t oa c := by
    simp only [simulateQ_bind, StateT.run_bind, run_hq, rhsRun, simulateQ_pure, StateT.run_pure]
  rw [e1, e2]
  exact lhsRun_eq_rhsRun t oa c

end Common

/-- info: 'Common.le_of_mem_support_roStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Common.le_of_mem_support_roStep

/-- info: 'Common.run_query_bind_evalDistEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Common.run_query_bind_evalDistEq
