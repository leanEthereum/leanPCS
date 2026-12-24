-- New here: knowledge soundness in the simulator's world, by leanPCS's hash transfer.
module

public import Membership.Soundness.Holds
public import Membership.Soundness.Games
public import Membership.Zk.Compose.End.Ideal
public import Membership.Zk.Compose.Real.Close

/-!
# Knowledge soundness in the simulator's world

The simulation-extractability experiment answers every call by membership's simulator (`Zk.Compose.simulator`: the
indifferentiability simulator over the two lazily sampled random oracles). Here, knowledge soundness's experiment run
there, every call of the setup, the adversary and the frame check answered by the simulator from its first state
(`idealExperiment`):

* **`idealExperiment_le`**: an adversary of at most `Q` calls breaks it with probability at most
  `ksBound Q + (Q + 2^22)² / 2^508`: knowledge soundness (`Soundness.knowledgeSoundness_holds`) and leanPCS's hash
  transfer (`Zk.Compose.transferZ`) for the experiment whose check skips a frame that could not be accepted
  (`Soundness.experimentC`, at most `Q + 2^22` calls: `experimentC_cost'`).

Both moves read a run through its coins: an event of a computation run from any state with any answers is the same
when a last part whose value is discarded is dropped (`Pr_run'_map_const`), which the check of a frame that could not
be accepted is (`Pr_traced_capped`).
-/

@[expose] public section

namespace Membership.Se

open Spec Spec.Membership LeanVM.Parameters LeanVM.Semantics
open Security.Membership (Adversary Outcome BreaksKnowledgeSoundness ksBound knowledgeSoundnessExperiment)
open Membership.Soundness (TraceOutcome experimentT experimentC acceptsT acceptsC checkWith capped)
open LeanPcs.Zk.Masked Membership.Zk.Compose
open OracleComp OracleSpec
open scoped ENNReal

attribute [local instance] Membership.Zk.W.wZkLayout

/-! ## Coins -/

/-- Probabilities of a sequence agree when those of its continuations do. -/
theorem Pr_bind_congr {α β : Type} (c : Rpm.Coins α) {f g : α → Rpm.Coins β} (p : β → Prop)
    (h : ∀ a, Rpm.Pr (f a) p = Rpm.Pr (g a) p) : Rpm.Pr (c >>= f) p = Rpm.Pr (c >>= g) p := by
  induction c with
  | pure a => exact h a
  | query n k ih =>
    show Rpm.Pr (Rpm.Free.query n fun i ↦ k i >>= f) p = Rpm.Pr (Rpm.Free.query n fun i ↦ k i >>= g) p
    rw [Rpm.Pr_query, Rpm.Pr_query]
    simp only [ih]

/-- A constant's probability. -/
theorem Pr_const {α : Type} (c : Rpm.Coins α) (P : Prop) :
    Rpm.Pr c (fun _ ↦ P) = Rpm.Pr (pure () : Rpm.Coins Unit) (fun _ ↦ P) := by
  classical
  induction c with
  | pure a => rfl
  | query n k ih =>
    rw [Rpm.Pr_query]
    simp only [ih, List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn : ((n : Rat) + 1) ≠ 0 := by positivity
    push_cast
    field_simp

/-- **A discarded last part**: run from any state with any answers, a computation whose value is replaced by a
constant has that constant's probabilities. -/
theorem Pr_run'_map_const {σ α β : Type} (h : (q : Rpm.Query) → StateT σ Rpm.Coins q.Answer) (c : Rpm.Comp α)
    (b : β) (s : σ) (p : β → Prop) :
    Rpm.Pr ((((fun _ ↦ b) <$> c).interp h).run' s) p = Rpm.Pr ((pure b : Rpm.Comp β).interp h |>.run' s) p := by
  rw [Rpm.Free.interp_map, StateT.run'_eq, StateT.run_map, Functor.map_map, Soundness.Pr_map]
  exact Pr_const _ (p b)

/-! ## The check of a frame that could not be accepted -/

open Classical in
/-- **The break, as a bit** of a traced outcome. -/
noncomputable def breaks (o : TraceOutcome) : Bool :=
  decide (BreaksKnowledgeSoundness Soundness.membershipExtractor o.outcome)

/-- A frame that could not be accepted does not break knowledge soundness. -/
theorem breaks_of_not_capped {attempt : Security.Frame.Attempt} (h : capped attempt = false) (log : Rpm.Log)
    (index : LeanPcs.Commitment) (reads : Option Soundness.FrameReads) :
    breaks ⟨attempt, log, some index, reads⟩ = false := by
  have hv := Soundness.verdict_of_not_capped (index := index) h reads
  simp [breaks, BreaksKnowledgeSoundness, TraceOutcome.outcome, TraceOutcome.accepted, hv]

/-- **The traced and the capped experiments break alike**, run from any state with any answers. -/
theorem Pr_traced_capped {σ : Type} (h : (q : Rpm.Query) → StateT σ Rpm.Coins q.Answer)
    (adversary : Adversary) (s : σ) :
    Rpm.Pr (((breaks <$> experimentT adversary).interp h).run' s) (· = true) =
      Rpm.Pr (((breaks <$> experimentC adversary).interp h).run' s) (· = true) := by
  rw [Soundness.experimentT_eq, experimentC, map_bind, map_bind, Rpm.Free.bind_def, Rpm.Free.bind_def,
    Rpm.Free.interp_bind, Rpm.Free.interp_bind, StateT.run'_eq, StateT.run'_eq, StateT.run_bind, StateT.run_bind,
    map_bind, map_bind]
  refine Pr_bind_congr _ _ fun z ↦ ?_
  obtain ⟨⟨⟨index, setupLog⟩, ⟨attempt, log⟩⟩, s'⟩ := z
  rcases index with _ | index
  · rfl
  · simp only [checkWith, acceptsC]
    cases hc : capped attempt
    · simp only [Bool.false_eq_true, ↓reduceIte, map_pure, Functor.map_map, breaks_of_not_capped hc]
      rw [← StateT.run'_eq, ← StateT.run'_eq, Pr_run'_map_const]
    · simp only [↓reduceIte]

/-! ## The capped experiment's calls -/

/-- The index's commitment's calls. -/
theorem setupC_cost' : Soundness.setupC.QueryCostAtMost Rpm.permutationCallCost (5 * 2 ^ 19 + 24) := by
  refine PcsUse.Chain.cost_map _ (PcsUse.Chain.cost_mono (PcsUse.commit_cost' _ _) ?_)
  have h : indexShape = ⟨24, 1⟩ := rfl
  rw [h]
  exact LeanPcs.Zk.Masked.Calls.commitCost_24

/-- **The capped experiment makes at most `Q + 2^22` calls.** -/
theorem experimentC_cost' {adversary : Adversary} {Q : Nat} (h : Soundness.Budget adversary Q) :
    (breaks <$> experimentC adversary).QueryCostAtMost Rpm.permutationCallCost (Q + 2 ^ 22) := by
  refine PcsUse.Chain.cost_map _ (PcsUse.Chain.cost_mono (a := 5 * 2 ^ 19 + 24 + Q + 2 ^ 20) ?_ (by omega))
  unfold experimentC
  refine PcsUse.Chain.cost_bind (PcsUse.recordedSeq_cost setupC_cost' (Soundness.adv_cost h)) fun z ↦ ?_
  unfold checkWith
  split
  · exact trivial
  · exact PcsUse.Chain.cost_map _ (Soundness.acceptsC_cost _ _)

/-! ## The simulator's world -/

/-- **Knowledge soundness's experiment in the simulator's world**: every call of the setup, the adversary and the
frame check answered by membership's simulator from its first state. -/
noncomputable def idealExperiment (adversary : Adversary) : Rpm.Coins Outcome :=
  ((knowledgeSoundnessExperiment adversary).interp simulator.handle).run' simulator.start

/-- **A computation run in the simulator's world** is its game run in the two-oracle random-oracle model. -/
theorem toProbComp_simulator {α : Type} (c : Rpm.Comp α) :
    ((c.interp simulator.handle).run' simulator.start).toProbComp =
      runRom (simulateQ (lazyImpl plainBase) (lazyOps.lift c)) := by
  have hrun : ∀ x : StateT MemWorld Rpm.Coins α,
      (x.run' MemWorld.start).toProbComp = Prod.fst <$> (Rpm.liftState x).run MemWorld.start :=
    fun x ↦ by rw [StateT.run'_eq, Rpm.Coins.toProbComp_map]; rfl
  rw [hrun, liftState_interp_handle fakeProof c]
  show Prod.fst <$> MemWorld.start.run _ = _
  simp only [MemWorld.run, MemWorld.start, runRom, StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- **An event in the simulator's world** is the game's in the two-oracle random-oracle model. -/
theorem ofReal_Pr_simulator (c : Rpm.Comp Bool) :
    ENNReal.ofReal (Rpm.Pr ((c.interp simulator.handle).run' simulator.start) (· = true)) =
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (embedZ (liftZ c)))}[b = true] := by
  rw [← lazyOps_lift, ← toProbComp_simulator, Rpm.prEvent_toProbComp]

/-- **An event in the random-permutation model** is the game's with SHAKE256-320 the sponge over `π`. -/
theorem ofReal_Pr_run (c : Rpm.Comp Bool) :
    ENNReal.ofReal (Rpm.Pr (Rpm.run c) (· = true)) =
      Pr{let b ← Common.runWithRandomPermutation (simulateQ toModel (liftZ c))}[b = true] := by
  rw [toModel_liftZ, Rpm.Pr_run]

/-- `ksBound`'s experiment breaks as its traced experiment does, in any run. -/
theorem Pr_experiment_breaks {σ : Type} (h : (q : Rpm.Query) → StateT σ Rpm.Coins q.Answer) (adversary : Adversary)
    (s : σ) :
    Rpm.Pr (((knowledgeSoundnessExperiment adversary).interp h).run' s)
        (BreaksKnowledgeSoundness Soundness.membershipExtractor) =
      Rpm.Pr (((breaks <$> experimentT adversary).interp h).run' s) (· = true) := by
  classical
  rw [Soundness.experiment_eq, Rpm.Free.interp_map, Rpm.Free.interp_map, StateT.run'_eq, StateT.run'_eq,
    StateT.run_map, StateT.run_map, Functor.map_map, Functor.map_map, Soundness.Pr_map, Soundness.Pr_map]
  simp only [breaks, decide_eq_true_eq]

/-- The transfer's error in `Rat`. -/
theorem transferError_eq (N : Nat) :
    (N : ℝ≥0∞) ^ 2 / 2 ^ 508 = ENNReal.ofReal ((((N : Rat)) ^ 2 / 2 ^ 508 : Rat) : ℝ) := by
  rw [Rpm.ofReal_ratCast_div_two_pow, Rpm.ofReal_ratCast_pow _ (Nat.cast_nonneg _), Rpm.ofReal_ratCast_natCast,
    div_eq_mul_inv, ENNReal.inv_pow]

set_option exponentiation.threshold 1100 in
/-- **Knowledge soundness in the simulator's world**: an adversary of at most `Q` calls on every path breaks
`idealExperiment` with probability at most `ksBound Q + (Q + 2^22)² / 2^508`. -/
theorem idealExperiment_le (adversary : Adversary) (Q : Nat) (hQ : Soundness.Budget adversary Q) :
    Rpm.Pr (idealExperiment adversary) (BreaksKnowledgeSoundness Soundness.membershipExtractor) ≤
      ksBound Q + ((Q : Rat) + 2 ^ 22) ^ 2 / 2 ^ 508 := by
  have hideal : Rpm.Pr (idealExperiment adversary) (BreaksKnowledgeSoundness Soundness.membershipExtractor) =
      Rpm.Pr (((breaks <$> experimentC adversary).interp simulator.handle).run' simulator.start) (· = true) := by
    rw [idealExperiment, Pr_experiment_breaks, Pr_traced_capped]
  have hreal : Rpm.Pr (Rpm.run (breaks <$> experimentC adversary)) (· = true) ≤ ksBound Q := by
    have hks := Soundness.knowledgeSoundness_holds adversary Q hQ
    unfold Rpm.run at hks ⊢
    rwa [Pr_experiment_breaks, Pr_traced_capped] at hks
  obtain ⟨-, h1⟩ := transferZ (liftZ (breaks <$> experimentC adversary))
    (liftZ_cost _ _ (experimentC_cost' hQ))
  rw [← ofReal_Pr_simulator, ← ofReal_Pr_run, transferError_eq] at h1
  rw [hideal]
  have hT : 0 ≤ (((Q + 2 ^ 22 : ℕ) : Rat)) ^ 2 / 2 ^ 508 := by positivity
  have hP := Rpm.Pr_nonneg (Rpm.run (breaks <$> experimentC adversary)) (· = true)
  rw [← ENNReal.ofReal_add (Rat.cast_nonneg.mpr hP) (Rat.cast_nonneg.mpr hT), ← Rat.cast_add,
    ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr (add_nonneg hP hT)), Rat.cast_le] at h1
  push_cast at h1
  linarith

end Membership.Se

/-- info: 'Membership.Se.Pr_traced_capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Se.Pr_traced_capped

/-- info: 'Membership.Se.idealExperiment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Se.idealExperiment_le

end
