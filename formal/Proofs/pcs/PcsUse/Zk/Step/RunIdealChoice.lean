module

public import PcsUse.Zk.Step.RunIdealInv
public import PcsUse.Zk.Step.RefuseBound
public import Base.Rpm.Weight
public import LeanVM.Pcs.Zk.Step.RunIdealChoice

/-!
# The run against the ideal opening: the environment's choice

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/RunIdealChoice.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanVM.Pcs.Zk`), which this module imports.

`choice_step_proved`: after the choice of an environment of at most `Q` calls, an event that is
bounded whenever the choice leaves states of bounded size with the invariant of the simulator
(`SimInv`) is bounded, with the error of the calls of the choice.

* `simInv_init`, `sized3_init`: the first states have the invariant and size `0`.
* `choiceErr`: the error of `B` calls of an environment of at most `Q` calls; `choiceErr_step`:
  the error of a call and of the calls after it.
* `choice_query`: one call of the choice, then the rest of it.
* `choice_run_le`: by induction on the environment, with the budget left and the size of the
  states.
-/

@[expose] public section

-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The first states -/

/-! ## The error of the calls of the choice -/

/-! ## A call of the choice -/

/-! ## The choice -/

omit [ZkLayoutFacts] in
/-- **The choice from any states**, by induction on the environment. From states of size `N`
with the invariant of the simulator, for an environment whose three phases cost at most `B`
together, `N + B ≤ Q`: an event that has probability at most `β` and `Q₂ / 2^192` whenever the
choice leaves states of size `Q₁` with the invariant and chooses its point in at most `Q₂` calls,
`Q₁ + Q₂ ≤ Q`, has after the choice probability at most `β` and the error of `B` calls. -/
theorem choice_run_le {Q : Nat} (K : EnvChoice × (RomSim × RomCache) → ProbComp Prop)
    (β : ℝ≥0∞)
    (h : ∀ (c : EnvChoice × (RomSim × RomCache)) (Q₁ Q₂ : Nat), Q₁ + Q₂ ≤ Q →
      Sized3 Q₁ c.2.1 c.2.2 → SimInv c.2.1 c.2.2 →
      (∀ commitment, Common.QueryCostAtMost (lazyOps.env (c.1.choosePoint commitment)) callCost
        Q₂) →
      Pr{let b ← K c}[b] ≤ β + ENNReal.ofReal ((Q₂ : ℝ) / 2 ^ 192))
    (D : OracleComp ESpec EnvChoice) (B N : Nat) (s : RomSim) (c : RomCache)
    (hNB : N + B ≤ Q) (hs : Sized3 N s c) (hinv : SimInv s c)
    (hD : ∀ commitment proof, Common.QueryCostAtMost
      (D >>= fun c ↦ c.choosePoint commitment >>= fun pd ↦ pd.2 proof) envCost B) :
    Pr{let b ← runS (lazyOps.env D) s c >>= fun r ↦ K (r.1.1, (r.1.2, r.2))}[b] ≤
      β + ENNReal.ofReal (choiceErr Q B) := by
  induction D using OracleComp.inductionOn generalizing B N s c with
  | pure choice =>
    have e : runS (lazyOps.env (pure choice : OracleComp ESpec EnvChoice)) s c =
        pure ((choice, s), c) := by
      rw [lazyOps_env, embedE_pure]
      exact runS_pure choice s c
    rw [e, pure_bind]
    refine (h (choice, (s, c)) N B hNB hs hinv fun commitment ↦ ?_).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    · exact embedE_cost callCost askE_callCost _ B
        ((by simpa using hD commitment none : Common.QueryCostAtMost
          (choice.choosePoint commitment >>= fun pd ↦ pd.2 none) envCost B).of_bind)
    · unfold choiceErr
      exact le_add_of_nonneg_right (by positivity)
  | query_bind t k ih =>
    have hD' : ∀ commitment proof, envCost t ≤ B ∧ ∀ u, Common.QueryCostAtMost
        (k u >>= fun c ↦ c.choosePoint commitment >>= fun pd ↦ pd.2 proof) envCost
          (B - envCost t) := fun commitment proof ↦
      (Common.isWeightBound_query_bind_iff _ _ _ _).mp (by
        simpa only [bind_assoc] using hD commitment proof)
    have hB : envCost t ≤ B := (hD' ⟨default, 0⟩ none).1
    rw [lazyOps_env, embedE_bind]
    have hq : embedE (liftM (ESpec.query t) : OracleComp ESpec (ESpec.Range t)) = askE t := by
      simp [embedE]
    rw [hq]
    rcases t with t | ⟨data, digest⟩
    · have hc : callCost (.inl t) = envCost (.inl t) := by
        rcases t with _ | _ | _ <;> rfl
      refine choice_query _ (.inl t) (fun r ↦ embedE (k r)) hNB (hc ▸ hB) hs hinv
        fun u s' c' hs' hinv' ↦ ?_
      rw [hc]
      exact ih u _ _ s' c' (by omega) (hc ▸ hs') hinv' fun commitment proof ↦
        (hD' commitment proof).2 u
    · have hB2 : 2 ≤ B := hB
      have e : askE (.inr (data, digest)) >>= (fun r ↦ embedE (k r)) =
          liftM (LSpec.query (.inl (.inr (.inl data)))) >>= fun _ ↦
            liftM (LSpec.query (.inr (.inl (data, digest)))) >>= fun r ↦ embedE (k r) := by
        simp only [askE, bind_assoc]
        rfl
      rw [e]
      refine choice_query _ (.inl (.inr (.inl data))) _ hNB (by simp only [callCost]; omega) hs
        hinv fun u s' c' hs' hinv' ↦ ?_
      have hNB' : N + callCost (.inl (.inr (.inl data)) : LSpec.Domain) + (B - 1) ≤ Q := by
        simp only [callCost]; omega
      have h2 := choice_query (fun r ↦ K (r.1.1, (r.1.2, r.2))) (.inr (.inl (data, digest)))
        (fun r ↦ embedE (k r)) hNB' (by simp only [callCost]; omega) hs' hinv'
        fun u' s'' c'' hs'' hinv'' ↦ by
          have := ih u' (B - 2) (N + 2) s'' c'' (by omega) (by simpa [callCost] using hs'')
            hinv'' fun commitment proof ↦ (hD' commitment proof).2 u'
          simpa [callCost, envCost, show B - 1 - 1 = B - 2 by omega] using this
      simpa [callCost] using h2

omit [ZkLayoutFacts] in
/-- **The environment's choice.** Let an event after the choice have probability at most `β`
plus `Q₂ / 2^192` whenever the choice leaves states of size `Q₁` with the invariant of the
simulator and chooses its point in at most `Q₂` calls, `Q₁ + Q₂ ≤ Q`. Then after the choice of a
environment of at most `Q` calls the event has probability at most `β`, `Q / 2^192` and the
coincidences of capacities: a call of the choice is paid once, by the invariant if the choice
makes it and by the event if it is left for the point. -/
theorem choice_step_proved {env : Environment} {Q : Nat}
    (hD : env.CallsAtMost Q)
    (K : EnvChoice × (RomSim × RomCache) → ProbComp Prop) (β : ℝ≥0∞)
    (h : ∀ (c : EnvChoice × (RomSim × RomCache)) (Q₁ Q₂ : Nat), Q₁ + Q₂ ≤ Q →
      Sized3 Q₁ c.2.1 c.2.2 → SimInv c.2.1 c.2.2 →
      (∀ commitment, Common.QueryCostAtMost (lazyOps.env (c.1.choosePoint commitment)) callCost
        Q₂) →
      Pr{let b ← K c}[b] ≤ β + ENNReal.ofReal ((Q₂ : ℝ) / 2 ^ 192)) :
    Pr{let b ← choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅) >>=
        K}[b] ≤
      β + ENNReal.ofReal ((Q : ℝ) / 2 ^ 192 + (Q : ℝ) * (2 * Q + 3) / 2 ^ 512) := by
  have hrun := choice_run_le K β h env Q 0 _ _ (by omega) sized3_init simInv_init hD
  rw [choiceRun, inRom_run, bind_map_left]
  exact hrun

end LeanPcs.Zk.Masked

end
