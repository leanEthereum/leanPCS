module

public import LeanPcs.Zk.Masked.Step.RunIdealHit
public import LeanPcs.Zk.Step.RunIdealPlant

/-!
# The run against the ideal opening: a planted tree

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk`'s, which this module imports.

`plant_step_proved`: the step S1 of `RunIdealSteps.lean`. From states of size `N` with the
invariant of the simulator, an event computed after `plant` is at most as likely as its bound at
what `plant` leaves (`PlantPost`), plus `plantErr N`: the planted tree keeps the invariant of the
simulator but for a coincidence of a fresh answer.
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol
  LeanVM.Protocol.Verifier LeanPcs.Field
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Rpm
open LeanPcs.Prover
open LeanPcs.Zk.Calls (HashCost cost_bind cost_pure blocks)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## S1 -/

/-- **A planted tree** (`plant_step_proved`). From states of size `N` with the invariant of the
simulator, an event computed after `plant` is at most `R` plus `plantErr N`, if it is at most `R`
at each answer of `plant` with what `plant` leaves (`PlantPost`). -/
theorem plant_step_proved {choice : EnvChoice L}
    (hvalid : L.Valid choice.n choice.logInvRate)
    {N : Nat} (st : GState choice.n) (hs : Sized3 N st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2)
    (K : Unit × GState choice.n → ProbComp Prop) (R : ℝ≥0∞)
    (h : ∀ w ∈ support ((gameEnv plainBase choice .plant).run st), PlantPost choice N st w →
      Pr{let b ← K w}[b] ≤ R) :
    Pr{let b ← (gameEnv plainBase choice .plant).run st >>= K}[b] ≤
      R + ENNReal.ofReal (plantErr N) := by
  have hcost := plantMove_cost hvalid st.1
  have hsz := sized3_of_mem_support_runS _ hcost hs
  have hsim := simInv_kept_proved _ hcost hs hinv
  refine (prEvent_bind_le_bad _ _ (fun w ↦ ¬PlantPost choice N st w)
    fun w hw hpost ↦ h w hw (not_not.mp hpost)).trans ?_
  rw [add_comm R]
  refine add_le_add ?_ le_rfl
  rw [plantErr]
  refine le_trans ?_ hsim
  rw [gameEnv_run, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun r hr hpost hinv' ↦ hpost ⟨?_, hsz r hr, hinv'⟩
  rw [gameMove_plant_run, runS_bind] at hr
  simp only [mem_support_bind_iff, runS_pure, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨v, -, rfl⟩ := hr
  rfl

end LeanPcs.Zk.Masked

end
