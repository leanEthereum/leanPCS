-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: the simulation-extractability experiment, read without its record, is the natural one.
import SE5.Shadow

/-!
# The experiment, read without its record

**`seExperiment5_view`**: the experiment's statement, proof and verdict are those of the natural experiment
`seNatural`: from the simulator's empty state, the setup (`setupWith5` over `progOracle`), the adversary on the index
commitment with its calls of the model answered by `progOracle` and its requests by `simulator5` on the same state
(`seIdealImpl`), then the verifier `verifier5` over `progOracle` on its output, on the same state. The record
(`shadow`) changes nothing (`shadow_transparent`); the flattened adversary run in the simulator's world is the
adversary against `seIdealImpl` (`simulateQ_trueF_simFree`).
-/

namespace V5z.SE

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open V5z.Multi
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-- **The ideal world's answers to the adversary**: the model's calls by `progOracle`, a request by `simulator5`, all
on one state. -/
def seIdealImpl : QueryImpl SESpec (StateT SimState ProbComp)
  | .inl q => progOracle q
  | .inr stmt => simulator5 stmt

/-- **The natural experiment**: the setup, the adversary against `seIdealImpl`, the verifier over `progOracle`, one
state from the empty one; the statement, the proof and the verdict. -/
def seNatural (B : SEAdv5) : ProbComp (Statement × Proof5 × Bool) :=
  (do
    let (_, index) ← liftSim (setupWith5 queryPermutation)
    let a ← simulateQ seIdealImpl (B index)
    let accepted ← liftSim (verifier5 queryPermutation index a.1 a.2)
    return (a.1, a.2, accepted)).run' simS₀

theorem trueF_seFlat {α : Type} (X : OracleComp SESpec α) : simulateQ trueF (seFlat X) = simulateQ seIdealImpl X := by
  rw [seFlat, ← QueryImpl.simulateQ_compose]
  congr 1
  funext q
  rcases q with q | stmt
  · simp [seIdealImpl, QueryImpl.apply_compose, seFlatImpl, rpoLift, trueF]
  · simp [seIdealImpl, QueryImpl.apply_compose, seFlatImpl, markQ, trueF, simulateQ_trueF_simFree]

theorem trueF_rpoLift {α : Type} (X : OracleComp RandomPermutationOracles α) :
    simulateQ trueF (simulateQ rpoLift X) = liftSim X := by
  rw [← QueryImpl.simulateQ_compose, trueF_comp_rpoLift]
  rfl

/-- **A recorded phase, then a continuation that ignores the record**, run under any implementation, is the phase
and the continuation without the record. -/
theorem shadow_bind_transparent {σ α γ : Type} (I : QueryImpl FSpec (StateT σ ProbComp)) (P : OracleComp FSpec α)
    (sh : Sh) (K : α × Sh → OracleComp FSpec γ) (K' : α → OracleComp FSpec γ)
    (hK : ∀ a s st, (simulateQ I (K (a, s))).run st = (simulateQ I (K' a)).run st) (st : σ) :
    (simulateQ I ((simulateQ shadow P).run sh >>= K)).run st = (simulateQ I (P >>= K')).run st := by
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind, ← shadow_transparent I P sh st,
    bind_map_left]
  exact bind_congr fun p ↦ hK p.1.1 p.1.2 p.2

theorem seProg_view (B : SEAdv5) (index : Commitment) :
    simulateQ trueF ((fun o ↦ (o.stmt, o.proof, o.accepted)) <$> seProg B index) =
      (simulateQ seIdealImpl (B index) >>= fun a ↦
        liftSim (verifier5 queryPermutation index a.1 a.2) >>= fun acc ↦
          (pure (a.1, a.2, acc) : StateT SimState ProbComp _)) := by
  refine StateT.ext fun st ↦ ?_
  have e : (fun o ↦ (o.stmt, o.proof, o.accepted)) <$> seProg B index =
      (simulateQ shadow (seFlat (B index))).run Sh.empty >>= fun r₁ ↦
        (simulateQ shadow (simulateQ rpoLift (verifier5 queryPermutation index r₁.1.1 r₁.1.2))).run
          { r₁.2 with hit := false } >>= fun r₂ ↦ pure (r₁.1.1, r₁.1.2, r₂.1) := by
    simp only [seProg, map_bind, map_pure]
  rw [e, shadow_bind_transparent trueF (seFlat (B index)) Sh.empty _
    (fun a ↦ simulateQ rpoLift (verifier5 queryPermutation index a.1 a.2) >>= fun acc ↦ pure (a.1, a.2, acc))
    (fun a s st' ↦ shadow_bind_transparent trueF _ _ _ _ (fun _ _ _ ↦ rfl) st') st]
  simp only [simulateQ_bind, simulateQ_pure, trueF_seFlat, trueF_rpoLift]

/-- **The experiment read without its record is the natural one.** -/
theorem seExperiment5_view (B : SEAdv5) :
    (fun z ↦ (z.1.stmt, z.1.proof, z.1.accepted)) <$> seExperiment5 B = seNatural B := by
  have hmap : ∀ {γ δ : Type} (f : γ → δ) (m : StateT SimState ProbComp γ) (s : SimState),
      f <$> m.run' s = (f <$> m).run' s := by
    intro γ δ f m s
    simp [StateT.run'_eq, StateT.run_map, Functor.map_map]
  rw [seExperiment5, seNatural, hmap]
  congr 1
  simp only [map_bind]
  refine bind_congr fun x ↦ ?_
  obtain ⟨tree, index⟩ := x
  simp only [map_pure]
  rw [← seProg_view, simulateQ_map]
  simp only [map_eq_bind_pure_comp, Function.comp_def]

end

end V5z.SE
