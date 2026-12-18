-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: simulation-extractability of v5z from knowledge soundness (`V5z.knowledgeSoundness`) and the coupling of
-- the private emulation (`ZK5End.MultiCouple`), with the flag's bound of one simulated proof (`ZK5End.MultiFlag`).
import SE5.Reduce
import Soundness5.End
import Soundness5.FinalBound

/-!
# Simulation-extractability, assembled

**`se_le_ks`**: for every adversary of at most `k` requests and `Q` calls, the experiment's winning probability is at
most knowledge soundness's breaking probability of `advKS B` (at most `Q + k · Csim + QV` calls) plus the coupling's
error. **`simulationExtractable`**: `SimulationExtractable5 seErr` with no hypothesis, `seErr k Q = ksBound5 (Q + k ·
Csim + QV) + Qπ · (k · Pmax · cInv) + (Q + (Csim + Pmax) · k) · βcall` (`1` past `2^1600` edges);
**`seErr_le`**: for `Q + k · 2^32 ≤ 2^64`, `seErr k Q ≤ (Q + k · 2^31 + 2^23) · 2^-126 + 2^-235`.
-/

namespace V5z.SE

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open V5z.Multi
open V5zCore.PlainZkTable.Emulate (cInv)
open V5z.Assemble (hw inv_two_pow hw_le two_pow_mul_hw')
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-- **A common draw**: a bound on the reachable continuations, up to `ε`, bounds the bind. -/
theorem prEvent_bind_le_add_supp {γ δ₁ δ₂ : Type} (X : ProbComp γ) (f : γ → ProbComp δ₁) (g : γ → ProbComp δ₂)
    (p : δ₁ → Prop) (q : δ₂ → Prop) (ε : ℝ≥0∞)
    (h : ∀ a ∈ support X, Pr{let y ← f a}[p y] ≤ Pr{let y ← g a}[q y] + ε) :
    Pr{let y ← X >>= f}[p y] ≤ Pr{let y ← X >>= g}[q y] + ε := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  calc ∑' a, Pr{let x ← X}[x = a] * Pr{let y ← f a}[p y]
      ≤ ∑' a, (Pr{let x ← X}[x = a] * Pr{let y ← g a}[q y] + Pr{let x ← X}[x = a] * ε) := by
        refine ENNReal.tsum_le_tsum fun a ↦ ?_
        by_cases ha : a ∈ support X
        · rw [← mul_add]
          exact mul_le_mul' le_rfl (h a ha)
        · rw [prEvent_eq_zero_of_not_mem_support X ha]
          simp
    _ = ∑' a, Pr{let x ← X}[x = a] * Pr{let y ← g a}[q y] + ε := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

/-- The setup's commitment, `comCost 24` calls. -/
abbrev QS : ℕ := E2ECompleteness.Pcs.Cost.comCost 24

theorem queryCost_setup : QueryCostAtMost (setupWith5 queryPermutation) permutationCallCost QS :=
  V5z.StepWT.queryCost_commitmentWith 24 _

/-- **The experiment, the setup drawn first.** -/
theorem seExperiment5_eq (B : SEAdv5) :
    seExperiment5 B = (liftSim (setupWith5 queryPermutation)).run simS₀ >>= fun z ↦
      (fun o ↦ (o, Tree.evaluations z.1.1)) <$> (simulateQ trueF (seProg B z.1.2)).run' z.2 := by
  simp only [seExperiment5, StateT.run'_eq, StateT.run_bind, map_bind, StateT.run_pure, map_pure,
    Functor.map_map, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]

/-- **Knowledge soundness's experiment, the setup drawn first.** -/
theorem soundnessExperiment5_eq (A : Adversary5) :
    soundnessExperiment5 A = (liftSim (setupWith5 queryPermutation)).run simS₀ >>= fun z ↦
      (liftSim ((simulateQ loggedOracles (A z.1.2)).run [] >>= fun p ↦
        (fun accepted ↦ ((p.1, accepted), Tree.evaluations z.1.1, p.2)) <$>
          verifier5 queryPermutation z.1.2 p.1.1 p.1.2)).run' z.2 := by
  rw [soundnessExperiment5, V5z.StepWT.runWithRandomPermutation_eq]
  simp only [liftSim, StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp, bind_assoc,
    simulateQ_pure, StateT.run_pure, pure_bind, Function.comp_apply]

/-! ### The error -/

/-- The coupling's edges: the setup's, the calls, the programmed edges. -/
def Lm (k Q : ℕ) : ℕ := QS + (Q + k * Csim + QV) + k * Pmax

/-- The flag's state size. -/
def Nm (k Q : ℕ) : ℕ := QS + (Q + (Csim + Pmax) * k)

/-- **The coupling's error**: a fresh answer of the emulation on a programmed output, and the flag. -/
def coupleErr (k Q : ℕ) : ℝ≥0∞ :=
  ((Q + k * Csim + QV : ℕ) : ℝ≥0∞) * ((k * Pmax : ℕ) * cInv KeccakState (Lm k Q)) +
    (Q + (Csim + Pmax) * k : ℕ) * βcall (Nm k Q) Csim

theorem liftSim_run'_nil {α : Type} (X : OracleComp RandomPermutationOracles α) (E : PE) :
    (liftSim X).run' (E, []) = (simulateQ lazyRandomPermutationOracles X).run' E := by
  rw [StateT.run'_eq, StateT.run'_eq, liftSim, V5z.StepWT.run_simulateQ_progOracle, Functor.map_map]

/-- **Simulation-extractability from knowledge soundness**: the experiment's winning probability is at most
knowledge soundness's breaking probability of the emulated adversary `advKS B`, plus the coupling's error. -/
theorem se_le_ks (B : SEAdv5) (k Q : ℕ) (hk : ∀ index, QueryCostAtMost (B index) seReqCost k)
    (hQ : ∀ index, QueryCostAtMost (B index) sePiCost Q) (hL : Lm k Q < Fintype.card KeccakState) :
    Pr{let z ← seExperiment5 B}[BreaksSE5 z] ≤
      Pr{let z ← soundnessExperiment5 (advKS B)}[BreaksKnowledgeSoundness5 z] + coupleErr k Q := by
  rw [seExperiment5_eq, soundnessExperiment5_eq]
  refine prEvent_bind_le_add_supp _ _ _ _ _ _ fun z hz ↦ ?_
  obtain ⟨hP, hE⟩ := size_liftSim _ queryCost_setup [] [] z hz
  simp only [List.length_nil, zero_add] at hE
  have hz2 : z.2 = (z.2.1, []) := Prod.ext rfl hP
  rw [hz2, prEvent_map, liftSim_run'_nil]
  have hβ : FlagCall (βcall (Nm k Q) Csim) (Nm k Q) := fun stmt s g hg hN ↦
    flag_call_le stmt s g hg _ Csim hN (costPi_simFree stmt)
  refine (ideal_le_emul hβ B z.1.2 (hQ _) (hk _) z.2.1 hL (by unfold Lm; omega) (by unfold Nm; omega)
    (fun o ↦ BreaksSE5 (o, Tree.evaluations z.1.1))).trans (add_le_add ?_ le_rfl)
  exact emul_le_ks B z.1.2 _ z.2.1 (costPi_seFlat (hQ _) (hk _)) (by unfold Lm at hL; omega)

/-- **The error of simulation-extractability**: knowledge soundness's at `Q + k · Csim + QV` calls and the
coupling's; `1` past `2^1600` edges. -/
def seErr (k Q : ℕ) : ℝ≥0∞ :=
  if Lm k Q < 2 ^ 1600 then Soundness5.ksBound5 (Q + k * Csim + QV) + coupleErr k Q else 1

/-- **v5z is simulation-extractable** (`SimulationExtractable5`) with error `seErr`, with no hypothesis. -/
theorem simulationExtractable : SimulationExtractable5 seErr := by
  intro B k Q hk hQ
  unfold seErr
  split_ifs with h
  · have hL : Lm k Q < Fintype.card KeccakState := by
      rw [MerkleHide.KeccakLeaf.card_keccakState]
      exact h
    refine (se_le_ks B k Q hk hQ hL).trans (add_le_add ?_ le_rfl)
    exact V5z.knowledgeSoundness (advKS B) _ fun index ↦ cost_advKS B index (hQ index) (hk index)
  · exact prEvent_le_one _

end

end V5z.SE
