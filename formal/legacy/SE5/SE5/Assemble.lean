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
  simp only [seExperiment5, StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_eq_bind_pure_comp, bind_assoc,
    pure_bind, Function.comp_apply]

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

/-- The setup's run adds at most its cost, at any computation and any bound (so that the kernel never meets
the concrete ones). -/
theorem setup_size {α : Type} (X : OracleComp RandomPermutationOracles α) (Q0 : ℕ)
    (hX : QueryCostAtMost X permutationCallCost Q0) (z : α × (PE × PE))
    (hz : z ∈ support ((liftSim X).run simS₀)) : z.2.2 = [] ∧ z.2.1.length ≤ Q0 := by
  obtain ⟨hP, hE⟩ := size_liftSim X hX [] [] z hz
  exact ⟨hP, by simpa using hE⟩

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
  have hcs := queryCost_setup
  generalize setupWith5 queryPermutation = X at hz hcs
  obtain ⟨hP, hE⟩ := setup_size X QS hcs z hz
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

/-! ### The error in numbers -/

theorem QV_le : QV ≤ 2 ^ 19 := by decide +kernel

theorem QS_eq : QS = 2621464 := by
  simp only [QS, E2ECompleteness.Pcs.Cost.comCost]
  norm_num

/-- **The error in numbers**: for `Q + k · 2^32 ≤ 2^63`, `seErr k Q ≤ (Q + k · 2^31 + 2^23) · 2^-126 + 2^-234`. -/
theorem seErr_le {k Q : ℕ} (h : Q + k * 2 ^ 32 ≤ 2 ^ 63) :
    seErr k Q ≤ ((Q + k * 2 ^ 31 + 2 ^ 23 : ℕ) : ℝ≥0∞) * hw ^ 126 + hw ^ 234 := by
  obtain ⟨-, h2, h3⟩ := nums
  have hQV := QV_le
  have hL : Lm k Q ≤ 2 ^ 100 := by
    unfold Lm; rw [QS_eq, h2, h3]; omega
  unfold seErr
  simp only [show Lm k Q < 2 ^ 1600 by omega, ↓reduceIte]
  have hks := Soundness5.ksBound5_le (Q + k * Csim + QV) (by rw [h2]; omega)
  have hA : ((Q + k * Csim + QV + 2 ^ 22 : ℕ) : ℝ≥0∞) ≤ ((Q + k * 2 ^ 31 + 2 ^ 23 : ℕ) : ℝ≥0∞) := by
    rw [h2]; exact_mod_cast (show Q + k * 1224442758 + QV + 2 ^ 22 ≤ Q + k * 2 ^ 31 + 2 ^ 23 by omega)
  have hQp : ((Q + k * Csim + QV : ℕ) : ℝ≥0∞) ≤ 2 ^ 64 := by
    rw [h2]; exact_mod_cast (show Q + k * 1224442758 + QV ≤ 2 ^ 64 by omega)
  have hKP : ((k * Pmax : ℕ) : ℝ≥0∞) ≤ 2 ^ 58 := by
    rw [h3]; exact_mod_cast (show k * 41943040 ≤ 2 ^ 58 by omega)
  have hF : ((Q + (Csim + Pmax) * k : ℕ) : ℝ≥0∞) ≤ 2 ^ 64 := by
    rw [h2, h3]; exact_mod_cast (show Q + (1224442758 + 41943040) * k ≤ 2 ^ 64 by omega)
  have hc := cInv_le hL
  have hβ := βcall_Csim_le (Nm k Q) (by unfold Nm; rw [QS_eq, h2, h3]; omega)
  have t1 : ((Q + k * Csim + QV : ℕ) : ℝ≥0∞) * (((k * Pmax : ℕ) : ℝ≥0∞) * cInv KeccakState (Lm k Q)) ≤ hw ^ 236 :=
    calc _ ≤ 2 ^ 64 * (2 ^ 58 * hw ^ (1477 + 122)) := mul_le_mul' hQp (mul_le_mul' hKP hc)
      _ = 2 ^ 122 * hw ^ (1477 + 122) := by ring
      _ = hw ^ 1477 := two_pow_mul_hw' 1477 122
      _ ≤ hw ^ 236 := hw_le (by norm_num)
  have t2 : ((Q + (Csim + Pmax) * k : ℕ) : ℝ≥0∞) * βcall (Nm k Q) Csim ≤ hw ^ 236 :=
    calc _ ≤ 2 ^ 64 * hw ^ (236 + 64) := mul_le_mul' hF hβ
      _ = hw ^ 236 := two_pow_mul_hw' 236 64
  have t3 : hw ^ 378 ≤ hw ^ 236 := hw_le (by norm_num)
  calc Soundness5.ksBound5 (Q + k * Csim + QV) + coupleErr k Q
      ≤ (((Q + k * Csim + QV + 2 ^ 22 : ℕ) : ℝ≥0∞) * hw ^ 126 + hw ^ 378) + (hw ^ 236 + hw ^ 236) :=
        add_le_add hks (add_le_add t1 t2)
    _ ≤ (((Q + k * 2 ^ 31 + 2 ^ 23 : ℕ) : ℝ≥0∞) * hw ^ 126 + hw ^ 236) + (hw ^ 236 + hw ^ 236) := by
        gcongr
    _ ≤ ((Q + k * 2 ^ 31 + 2 ^ 23 : ℕ) : ℝ≥0∞) * hw ^ 126 + (hw ^ 236 + hw ^ 236 + hw ^ 236 + hw ^ 236) := by
        rw [add_assoc, add_assoc, add_assoc]
        gcongr
        exact le_add_self
    _ = ((Q + k * 2 ^ 31 + 2 ^ 23 : ℕ) : ℝ≥0∞) * hw ^ 126 + hw ^ 234 := by
        congr 1
        calc hw ^ 236 + hw ^ 236 + hw ^ 236 + hw ^ 236 = 2 ^ 2 * hw ^ (234 + 2) := by ring
          _ = hw ^ 234 := two_pow_mul_hw' 234 2

end

end V5z.SE
