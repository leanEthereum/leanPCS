-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (several proofs): the hybrid chain `real = G_K ≈ … ≈ G_0 = ideal`, each step by the pre-proof theorem.
import ZK5End.MultiStep

/-!
# The chain

**`step`**: given `WiringCheck5` and a bound `β` on one simulated proof's bad programming (`FlagCall β N`),
`G_{i+1}` and `G_i` are within `eD + ζPre (Q + i · Creal) (Q + K · Csim) + eD` (`step_real`, `zeroKnowledge_pre`,
`step_ideal`). **`chain`**: the real experiment with several proofs is within `∑_{i < K}` of these of the ideal one.
-/

namespace V5z.Multi

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open scoped ENNReal

set_option autoImplicit false

attribute [local irreducible] V5z.sampleCoins5

noncomputable section

theorem within_refl (A : ProbComp Bool) : V5z.Within A A 0 := ⟨le_self_add, le_self_add⟩

theorem within_symm {A B : ProbComp Bool} {ε : ℝ≥0∞} (h : V5z.Within A B ε) : V5z.Within B A ε := ⟨h.2, h.1⟩

theorem within_mono {A B : ProbComp Bool} {ε δ : ℝ≥0∞} (h : V5z.Within A B ε) (hle : ε ≤ δ) : V5z.Within A B δ :=
  ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩

/-- The error of step `i`. -/
def stepErr (Kr Q : ℕ) (β : ℝ≥0∞) (i : ℕ) : ℝ≥0∞ := eD Kr Q β + V5z.ζPre (Q + i * Creal) (Qd Kr Q) + eD Kr Q β

theorem qca_preAdv (A : MultiAdv5) (i : ℕ) {Q : ℕ} (hQ : QueryCostAtMost A piCost Q) :
    QueryCostAtMost (preAdv A i) permutationCallCost (Q + i * Creal) :=
  qca_map _ (qca_cut A i hQ)

theorem qca_postD (Qd' : ℕ) (st : CutOut Bool) (p : Option Proof5) :
    QueryCostAtMost (postD Qd' st p) permutationCallCost Qd' := by
  rcases st with b | ⟨r, k⟩
  · exact qca_pure _ _ _
  · exact qca_capRPO _ _

/-- **The hybrid step.** -/
theorem step [SampleableType (Fin wLayout.maskDim → K)] [SampleableType (Fin tLayout.maskDim → K)]
    [Fintype Digest] (hW : C5.WiringCheck5) (A : MultiAdv5) {Kr Q : ℕ} (hQ : QueryCostAtMost A piCost Q)
    (hK : QueryCostAtMost A reqCost Kr) {β : ℝ≥0∞} {N : ℕ} (hβ : FlagCall β N)
    (hN : L0 Kr Q + (Q + (Csim + Pmax) * Kr) ≤ N) (hL : Lmx Kr Q < Fintype.card KeccakState) {i : ℕ}
    (hi : i < Kr) :
    V5z.Within ((hybRun (i + 1) A 0).run' simS₀) ((hybRun i A 0).run' simS₀) (stepErr Kr Q β i) := by
  have hpre := V5z.zeroKnowledge_pre hW (preAdv A i) (postD (Qd Kr Q)) (Q + i * Creal) (Qd Kr Q)
    (qca_preAdv A i hQ) (qca_postD _)
  have h₂ : V5z.Within (V5z.pcsExperiment5Pre (realPcs queryPermutation nonceFuel) (preAdv A i) (postD (Qd Kr Q)))
      (V5z.idealExperiment5Pre simS₀ simulator5 progOracle (preAdv A i) (postD (Qd Kr Q)))
      (V5z.ζPre (Q + i * Creal) (Qd Kr Q)) := hpre
  exact ((step_real A hQ hK hβ hN hL hi).trans h₂).trans (within_symm (step_ideal A hQ hK hβ hN hL hi))

/-- **The chain**: `G_n` within the steps' errors below `n` of `G_0`. -/
theorem chain_n [SampleableType (Fin wLayout.maskDim → K)]
    [SampleableType (Fin tLayout.maskDim → K)] [Fintype Digest] (hW : C5.WiringCheck5) (A : MultiAdv5)
    {Kr Q : ℕ} (hQ : QueryCostAtMost A piCost Q) (hK : QueryCostAtMost A reqCost Kr) {β : ℝ≥0∞} {N : ℕ}
    (hβ : FlagCall β N) (hN : L0 Kr Q + (Q + (Csim + Pmax) * Kr) ≤ N) (hL : Lmx Kr Q < Fintype.card KeccakState) :
    ∀ n, n ≤ Kr → V5z.Within ((hybRun n A 0).run' simS₀) ((hybRun 0 A 0).run' simS₀)
      (∑ i ∈ Finset.range n, stepErr Kr Q β i) := by
  intro n
  induction n with
  | zero => intro _; simpa using within_refl _
  | succ n ih =>
    intro hn
    have h := (step hW A hQ hK hβ hN hL (i := n) (by omega)).trans (ih (by omega))
    rw [Finset.sum_range_succ]
    exact within_mono h (le_of_eq (add_comm _ _))

/-- **Several proofs, the real experiment within the sum of the steps' errors of the ideal one.** -/
theorem chain [SampleableType (Fin wLayout.maskDim → K)] [SampleableType (Fin tLayout.maskDim → K)]
    [Fintype Digest] (hW : C5.WiringCheck5) (A : MultiAdv5) {Kr Q : ℕ} (hQ : QueryCostAtMost A piCost Q)
    (hK : QueryCostAtMost A reqCost Kr) {β : ℝ≥0∞} {N : ℕ} (hβ : FlagCall β N)
    (hN : L0 Kr Q + (Q + (Csim + Pmax) * Kr) ≤ N) (hL : Lmx Kr Q < Fintype.card KeccakState) :
    V5z.Within (realExperiment5Multi A) (idealExperiment5Multi simS₀ simulator5 progOracle A)
      (∑ i ∈ Finset.range Kr, stepErr Kr Q β i) := by
  rw [real_eq_hyb A Kr hK, ideal_eq_hyb]
  exact chain_n hW A hQ hK hβ hN hL Kr le_rfl

end

end V5z.Multi
