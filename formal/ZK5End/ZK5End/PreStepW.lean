-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: `StepW` behind a pre-proof phase (`StepWPre`), from `W`'s single-table statement (`AdaptiveSimW2`,
-- `ZK5End.StepWTW2`) at the environment `preWP₀ A … postWP₂ D` (`ZK5End.PreEnv`) and the bad opening's bound
-- (`FlagW2Pre`).
import ZK5End.PreStepT

/-!
# `StepW` with a pre-proof phase

* **`hyb5Pre_eqd_adaptW2`**: `hyb5Pre simW simT A D` is, in distribution, `W`'s adaptive experiment at the
  environment `preWP₀ A, preWP₁, midWP₁ D, midWP₂ D, postWP₁ D, postWP₂ D` (outside the relation both are `false`).
* **`costWP`**: that environment's calls, at most `4 Q + QrWTT + Qpre` with `T`'s operations counted `qoTT` each.
* **`stepWPre_of`**, **`stepWPre_tight`**: `StepWPre fun Qpre Q ↦ epsW εOneW κT (4 Q + QrWTT + Qpre) + δ Qpre Q`
  given `FlagW2Pre goodW δ`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable {σ : Type}

open Classical in
/-- `W`'s environment's `pre₁` at the phase's output `x`, `false` outside the relation. -/
def preW₁R (x : PX σ) (pad : Fin padRows → K × K × K) :
    OracleComp RandomPermutationOracles (Bool ⊕ (StW × (Fin wLayout.dataDim → K))) :=
  if Relation x.2.1 x.2.2 then preW₁ x.2.2 pad else pure (.inl false)

open Classical in
theorem adaptBodyW2_P (simW simT : Bool) (A : PreAdv5 σ) (D : σ → Distinguisher5) :
    adaptBodyW2 simW simT (preWP₀ A) preWP₁ (midWP₁ D) (midWP₂ D) (postWP₁ D) (postWP₂ D) =
      liftSim A >>= fun x ↦ adaptBodyW2 simW simT preW₀ (preW₁R x) (midW₁ x.2.1 (D x.1)) (midW₂ x.2.1 (D x.1))
        (postW₁ (D x.1)) (postT (D x.1)) := by
  unfold adaptBodyW2 preWP₀
  simp only [liftSim, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
  refine bind_congr fun x ↦ bind_congr fun p ↦ bind_congr fun r ↦ ?_
  unfold preWP₁ preW₁R
  by_cases h : Relation x.2.1 x.2.2
  · simp only [h, ite_true, simulateQ_map, bind_map_left]
    refine bind_congr fun e ↦ ?_
    rcases e with b | ⟨st₁, dW⟩
    · rfl
    · simp only [Sum.map_inr]
      refine bind_congr fun pW ↦ ?_
      unfold midWP₁
      simp only [simulateQ_map, bind_map_left]
      refine bind_congr fun e₁ ↦ ?_
      rcases e₁ with b | ⟨st₂, tt⟩
      · rfl
      · simp only [Sum.map_inr]
        refine bind_congr fun pT ↦ ?_
        unfold midWP₂
        simp only [simulateQ_map, bind_map_left]
        refine bind_congr fun e₂ ↦ ?_
        rcases e₂ with b | ⟨st₃, cW, clW⟩
        · rfl
        · simp only [Sum.map_inr]
          refine bind_congr fun oW ↦ ?_
          unfold postWP₁
          simp only [simulateQ_map, bind_map_left]
          refine bind_congr fun e₃ ↦ ?_
          rcases e₃ with b | ⟨st₄, cT, clT⟩
          · rfl
          · simp only [Sum.map_inr]
            rfl
  · simp only [h, ite_false, simulateQ_pure, pure_bind]

/-- Outside the relation, `W`'s experiment's run returns `false`. -/
theorem adaptBodyW2_false (simW simT : Bool) {σ₁ σ₂ σ₃ σ₄ : Type}
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (post₂ : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) :
    adaptBodyW2 simW simT preW₀
        (fun _ ↦ (pure (.inl false) : OracleComp RandomPermutationOracles (Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K)))))
        mid₁ mid₂ post₁ post₂ =
      (do
        let _ ← liftSim preW₀
        let _ ← liftSim (sampleWords wLayout.maskDim)
        pure ()) >>= fun _ ↦ pure false := by
  unfold adaptBodyW2
  simp only [liftSim, simulateQ_pure, bind_assoc, pure_bind]

open Classical in
/-- **`hyb5Pre` is `W`'s adaptive experiment** at the environment behind the pre-proof phase, in distribution. -/
theorem hyb5Pre_eqd_adaptW2 (simW simT : Bool) (A : PreAdv5 σ) (D : σ → Distinguisher5) :
    hyb5Pre simW simT A D =ᵈ
      adaptExpW2 simW simT (preWP₀ A) preWP₁ (midWP₁ D) (midWP₂ D) (postWP₁ D) (postWP₂ D) := by
  unfold hyb5Pre adaptExpW2
  rw [adaptBodyW2_P]
  simp only [StateT.run'_eq, StateT.run_bind, map_bind]
  refine EvalDistEq.bind_right _ fun p ↦ ?_
  by_cases h : Relation p.1.2.1 p.1.2.2
  · have e : preW₁R p.1 = preW₁ p.1.2.2 := by
      funext pad; simp only [preW₁R, h, ite_true]
    simp only [h, ite_true, e]
    rw [hyb5_body_eqW2]
  · have e : preW₁R (σ := σ) p.1 = fun _ ↦ pure (.inl false) := by
      funext pad; simp only [preW₁R, h, ite_false]
    simp only [h, ite_false, e]
    rw [adaptBodyW2_false]
    exact ((run'_bind_const _ false p.2).trans EvalDistEq.rfl).symm

/-! ### The calls -/

theorem queryCost_preWP₀ {A : PreAdv5 σ} {Qpre : ℕ} (hA : QCR A Qpre) : QCR (preWP₀ A) Qpre := by
  unfold preWP₀
  exact hA.bind_le (b := 0) (fun x ↦ queryCost_preW₀.bind_le (b := 0) (fun _ ↦ qcr_pure _ 0) le_rfl)
    (by omega)

/-- **The calls of `W`'s environment behind a pre-proof phase.** -/
theorem costWP (A : PreAdv5 σ) (D : σ → Distinguisher5) {Qpre Q : ℕ} (hA : QCR A Qpre)
    (hD : ∀ st proof, QCR (D st proof) Q) :
    ∃ Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ : ℕ, Q₀ + Q₁ + Q₂ + Q₃ + Q₄ + Q₅ + 2 * qoTT ≤ 4 * Q + QrWTT + Qpre ∧
      QCR (preWP₀ A) Q₀ ∧ (∀ s, QCR (preWP₁ (σ := σ) s) Q₁) ∧ (∀ s c, QCR (midWP₁ D s c) Q₂) ∧
      (∀ s c, QCR (midWP₂ D s c) Q₃) ∧ (∀ s o, QCR (postWP₁ D s o) Q₄) ∧ (∀ s o, QCR (postWP₂ D s o) Q₅) ∧
      (∀ s c, ShortClaims wLayout.n (midWP₂ D s c)) ∧ (∀ s o, ShortClaims tLayout.n (postWP₁ D s o)) := by
  refine ⟨Qpre, E2ECompleteness.Pcs.Cost.comCost 24, 2 + Q, 8 + Q, qpo24T + Q, Q, ?_,
    queryCost_preWP₀ hA, fun s ↦ ?_, fun s c ↦ qcr_map _ (queryCost_midW₁ _ _ (hD s.1.1) _ _),
    fun s c ↦ qcr_map _ (queryCost_midW₂ _ _ (hD s.1.1) _ _), fun s o ↦ qcr_map _ (queryCost_postW₁T _ (hD s.1.1) _ _),
    fun s o ↦ queryCost_postT _ (hD s.1.1) _ _, fun s c ↦ shortClaims_map _ (shortClaims_midW₂ _ _ (hD s.1.1) _ _),
    fun s o ↦ shortClaims_map _ (shortClaims_postW₁ _ (hD s.1.1) _ _)⟩
  · unfold QrWTT qIdxT
    omega
  · unfold preWP₁
    split
    · exact qcr_map _ (queryCost_preW₁ _ _)
    · exact qcr_pure _ _

/-! ### `StepWPre` -/

/-- **`StepWPre` from `W`'s single-table statement and the bad opening's bound behind the pre-proof phase**,
`T`'s operations counted `qoTT` each. -/
theorem stepWPre_of {good : List E → Prop} {ε : ℕ → ℝ≥0∞} {δ : ℕ → ℕ → ℝ≥0∞}
    (hA : AdaptiveSimW2 good true qoTT ε) (hflag : FlagW2Pre good δ) :
    StepWPre fun Qpre Q ↦ ε (4 * Q + QrWTT + Qpre) + δ Qpre Q := by
  intro σ A D Qpre Q hA' hD
  obtain ⟨Q₀, Q₁, Q₂, Q₃, Q₄, Q₅, hsum, h₀, h₁, h₂, h₃, h₄, h₅, hs₂, hs₄⟩ := costWP A D hA' hD
  have h := hA (preWP₀ A) preWP₁ (midWP₁ D) (midWP₂ D) (postWP₁ D) (postWP₂ D) Q₀ Q₁ Q₂ Q₃ Q₄ Q₅
    (4 * Q + QrWTT + Qpre) hsum h₀ h₁ h₂ h₃ h₄ h₅ hs₂ hs₄
  show Within (hyb5Pre false true A D) (hyb5Pre true true A D) _
  refine Within.of_evalDistEq (hyb5Pre_eqd_adaptW2 false true A D) (hyb5Pre_eqd_adaptW2 true true A D) ?_
  exact Within.mono h (add_le_add le_rfl (hflag A D Qpre Q hA' hD))

/-- **`StepWPre`, tight**: within `epsW εOneW κT (4 Q + QrWTT + Qpre) + δ Qpre Q`, given `FlagW2Pre goodW δ`. -/
theorem stepWPre_tight [SampleableType (Fin wLayout.maskDim → K)] [SampleableType (Fin tLayout.maskDim → K)]
    [Fintype Digest] {δ : ℕ → ℕ → ℝ≥0∞} (hflag : FlagW2Pre goodW δ) :
    StepWPre fun Qpre Q ↦ GlueW.epsW V5z.Assemble.εOneW GlueW.κT (4 * Q + QrWTT + Qpre) + δ Qpre Q :=
  stepWPre_of (GlueW.adaptiveSimW2_of_noConfLT V5z.Assemble.adaptOne_W
    (GlueW.noConf_shift GlueW.noConfBoundWL qoTT_le_qoT)) hflag

end

/-! ### Axioms -/

/-- info: 'V5z.StepWT.hyb5Pre_eqd_adaptW2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hyb5Pre_eqd_adaptW2

/-- info: 'V5z.StepWT.stepWPre_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stepWPre_tight

end V5z.StepWT
