-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: `StepT` behind a pre-proof phase (`StepTPre`), from `T`'s single-table statement (`AdaptiveSimT`,
-- `ZK5End.StepWTT`) at the environment `preTP₀ A … postTP D` (`ZK5End.PreEnv`) and the bad opening's bound
-- (`FlagTPre`).
import ZK5End.PreEnv
import ZK5End.TightSteps
import ZK5End.Assemble

/-!
# `StepT` with a pre-proof phase

* **`realExperiment5Pre_eq`**: the real experiment with a pre-proof phase is `hyb5Pre false false`.
* **`hyb5Pre_eqd_adaptT`**: `hyb5Pre simW simT A D` is, in distribution, `T`'s adaptive experiment at the
  environment `preTP₀ A, preTP₁, preTP₂ D, midTP₁ D, midTP₂ D, postTP D` (the pre-proof phase in `pre₀`; outside the
  relation both are `false`).
* **`costTP`**: that environment's calls, `Qpre` for `pre₀`, the rest as in `costTT`: at most
  `4 Q + QrTWT + Qpre` with `W`'s operations counted `qoWT` each.
* **`stepTPre_of`**, **`stepTPre_tight`**: `StepTPre fun Qpre Q ↦ εOneT (4 Q + QrTWT + Qpre) + δ Qpre Q` given
  `FlagTPre goodT δ`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable {σ : Type}

/-! ### The real experiment -/

open Classical in
/-- **The real experiment with a pre-proof phase is the hybrid with no table simulated.** -/
theorem realExperiment5Pre_eq (A : PreAdv5 σ) (D : σ → Distinguisher5) :
    realExperiment5Pre A D = hyb5Pre false false A D := by
  unfold realExperiment5Pre pcsExperiment5Pre hyb5Pre
  rw [runWithRandomPermutation_eq]
  simp only [simulateQ_bind]
  refine congrArg (fun x ↦ StateT.run' x simS₀) (bind_congr fun x ↦ ?_)
  by_cases h : Relation x.2.1 x.2.2
  · simp only [h, ite_true, simulateQ_bind]
    refine bind_congr fun coins ↦ ?_
    rw [show simulateQ progOracle (proveWithPcs5 queryPermutation (realPcs queryPermutation nonceFuel) nonceFuel
        circuit5 x.2.1 (cells5 x.2.2) (RunCoins.ofCoins5 coins)) = _ from
      proveWithPcs5_hom (simHom progOracle) queryPermutation _ _ _ _ _ _]
    have hc : ∀ μ t, (hybPcs false false).commit μ t = (fun p ↦ (realH p.1, p.2)) <$>
        (mapPcs (realPcs queryPermutation nonceFuel) (simHom progOracle)).commit μ t := by
      intro μ t
      simp only [hybPcs, Bool.false_eq_true, and_false, or_self, ite_false, mapPcs, realPcs, simHom,
        simulateQ_bind, simulateQ_pure, map_bind, map_pure]
      rw [show simulateQ progOracle (commitmentWith queryPermutation μ t) = commitmentWith simPerm μ t from
        commitmentWith_hom (simHom progOracle) _ _ _]
      rfl
    have ho : ∀ h c cl, (hybPcs false false).openClaim (realH h) c cl =
        (mapPcs (realPcs queryPermutation nonceFuel) (simHom progOracle)).openClaim h c cl := fun h c cl ↦
      simOpen_realH h c cl
    rw [← proveWithPcs5_mapH _ realH _ (hybPcs false false) hc ho]
    rfl
  · simp only [h, ite_false, simulateQ_pure]

/-! ### Generic: a run ending in a constant -/

theorem run'_bind_const {S α : Type} (X : StateT S ProbComp α) (b : Bool) (s : S) :
    (X >>= fun _ ↦ (pure b : StateT S ProbComp Bool)).run' s =ᵈ (pure b : StateT S ProbComp Bool).run' s := by
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure]
  exact OracleComp.EvalDistEq.bind_const _ _

/-! ### `T`'s environment with the phase's output bound -/

open Classical in
/-- `T`'s environment at the phase's output `x`, `pre₂` `false` outside the relation. -/
def preT₂R (x : PX σ) (D : σ → Distinguisher5) (st : StT) (c : Commitment) :
    OracleComp RandomPermutationOracles (Bool ⊕ ((StT × Commitment × PreT) × MaskKer.TData)) :=
  if Relation x.2.1 x.2.2 then preT₂ x.2.1 (D x.1) st c else pure (.inl false)

open Classical in
theorem adaptBodyT_P (simW simT : Bool) (A : PreAdv5 σ) (D : σ → Distinguisher5) :
    adaptBodyT simW simT (preTP₀ A) preTP₁ (preTP₂ D) (midTP₁ D) (midTP₂ D) (postTP D) =
      liftSim A >>= fun x ↦ adaptBodyT simW simT preT₀ (preT₁ x.2.2) (preT₂R x D) (midT₁ x.2.1 (D x.1))
        (midT₂ (D x.1)) (postT (D x.1)) := by
  unfold adaptBodyT preTP₀
  simp only [liftSim, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
  refine bind_congr fun x ↦ bind_congr fun p ↦ bind_congr fun r ↦ ?_
  unfold preTP₁
  simp only [simulateQ_map, bind_map_left]
  refine bind_congr fun q ↦ bind_congr fun pW ↦ ?_
  unfold preTP₂ preT₂R
  by_cases h : Relation x.2.1 x.2.2
  · simp only [h, ite_true, simulateQ_map, bind_map_left]
    refine bind_congr fun e ↦ ?_
    rcases e with b | ⟨st₂, dt⟩
    · rfl
    · simp only [Sum.map_inr]
      refine bind_congr fun pT ↦ ?_
      unfold midTP₁
      simp only [simulateQ_map, bind_map_left]
      refine bind_congr fun e₁ ↦ ?_
      rcases e₁ with b | ⟨st₃, cW, clW⟩
      · rfl
      · simp only [Sum.map_inr]
        refine bind_congr fun oW ↦ ?_
        unfold midTP₂
        simp only [simulateQ_map, bind_map_left]
        refine bind_congr fun e₂ ↦ ?_
        rcases e₂ with b | ⟨st₄, cT, clT⟩
        · rfl
        · simp only [Sum.map_inr]
          rfl
  · simp only [h, ite_false, simulateQ_pure, pure_bind]

/-- Outside the relation, `T`'s experiment's run returns `false`. -/
theorem adaptBodyT_false (simW simT : Bool) {σ₂ σ₃ σ₄ : Type} (w : Secret)
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (post : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) :
    adaptBodyT simW simT preT₀ (preT₁ w)
        (fun _ _ ↦ (pure (.inl false) : OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × MaskKer.TData))))
        mid₁ mid₂ post =
      (do
        let st₀ ← liftSim preT₀
        let _ ← liftSim (sampleWords tLayout.maskDim)
        let q ← liftSim (preT₁ w st₀)
        let _ ← (hybPcs simW simT).commit wLayout.n q.2
        pure ()) >>= fun _ ↦ pure false := by
  unfold adaptBodyT
  simp only [liftSim, simulateQ_pure, bind_assoc, pure_bind]

open Classical in
/-- **`hyb5Pre` is `T`'s adaptive experiment** at the environment behind the pre-proof phase, in distribution. -/
theorem hyb5Pre_eqd_adaptT (simW simT : Bool) (A : PreAdv5 σ) (D : σ → Distinguisher5) :
    hyb5Pre simW simT A D =ᵈ
      adaptExpT simW simT (preTP₀ A) preTP₁ (preTP₂ D) (midTP₁ D) (midTP₂ D) (postTP D) := by
  unfold hyb5Pre adaptExpT
  rw [adaptBodyT_P]
  simp only [StateT.run'_eq, StateT.run_bind, map_bind]
  refine EvalDistEq.bind_right _ fun p ↦ ?_
  by_cases h : Relation p.1.2.1 p.1.2.2
  · have e : preT₂R p.1 D = preT₂ p.1.2.1 (D p.1.1) := by
      funext st c; simp only [preT₂R, h, ite_true]
    simp only [h, ite_true, e]
    rw [hyb5_body_eqT]
  · have e : preT₂R p.1 D = fun _ _ ↦ pure (.inl false) := by
      funext st c; simp only [preT₂R, h, ite_false]
    simp only [h, ite_false, e]
    rw [adaptBodyT_false]
    exact ((run'_bind_const _ false p.2).trans EvalDistEq.rfl).symm

/-! ### The calls -/

theorem qcr_map {α β : Type} {X : OracleComp RandomPermutationOracles α} {n : ℕ} (f : α → β) (h : QCR X n) :
    QCR (f <$> X) n := by
  rw [map_eq_bind_pure_comp]
  exact h.bind_le (b := 0) (fun _ ↦ qcr_pure _ 0) (by omega)

theorem shortClaims_map {τ τ' : Type} {n : ℕ}
    {X : OracleComp RandomPermutationOracles (Bool ⊕ (τ × Commitment × Claim))} (g : τ → τ')
    (h : ShortClaims n X) :
    ShortClaims n (Sum.map id (fun q ↦ (g q.1, q.2)) <$> X) := by
  intro st c cl hm
  rw [support_map] at hm
  obtain ⟨e, he, hfe⟩ := hm
  rcases e with b | ⟨q, c', cl'⟩
  · simp at hfe
  · simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at hfe
    obtain ⟨-, -, rfl⟩ := hfe
    exact h q c' cl' he

theorem queryCost_preTP₀ {A : PreAdv5 σ} {Qpre : ℕ} (hA : QCR A Qpre) : QCR (preTP₀ A) Qpre := by
  unfold preTP₀
  exact hA.bind_le (b := 0) (fun x ↦ queryCost_preT₀.bind_le (b := 0) (fun _ ↦ qcr_pure _ 0) le_rfl)
    (by omega)

/-- **The calls of `T`'s environment behind a pre-proof phase.** -/
theorem costTP (A : PreAdv5 σ) (D : σ → Distinguisher5) {Qpre Q : ℕ} (hA : QCR A Qpre)
    (hD : ∀ st proof, QCR (D st proof) Q) :
    ∃ Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ : ℕ, Q₀ + Q₁ + Q₂ + Q₃ + Q₄ + Q₅ + 2 * qoWT ≤ 4 * Q + QrTWT + Qpre ∧
      QCR (preTP₀ A) Q₀ ∧ (∀ s, QCR (preTP₁ (σ := σ) s) Q₁) ∧ (∀ s c, QCR (preTP₂ D s c) Q₂) ∧
      (∀ s c, QCR (midTP₁ D s c) Q₃) ∧ (∀ s o, QCR (midTP₂ D s o) Q₄) ∧ (∀ s o, QCR (postTP D s o) Q₅) ∧
      (∀ s c, ShortClaims wLayout.n (midTP₁ D s c)) := by
  refine ⟨Qpre, E2ECompleteness.Pcs.Cost.comCost 24, 2 + Q, 8 + Q, qpo24T + Q, Q, ?_,
    queryCost_preTP₀ hA, fun s ↦ qcr_map _ (queryCost_preT₁ _ _), fun s c ↦ ?_,
    fun s c ↦ qcr_map _ (queryCost_midT₁ _ _ (hD s.1.1) _ _), fun s o ↦ qcr_map _ (queryCost_midT₂T _ (hD s.1.1) _ _),
    fun s o ↦ queryCost_postT _ (hD s.1.1) _ _, fun s c ↦ shortClaims_map _ (shortClaims_midT₁ _ _ (hD s.1.1) _ _)⟩
  · unfold QrTWT qIdxT
    omega
  · unfold preTP₂
    split
    · exact qcr_map _ (queryCost_preT₂ _ _ (hD s.1.1) _ _)
    · exact qcr_pure _ _

/-! ### `StepTPre` -/

/-- **`StepTPre` from `T`'s single-table statement and the bad opening's bound behind the pre-proof phase**,
`W`'s operations counted `qoWT` each. -/
theorem stepTPre_of {good : List E → Prop} {ε : ℕ → ℝ≥0∞} {δ : ℕ → ℕ → ℝ≥0∞}
    (hA : AdaptiveSimT good false qoWT ε) (hflag : FlagTPre good δ) :
    StepTPre fun Qpre Q ↦ ε (4 * Q + QrTWT + Qpre) + δ Qpre Q := by
  intro σ A D Qpre Q hA' hD
  obtain ⟨Q₀, Q₁, Q₂, Q₃, Q₄, Q₅, hsum, h₀, h₁, h₂, h₃, h₄, h₅, hs⟩ := costTP A D hA' hD
  have h := hA (preTP₀ A) preTP₁ (preTP₂ D) (midTP₁ D) (midTP₂ D) (postTP D) Q₀ Q₁ Q₂ Q₃ Q₄ Q₅
    (4 * Q + QrTWT + Qpre) hsum h₀ h₁ h₂ h₃ h₄ h₅ hs
  show Within (realExperiment5Pre A D) (hyb5Pre false true A D) _
  rw [realExperiment5Pre_eq]
  refine Within.of_evalDistEq (hyb5Pre_eqd_adaptT false false A D) (hyb5Pre_eqd_adaptT false true A D) ?_
  exact Within.mono h (add_le_add le_rfl (hflag A D Qpre Q hA' hD))

/-- **`StepTPre`, tight**: within `εOneT (4 Q + QrTWT + Qpre) + δ Qpre Q`, given `FlagTPre goodT δ`. -/
theorem stepTPre_tight [SampleableType (Fin wLayout.maskDim → K)] [SampleableType (Fin tLayout.maskDim → K)]
    [Fintype Digest] {δ : ℕ → ℕ → ℝ≥0∞} (hflag : FlagTPre goodT δ) :
    StepTPre fun Qpre Q ↦ V5z.Assemble.εOneT (4 * Q + QrTWT + Qpre) + δ Qpre Q :=
  stepTPre_of (adaptiveSimT_of_adaptOne_qoWT V5z.Assemble.adaptOne_T) hflag

end

/-! ### Axioms -/

/-- info: 'V5z.StepWT.realExperiment5Pre_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms realExperiment5Pre_eq

/-- info: 'V5z.StepWT.hyb5Pre_eqd_adaptT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hyb5Pre_eqd_adaptT

/-- info: 'V5z.StepWT.stepTPre_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stepTPre_tight

end V5z.StepWT
