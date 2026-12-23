-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: the pre-proof flags reduced to the world `true, true` (`flagWF`), from the swaps of `ZK5End.PreFlagT`.
import ZK5End.PreFlagT
import ZK5End.StepWTFlagT

/-!
# The pre-proof flags, reduced to `flagWF goodW goodT true`

* **`flagExpT_le_flagWF`** (T2): `T`'s bad opening in the world `false, true` (`T`'s environment) is at most
  `flagWF goodW goodT false` (`W`'s environment, `T`'s bad claim carried into `W`'s commitment): the two runs make
  the same calls; `W`'s opening and the index's only gate `T`'s claim.
* **`flagWP_le_flagWF`** (W0): `W`'s pre-proof flag is at most `flagWF goodW goodT false`.
* **`flagTP_swap`** (T1), **`flagWF_swap`** (W1): the swaps at the environments behind the pre-proof phase, at
  `3 Q + QrTWT + Qpre` and `2 Q + QrWTT + Qpre` calls.
* **`flagTPre_le`**, **`flagWPre_le`** (and `'`, the instances supplied): the pre-proof flags at most
  `flagWF goodW goodT true` plus `εFlag tLayout (3 Q + QrTWT + Qpre) + εFlag wLayout (2 Q + QrWTT + Qpre)`
  (`T`'s), `εFlag wLayout (2 Q + QrWTT + Qpre)` (`W`'s); **`εFlag_T_le`**, **`εFlag_W_le`**:
  `εFlag L N ≤ (N + 2^30) · 2^-180`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable {σ : Type}

theorem prT_pure_eq_false {b : Bool} (h : b = false) (s : SimState) :
    Pr{let x ← (pure b : StateT SimState ProbComp Bool).run' s}[x = true] ≤ 0 := by
  subst h
  exact (prT_pure_false s).le

theorem le_prT_pure_true {b : Bool} (h : b = true) (s : SimState) (X : ProbComp Bool) :
    Pr{let x ← X}[x = true] ≤ Pr{let x ← (pure b : StateT SimState ProbComp Bool).run' s}[x = true] := by
  subst h
  refine (prEvent_le_one _).trans (le_of_eq ?_)
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem flagExpT_le_flagWF (A : PreAdv5 σ) (D : σ → Distinguisher5) :
    Pr{let b ← flagExpT goodT false true (preTP₀ A) preTP₁ (preTP₂ D) (midTP₁ D) (midTP₂ D)}[b = true] ≤
      Pr{let b ← flagWF goodW goodT false A D}[b = true] := by
  unfold flagExpT flagWF flagExpW2 preTP₀ preWP₀
  simp only [liftSim, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
  refine prT_mono _ _ _ (fun x s ↦ ?_) _
  unfold preT₀
  simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
  refine prT_mono _ _ _ (fun pad s ↦ ?_) _
  refine prT_mono _ _ _ (fun mW s ↦ ?_) _
  by_cases hR : Relation x.2.1 x.2.2
  · simp only [preWP₁, preTP₂, if_pos hR]
    unfold preW₁ preTP₁ preT₁
    simp only [simulateQ_map, simulateQ_bind, simulateQ_pure, map_bind, bind_assoc, pure_bind, map_pure,
      Sum.map_inr, bind_map_left]
    refine prT_mono _ _ _ (fun mT s ↦ ?_) _
    refine prT_mono _ _ _ (fun ix s ↦ ?_) _
    simp only [if_pos hR]
    rw [witnessTable5_eq _ _ (size_columnCoeffs _) pad mW 0, padCells_coins pad mW 0 0, padCellsT_rfl pad 0 0 mT]
    refine prT_mono _ _ _ (fun pW s ↦ ?_) _
    simp only [simulateQ_map, liftSim_preT₂, midWF₁, liftSim_midW₁, map_bind, bind_assoc, bind_map_left]
    refine prT_mono _ _ _ (fun o s ↦ ?_) _
    rcases o with _ | ⟨pt, dt⟩
    · simp only [map_bind, bind_assoc, bind_map_left, map_pure, pure_bind, Sum.map_inl]
      exact (prT_bind_le _ _ (fun _ s ↦ (prT_pure_false s).le) s).trans zero_le
    · simp only [map_pure, pure_bind, Sum.map_inr]
      rw [embedT_eq dt pad 0 mT]
      refine prT_mono _ _ _ (fun pT s ↦ ?_) _
      simp only [midTP₁, simulateQ_map, liftSim_midT₁, midWF₂, liftSim_midW₂, map_bind, bind_assoc, bind_map_left]
      refine prT_mono _ _ _ (fun o s ↦ ?_) _
      rcases o with _ | ⟨proof, r⟩
      · simp only [map_bind, bind_assoc, bind_map_left, map_pure, pure_bind, Sum.map_inl]
        exact (prT_bind_le _ _ (fun _ s ↦ (prT_pure_false s).le) s).trans zero_le
      · simp only [map_pure, pure_bind, Sum.map_inr]
        by_cases hb : BadOne tLayout goodT (MaskKer.embed 24 dt (RunCoins.ofMaskT mT)) pT.2 r.commitments.table
            (clampN 28 r.claims.copy) = true
        · exact le_prT_pure_true (by simp [hb, BadOpen, bumpC_ne]) s _
        · have hb' := eq_false_of_ne_true hb
          refine (prT_bind_le _ _ (c := 0) (fun oW s ↦ ?_) s).trans zero_le
          rcases oW with _ | oW
          · simp only [midTP₂, midT₂, simulateQ_map, simulateQ_bind, simulateQ_pure, map_bind, bind_assoc, pure_bind,
              map_pure, Sum.map_inl]
            exact prT_bind_le _ _ (fun _ s ↦ (prT_pure_false s).le) s
          · simp only [midTP₂, midT₂, simulateQ_map, simulateQ_bind, map_bind, bind_assoc, bind_map_left]
            refine prT_bind_le _ _ (fun oσ s ↦ ?_) s
            rcases oσ with _ | oσ
            · simp only [simulateQ_bind, simulateQ_pure, map_bind, bind_assoc, pure_bind, map_pure, Sum.map_inl]
              exact prT_bind_le _ _ (fun _ s ↦ (prT_pure_false s).le) s
            · simp only [simulateQ_pure, map_pure, pure_bind, Sum.map_inr]
              exact prT_pure_eq_false hb' s
  · simp only [preWP₁, preTP₁, preTP₂, simulateQ_map, bind_map_left, if_neg hR, simulateQ_pure, pure_bind]
    exact (prT_bind_le _ _ (c := 0) (fun r s ↦ prT_bind_le _ _ (fun q s ↦ prT_bind_le _ _
      (fun pW s ↦ (prT_pure_false s).le) s) s) s).trans zero_le
/-- **(W0)** `W`'s bad opening behind the pre-proof phase is at most `flagWF`'s in the same world (`false, true`):
the same run; `flagWF` makes `W`'s claim's commitment `bumpC wCom` only where `T`'s claim is bad. -/
theorem flagWP_le_flagWF (A : PreAdv5 σ) (D : σ → Distinguisher5) :
    Pr{let b ← flagWP goodW A D}[b = true] ≤ Pr{let b ← flagWF goodW goodT false A D}[b = true] := by
  unfold flagWP flagWF flagExpW2
  simp only [liftSim]
  refine prT_mono _ _ _ (fun st₀ s ↦ ?_) _
  refine prT_mono _ _ _ (fun r s ↦ ?_) _
  refine prT_mono _ _ _ (fun e s ↦ ?_) _
  rcases e with b | ⟨st₁, Dw⟩
  · exact le_rfl
  · dsimp only
    refine prT_mono _ _ _ (fun pW s ↦ ?_) _
    simp only [midWP₁, midWF₁, simulateQ_map, liftSim_midW₁, map_bind, bind_assoc, bind_map_left]
    refine prT_mono _ _ _ (fun o s ↦ ?_) _
    rcases o with _ | ⟨pt, dt⟩
    · simp only [map_bind, bind_assoc, bind_map_left, map_pure, pure_bind, Sum.map_inl]
      exact le_rfl
    · simp only [map_pure, pure_bind, Sum.map_inr]
      refine prT_mono _ _ _ (fun pT s ↦ ?_) _
      simp only [midWP₂, midWF₂, simulateQ_map, liftSim_midW₂, map_bind, bind_assoc, bind_map_left]
      refine prT_mono _ _ _ (fun o s ↦ ?_) _
      rcases o with _ | ⟨proof, r⟩
      · simp only [map_bind, bind_assoc, bind_map_left, map_pure, pure_bind, Sum.map_inl]
        exact le_rfl
      · simp only [map_pure, pure_bind, Sum.map_inr]
        split_ifs
        · exact le_prT_pure_true (by simp [BadOpen, bumpC_ne]) s _
        · exact le_rfl

/-! ### The environments' calls -/

section Costs

variable {Qpre Q : ℕ}

theorem qcr_preTP₀ {A : PreAdv5 σ} (hA : QCR A Qpre) : QCR (preTP₀ A) Qpre := by
  unfold preTP₀
  exact hA.bind_le (b := 0) (fun _ ↦ queryCost_preT₀.bind_le (b := 0) (fun _ ↦ qcr_pure _ _) (by omega))
    (by omega)

theorem qcr_preWP₀ {A : PreAdv5 σ} (hA : QCR A Qpre) : QCR (preWP₀ A) Qpre := by
  unfold preWP₀
  exact hA.bind_le (b := 0) (fun _ ↦ queryCost_preW₀.bind_le (b := 0) (fun _ ↦ qcr_pure _ _) (by omega))
    (by omega)

theorem qcr_preTP₁ (y : PX σ × ((Fin padRows → K × K × K) × (Fin wLayout.maskDim → K))) :
    QCR (preTP₁ y) (E2ECompleteness.Pcs.Cost.comCost 24) :=
  qcrF_map _ (queryCost_preT₁ _ _)

theorem qcr_preWP₁ (y : PX σ × (Fin padRows → K × K × K)) :
    QCR (preWP₁ y) (E2ECompleteness.Pcs.Cost.comCost 24) := by
  unfold preWP₁
  split_ifs
  · exact qcrF_map _ (queryCost_preW₁ _ _)
  · exact qcr_pure _ _

variable {D : σ → Distinguisher5} (hD : ∀ st proof, QCR (D st proof) Q)
include hD

theorem qcr_preTP₂ (y : PX σ × StT) (c : Commitment) : QCR (preTP₂ D y c) (2 + Q) := by
  unfold preTP₂
  split_ifs
  · exact qcrF_map _ (queryCost_preT₂ _ _ (hD y.1.1) _ _)
  · exact qcr_pure _ _

theorem qcr_midTP₁ (y : PX σ × (StT × Commitment × PreT)) (c : Commitment) : QCR (midTP₁ D y c) (8 + Q) :=
  qcrF_map _ (queryCost_midT₁ _ _ (hD y.1.1) _ _)

theorem qcr_midTP₂ (y : PX σ × (StT × V5zCore.ReductionProof5 × Reduced)) (o : Option Compile.Proof) :
    QCR (midTP₂ D y o) (qpo24T + Q) :=
  qcrF_map _ (queryCost_midT₂T _ (hD y.1.1) _ _)

theorem qcr_midWF₁ (y : PX σ × StW) (c : Commitment) : QCR (midWF₁ D y c) (2 + Q) :=
  qcrF_map _ (queryCost_midW₁ _ _ (hD y.1.1) _ _)

theorem qcr_midWF₂ (y : PX σ × ((StW × Commitment × PreT) × Array K)) (c : Commitment) :
    QCR (midWF₂ goodT D y c) (8 + Q) := by
  unfold midWF₂
  exact qcrF_map _ (queryCost_midW₂ _ _ (hD y.1.1) _ _)

theorem short_midTP₁ (y : PX σ × (StT × Commitment × PreT)) (c : Commitment) :
    ShortClaims wLayout.n (midTP₁ D y c) := by
  intro st c' cl h
  unfold midTP₁ at h
  rw [support_map] at h
  obtain ⟨e, he, heq⟩ := h
  rcases e with b | ⟨q, c₁, cl₁⟩
  · simp at heq
  · simp only [Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq] at heq
    obtain ⟨-, -, rfl⟩ := heq
    exact shortClaims_midT₁ _ _ (hD y.1.1) y.2 c q c₁ cl₁ he

theorem short_midWF₂ (y : PX σ × ((StW × Commitment × PreT) × Array K)) (c : Commitment) :
    ShortClaims wLayout.n (midWF₂ goodT D y c) := by
  intro st c' cl h
  unfold midWF₂ at h
  rw [support_map] at h
  obtain ⟨e, he, heq⟩ := h
  rcases e with b | ⟨q, c₁, cl₁⟩
  · simp at heq
  · simp only [Sum.inr.injEq, Prod.mk.injEq] at heq
    obtain ⟨-, -, rfl⟩ := heq
    exact shortClaims_midW₂ _ _ (hD y.1.1) y.2.1 c q c₁ cl₁ he

end Costs

/-! ### The swaps at the environments behind the pre-proof phase -/

/-- **(T1)** `T`'s swap behind the pre-proof phase. -/
theorem flagTP_swap [SampleableType (Fin tLayout.maskDim → K)] [Fintype Digest] {Qpre Q : ℕ} (A : PreAdv5 σ)
    (D : σ → Distinguisher5) (hA : QCR A Qpre) (hD : ∀ st proof, QCR (D st proof) Q) :
    Pr{let b ← flagTP goodT A D}[b = true] ≤
      Pr{let b ← flagExpT goodT false true (preTP₀ A) preTP₁ (preTP₂ D) (midTP₁ D) (midTP₂ D)}[b = true] +
        V5z.FlagStep.εFlag tLayout (3 * Q + QrTWT + Qpre) := by
  unfold flagTP
  exact flagExpT_swap (qo := qoWT) (fun t ↦ (queryCost_commitmentWith _ t).mono (le_max_left _ _))
    (fun tree t c cl hv ↦ (queryCost_proveClaimWith26T tree t c cl hv).mono (le_max_right _ _))
    (preTP₀ A) preTP₁ (preTP₂ D) (midTP₁ D) (midTP₂ D) Qpre (E2ECompleteness.Pcs.Cost.comCost 24) (2 + Q)
    (8 + Q) (qpo24T + Q) _ (by unfold QrTWT qIdxT; omega) (qcr_preTP₀ hA) qcr_preTP₁ (qcr_preTP₂ hD)
    (qcr_midTP₁ hD) (qcr_midTP₂ hD) (short_midTP₁ hD)

/-- **(W1)** `W`'s swap behind the pre-proof phase, `T`'s bad claim carried. -/
theorem flagWF_swap [SampleableType (Fin wLayout.maskDim → K)] [Fintype Digest] {Qpre Q : ℕ} (A : PreAdv5 σ)
    (D : σ → Distinguisher5) (hA : QCR A Qpre) (hD : ∀ st proof, QCR (D st proof) Q) :
    Pr{let b ← flagWF goodW goodT false A D}[b = true] ≤
      Pr{let b ← flagWF goodW goodT true A D}[b = true] + V5z.FlagStep.εFlag wLayout (2 * Q + QrWTT + Qpre) := by
  unfold flagWF
  have hqc : ∀ tt, QCR (GlueW.tCommitM tt) qoTT := fun tt ↦
    (GlueW.queryCost_tCommitM tt).mono (GlueW.tCommit_le_comCost.trans (le_max_left _ _))
  exact flagExpW2_swap (preWP₀ A) preWP₁ (midWF₁ D) (midWF₂ goodT D) goodW (short_midWF₂ hD)
    (Qp := Qpre + E2ECompleteness.Pcs.Cost.comCost 24) (Q₁ := (2 + Q) + (qoTT + (8 + Q)))
    (by unfold QrWTT qIdxT; omega) ((qcr_preWP₀ hA).bind_le qcr_preWP₁ le_rfl)
    (GlueW.queryCost_midE hqc (midWF₁ D) (midWF₂ goodT D) (qcr_midWF₁ hD) (qcr_midWF₂ hD))

/-! ### The pre-proof flags at the world `true, true` -/

/-- **`T`'s pre-proof flag** is at most `flagWF goodW goodT true` plus the two swaps' errors. -/
theorem flagTPre_le [SampleableType (Fin wLayout.maskDim → K)] [SampleableType (Fin tLayout.maskDim → K)]
    [Fintype Digest] {Qpre Q : ℕ} (A : PreAdv5 σ) (D : σ → Distinguisher5) (hA : QCR A Qpre)
    (hD : ∀ st proof, QCR (D st proof) Q) :
    Pr{let b ← flagTP goodT A D}[b = true] ≤
      Pr{let b ← flagWF goodW goodT true A D}[b = true] + V5z.FlagStep.εFlag tLayout (3 * Q + QrTWT + Qpre) +
        V5z.FlagStep.εFlag wLayout (2 * Q + QrWTT + Qpre) :=
  calc _ ≤ _ := flagTP_swap A D hA hD
    _ ≤ (Pr{let b ← flagWF goodW goodT true A D}[b = true] + V5z.FlagStep.εFlag wLayout (2 * Q + QrWTT + Qpre)) +
          V5z.FlagStep.εFlag tLayout (3 * Q + QrTWT + Qpre) :=
        add_le_add ((flagExpT_le_flagWF A D).trans (flagWF_swap A D hA hD)) le_rfl
    _ = _ := by ring

/-- **`W`'s pre-proof flag** is at most `flagWF goodW goodT true` plus `W`'s swap's error. -/
theorem flagWPre_le [SampleableType (Fin wLayout.maskDim → K)] [Fintype Digest] {Qpre Q : ℕ} (A : PreAdv5 σ)
    (D : σ → Distinguisher5) (hA : QCR A Qpre) (hD : ∀ st proof, QCR (D st proof) Q) :
    Pr{let b ← flagWP goodW A D}[b = true] ≤
      Pr{let b ← flagWF goodW goodT true A D}[b = true] + V5z.FlagStep.εFlag wLayout (2 * Q + QrWTT + Qpre) :=
  (flagWP_le_flagWF A D).trans (flagWF_swap A D hA hD)

/-- **The swaps' errors in closed form**: `εFlag L N ≤ (N + 2^30) · 2^-180` at `W` and `T`. -/
theorem εFlag_T_le (N : ℕ) :
    V5z.FlagStep.εFlag tLayout N ≤ ((N : ℝ≥0∞) + 2 ^ 30) * ((2 : ℝ≥0∞) ^ 180)⁻¹ := by
  have hNT : V5zCore.PlainZkTable.nLeaves tLayout ≤ 2 ^ 23 := by rw [V5zCore.PlainZkTable.nLeaves_tLayout]
  rw [V5z.Assemble.inv_two_pow]
  exact V5z.Assemble.εFlag_le_SN N hNT (by decide) V5zCore.PlainZkTable.qp_28_lt le_rfl

theorem εFlag_W_le (N : ℕ) :
    V5z.FlagStep.εFlag wLayout N ≤ ((N : ℝ≥0∞) + 2 ^ 30) * ((2 : ℝ≥0∞) ^ 180)⁻¹ := by
  have hNW : V5zCore.PlainZkTable.nLeaves wLayout ≤ 2 ^ 23 :=
    (show V5zCore.PlainZkTable.nLeaves wLayout ≤ 2 ^ 21 by rw [V5zCore.PlainZkTable.nLeaves_wLayout]).trans
      (by norm_num)
  rw [V5z.Assemble.inv_two_pow]
  exact V5z.Assemble.εFlag_le_SN N hNW (by decide) V5zCore.PlainZkTable.qp_26_lt le_rfl

/-- `flagTPre_le` with its instance arguments supplied (they do not occur in the statement). -/
theorem flagTPre_le' {Qpre Q : ℕ} (A : PreAdv5 σ) (D : σ → Distinguisher5) (hA : QCR A Qpre)
    (hD : ∀ st proof, QCR (D st proof) Q) :
    Pr{let b ← flagTP goodT A D}[b = true] ≤
      Pr{let b ← flagWF goodW goodT true A D}[b = true] + V5z.FlagStep.εFlag tLayout (3 * Q + QrTWT + Qpre) +
        V5z.FlagStep.εFlag wLayout (2 * Q + QrWTT + Qpre) :=
  letI : SampleableType (Fin wLayout.maskDim → K) := @instSampleableTypeFinFunc wLayout.maskDim K _
  letI : SampleableType (Fin tLayout.maskDim → K) := @instSampleableTypeFinFunc tLayout.maskDim K _
  letI : Fintype Digest := instFintypeVector UInt64 4
  flagTPre_le A D hA hD

/-- `flagWPre_le` with its instance arguments supplied. -/
theorem flagWPre_le' {Qpre Q : ℕ} (A : PreAdv5 σ) (D : σ → Distinguisher5) (hA : QCR A Qpre)
    (hD : ∀ st proof, QCR (D st proof) Q) :
    Pr{let b ← flagWP goodW A D}[b = true] ≤
      Pr{let b ← flagWF goodW goodT true A D}[b = true] + V5z.FlagStep.εFlag wLayout (2 * Q + QrWTT + Qpre) :=
  letI : SampleableType (Fin wLayout.maskDim → K) := @instSampleableTypeFinFunc wLayout.maskDim K _
  letI : Fintype Digest := instFintypeVector UInt64 4
  flagWPre_le A D hA hD

end

end V5z.StepWT

/-- info: 'V5z.StepWT.flagTPre_le'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.flagTPre_le'

/-- info: 'V5z.StepWT.flagWPre_le'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.flagWPre_le'

/-- info: 'V5z.StepWT.εFlag_T_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.εFlag_T_le

/-- info: 'V5z.StepWT.εFlag_W_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.εFlag_W_le
