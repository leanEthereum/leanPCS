-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, the reductions' calls, tight): `StepT` and `StepW` with the honest openings counted by
-- `TightCost` (`qpoW`) instead of `qpo`; versions of `StepWTCost`'s, `StepWTEnd`'s and `WFilterConf`'s steps next to
-- the old ones.
import ZK5End.TightCost
import ZK5End.Assemble
import ZK5End.WFilterConf

/-!
# The steps with the tight openings' calls

`qpo n ≈ 2^45.1` counts every quarter of WHIR's program as a full tree and a proof of work; `TightCost` counts each
operation once. At the deployed sizes (decided over the ladders of at most `v` variables at rate `1`):

* `whirLE_24 : WhirLE (2 nonceFuel + 2) 24 341,934,285`, `whirLE_26 : … 26 361,103,596`,
  `whirLE_28 : … 28 508,297,476`; `qpo24T = qpoW 24 …`, `qpo26T`, `qpo28T` (`< 2^28.35`, `2^28.43`, `2^28.93`).
* **The reductions' calls**: `qIdxT = comCost 24 + 10 + qpo24T`, `qoWT = max (comCost 26) qpo26T`,
  `qoTT = max (comCost 28) qpo28T`, `QrTWT = 2 qoWT + qIdxT = 1,066,763,062 < 2^31`,
  `QrWTT = 2 qoTT + qIdxT = 1,361,150,826 < 2^31` (`costTT`, `costW2T`).
* **`stepT_tight`**: `StepT (εOneT (4 Q + QrTWT) + δT)`, given `WiringCheck5`.
* **`GlueW.stepW_tight`**: `StepW (ζWT ε)`, `ζWT ε Q = epsW ε κT (4 Q + QrWTT) + δT`, `κT Q = κW (ρW 0) (Q + 2 (qoT −
  qoTT))` (`NoConfBoundWL` at the smaller count, its `Q` shifted: `noConf_shift`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Verifier
open PcsQuotient PcsQuotient5 V5zCore
open V5z.TightCost
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### WHIR's blocks at the deployed sizes, decided -/

/-- WHIR's check at `μ` variables: no ladder, or its query depths and its blocks at most `W`. -/
def whirChk (G W μ : ℕ) : Bool :=
  match Whir.ladder μ logInvRate with
  | none => true
  | some levels => queryDepthsLE μ levels && decide (whirCostP G μ levels ≤ W)

theorem whirLE_of_chk {G v W : ℕ} (h : ∀ μ < v + 1, whirChk G W μ = true) : WhirLE G v W := by
  intro μ hμ levels hl
  have hk := h μ (by omega)
  unfold whirChk at hk
  rw [hl] at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  exact hk

/-- WHIR's blocks over `24` variables at most: `341,934,285`. -/
def W24 : ℕ := 341934285
/-- WHIR's blocks over `26` variables at most: `361,103,596`. -/
def W26 : ℕ := 361103596
/-- WHIR's blocks over `28` variables at most: `508,297,476`. -/
def W28 : ℕ := 508297476

theorem whirLE_24 : WhirLE (2 * nonceFuel + 2) 24 W24 :=
  whirLE_of_chk (by decide +kernel)

theorem whirLE_26 : WhirLE (2 * nonceFuel + 2) 26 W26 :=
  whirLE_of_chk (by decide +kernel)

theorem whirLE_28 : WhirLE (2 * nonceFuel + 2) 28 W28 :=
  whirLE_of_chk (by decide +kernel)

/-- **The index's opening, tight** (claims of at most `24` coordinates). -/
def qpo24T : ℕ := qpoW 24 W24
/-- **`W`'s opening, tight** (claims of at most `26` coordinates). -/
def qpo26T : ℕ := qpoW 26 W26
/-- **`T`'s opening, tight** (claims of at most `28` coordinates). -/
def qpo28T : ℕ := qpoW 28 W28

theorem queryCost_proveClaimWith24T (tree : LeanVM.Prover.Tree) (table : Array K) (c : Commitment) (claim : Claim)
    (hv : claim.point.length ≤ 24) : QCR (proveClaimWith queryPermutation nonceFuel tree table c claim) qpo24T :=
  queryCost_proveClaimWith_tight tree table c claim 24 W24 hv (by norm_num) whirLE_24

theorem queryCost_proveClaimWith26T (tree : LeanVM.Prover.Tree) (table : Array K) (c : Commitment) (claim : Claim)
    (hv : claim.point.length ≤ wLayout.n) :
    QCR (proveClaimWith queryPermutation nonceFuel tree table c claim) qpo26T :=
  queryCost_proveClaimWith_tight tree table c claim 26 W26 hv (by norm_num) whirLE_26

theorem queryCost_proveClaimWith28T (tree : LeanVM.Prover.Tree) (table : Array K) (c : Commitment) (claim : Claim)
    (hv : claim.point.length ≤ tLayout.n) :
    QCR (proveClaimWith queryPermutation nonceFuel tree table c claim) qpo28T :=
  queryCost_proveClaimWith_tight tree table c claim 28 W28 hv (by norm_num) whirLE_28

theorem qpo24T_eq : qpo24T = 341934320 := by
  simp only [qpo24T, qpoW, W24, V5zCore.PlainZkTable.blk]

theorem qpo26T_eq : qpo26T = 361103634 := by
  simp only [qpo26T, qpoW, W26, V5zCore.PlainZkTable.blk]

theorem qpo28T_eq : qpo28T = 508297516 := by
  simp only [qpo28T, qpoW, W28, V5zCore.PlainZkTable.blk]

/-! ### The reduction's pieces with the index's opening tight -/

section Parts

variable (stmt : Statement) (w : Secret) (D : Distinguisher5) {Q : ℕ}
  (hD : ∀ proof, QCR (D proof) Q)
include hD

theorem queryCost_midT₂T (q : StT × V5zCore.ReductionProof5 × Reduced) (oW : Option Compile.Proof) :
    QCR (midT₂ D q oW) (qpo24T + Q) := by
  unfold midT₂
  rcases oW with _ | oW
  · exact (hD none).bind_le (fun _ ↦ qcr_pure _ 0) (by omega)
  · refine (queryCost_proveClaimWith24T _ _ _ _ (clampN_length 24 _)).bind_le (fun e ↦ ?_) le_rfl
    rcases e with _ | oσ
    · exact (hD none).bind_le (fun _ ↦ qcr_pure _ 0) le_rfl
    · exact qcr_pure _ _

theorem queryCost_postW₁T (q : StW × V5zCore.ReductionProof5 × Reduced) (oW : Option Compile.Proof) :
    QCR (postW₁ D q oW) (qpo24T + Q) := by
  unfold postW₁
  rcases oW with _ | oW
  · exact (hD none).bind_le (fun _ ↦ qcr_pure _ 0) (by omega)
  · refine (queryCost_proveClaimWith24T _ _ _ _ (clampN_length 24 _)).bind_le (fun e ↦ ?_) le_rfl
    rcases e with _ | oσ
    · exact (hD none).bind_le (fun _ ↦ qcr_pure _ 0) le_rfl
    · exact qcr_pure _ _

end Parts

/-- **The reduction's own calls, tight**: the index's commitment, the transcript's ten, the index's opening. -/
def qIdxT : ℕ := E2ECompleteness.Pcs.Cost.comCost 24 + 10 + qpo24T

theorem costTT (qo : ℕ) : CostT qo (2 * qo + qIdxT) := by
  intro stmt w D Q hD
  refine ⟨0, E2ECompleteness.Pcs.Cost.comCost 24, 2 + Q, 8 + Q, qpo24T + Q, Q, ?_,
    queryCost_preT₀, queryCost_preT₁ w, queryCost_preT₂ stmt D hD, queryCost_midT₁ stmt D hD,
    queryCost_midT₂T D hD, queryCost_postT D hD, shortClaims_midT₁ stmt D hD⟩
  unfold qIdxT
  omega

theorem costW2T (qo : ℕ) : CostW2 qo (2 * qo + qIdxT) := by
  intro stmt w D Q hD
  refine ⟨0, E2ECompleteness.Pcs.Cost.comCost 24, 2 + Q, 8 + Q, qpo24T + Q, Q, ?_,
    queryCost_preW₀, queryCost_preW₁ w, queryCost_midW₁ stmt D hD, queryCost_midW₂ stmt D hD,
    queryCost_postW₁T D hD, queryCost_postT D hD, shortClaims_midW₂ stmt D hD, shortClaims_postW₁ D hD⟩
  unfold qIdxT
  omega

/-- **`W`'s two operations' calls, tight**: its commitment (`comCost 26`) and its opening (`qpo26T`). -/
def qoWT : ℕ := max (E2ECompleteness.Pcs.Cost.comCost wLayout.n) qpo26T

/-- **`T`'s two operations' calls, tight**: its commitment (`comCost 28`) and its opening (`qpo28T`). -/
def qoTT : ℕ := max (E2ECompleteness.Pcs.Cost.comCost tLayout.n) qpo28T

/-- **`T`'s reduction's calls, tight.** -/
def QrTWT : ℕ := 2 * qoWT + qIdxT

/-- **`W`'s reduction's calls, tight.** -/
def QrWTT : ℕ := 2 * qoTT + qIdxT

theorem qIdxT_eq : qIdxT = 344555794 := by
  rw [qIdxT, qpo24T_eq]
  simp only [E2ECompleteness.Pcs.Cost.comCost]
  norm_num

theorem qoWT_eq : qoWT = 361103634 := by
  rw [qoWT, qpo26T_eq]
  simp only [E2ECompleteness.Pcs.Cost.comCost, V5zCore.wLayout_n]
  norm_num

theorem qoTT_eq : qoTT = 508297516 := by
  rw [qoTT, qpo28T_eq]
  simp only [E2ECompleteness.Pcs.Cost.comCost, V5zCore.tLayout_n]
  norm_num

theorem QrTWT_eq : QrTWT = 1066763062 := by
  rw [QrTWT, qoWT_eq, qIdxT_eq]

theorem QrWTT_eq : QrWTT = 1361150826 := by
  rw [QrWTT, qoTT_eq, qIdxT_eq]

theorem QrTWT_lt : QrTWT < 2 ^ 31 := by
  rw [QrTWT_eq]
  norm_num

theorem QrWTT_lt : QrWTT < 2 ^ 31 := by
  rw [QrWTT_eq]
  norm_num

theorem qoTT_le_qoT : qoTT ≤ qoT := by
  rw [qoTT_eq, qoT_eq]
  norm_num

/-! ### `StepT`, tight -/

/-- **`AdaptiveSimT` from `AdaptOne tLayout`**, `W`'s calls counted `qoWT` each. -/
theorem adaptiveSimT_of_adaptOne_qoWT {good : List E → Prop} {ε : ℕ → ℝ≥0∞}
    (hA : ∀ Qpre, AdaptOne tLayout good ε Qpre) : AdaptiveSimT good false qoWT ε :=
  adaptiveSimT_of_adaptOne hA (fun t ↦ (queryCost_commitmentWith _ t).mono (le_max_left _ _))
    fun tree t c cl hv ↦ (queryCost_proveClaimWith26T tree t c cl hv).mono (le_max_right _ _)

/-- **`StepT`, tight**, given `WiringCheck5`: within `εOneT (4 Q + QrTWT) + δT`, `QrTWT = 1,066,763,062 < 2^31`. -/
theorem stepT_tight [SampleableType (Fin wLayout.maskDim → K)] [SampleableType (Fin tLayout.maskDim → K)]
    [Fintype Digest] (hW : C5.WiringCheck5) :
    StepT fun Q ↦ V5z.Assemble.εOneT (4 * Q + QrTWT) + δT :=
  stepT_of_adaptive (adaptiveSimT_of_adaptOne_qoWT V5z.Assemble.adaptOne_T) (costTT qoWT) (flagT_goodT hW)

end

namespace GlueW

noncomputable section

/-! ### `StepW`, tight -/

/-- **The lookups' bound at fewer calls**: `NoConfBoundWL qo κ` gives it at `qo' ≤ qo`, `Q` shifted by
`2 (qo − qo')`. -/
theorem noConf_shift {qo qo' : ℕ} {κ : ℕ → ℝ≥0∞} (h : NoConfBoundWL qo κ) (hle : qo' ≤ qo) :
    NoConfBoundWL qo' fun Q ↦ κ (Q + 2 * (qo - qo')) := by
  intro σ₁ σ₂ σ₃ σ₄ mid₁ mid₂ post₁ Qp Q₂ Q₃ Q₄ Q₅ Q hsum h₂ h₃ h₄ hs₂ hs₄ simW y E₀ hE₀
  exact h mid₁ mid₂ post₁ Qp Q₂ Q₃ Q₄ Q₅ (Q + 2 * (qo - qo')) (by omega) h₂ h₃ h₄ hs₂ hs₄ simW y E₀ hE₀

/-- **`AdaptiveSimW2` from `AdaptOne wLayout` and the lookups' bound**, `T`'s operations counted `qoTT` each. -/
theorem adaptiveSimW2_of_noConfLT {good : List E → Prop} {ε : ℕ → ℝ≥0∞} {κ : ℕ → ℝ≥0∞}
    (hA : ∀ Qpre, AdaptOne wLayout good ε Qpre) (hN : NoConfBoundWL qoTT κ) :
    AdaptiveSimW2 good true qoTT (epsW ε κ) := by
  have hqc : ∀ tt, QCR (tCommitM tt) qoTT := fun tt ↦
    (queryCost_tCommitM tt).mono (tCommit_le_comCost.trans (le_max_left _ _))
  have hqo : ∀ tree t c (cl : Claim), cl.point.length ≤ tLayout.n →
      QCR (proveClaimWith queryPermutation nonceFuel tree t c cl) qoTT := fun tree t c cl hv ↦
    (queryCost_proveClaimWith28T tree t c cl hv).mono (le_max_right _ _)
  intro σ₀ σ₁ σ₂ σ₃ σ₄
  exact adaptiveSimW2_of_adaptOneL (Lmax := 2 ^ 1599) hA hqc hqo
    (by rw [MerkleHide.KeccakLeaf.card_keccakState]; exact Nat.pow_lt_pow_right (by norm_num) (by norm_num))
    (emuBoundWL_of_conf (confBoundWL_of_noConf hqc hqo hN))

/-- The lookups' bound at `qoTT`: `κW (ρW 0)` at `Q + 2 (qoT − qoTT)`. -/
def κT (Q : ℕ) : ℝ≥0∞ := κW (ρW 0) (Q + 2 * (qoT - qoTT))

/-- **`W`'s step's error, tight**: `epsW` at `AdaptOne`'s `ε` and `κT`, at `4 Q + QrWTT` calls, plus `δT`. -/
def ζWT (ε : ℕ → ℝ≥0∞) (Q : ℕ) : ℝ≥0∞ := epsW ε κT (4 * Q + QrWTT) + δT

/-- **`StepW`, tight**, from `C5.WiringCheck5` and `AdaptOne wLayout goodW ε` alone. -/
theorem stepW_tight (hW : C5.WiringCheck5) {ε : ℕ → ℝ≥0∞} (hA : ∀ Qpre, AdaptOne wLayout goodW ε Qpre) :
    StepW (ζWT ε) :=
  stepW_of_adaptive (adaptiveSimW2_of_noConfLT hA (noConf_shift noConfBoundWL qoTT_le_qoT)) (costW2T qoTT)
    (flagW2_goodW hW)

/-- **`κT Q ≤ (Q + 2^48 + 2^47) · (2^-873 + 2^-486)`.** -/
theorem κT_le (Q : ℕ) :
    κT Q ≤ ((Q : ℝ≥0∞) + 2 ^ 47 + 2 ^ 48) * ((2 : ℝ≥0∞)⁻¹ ^ 873 + (2 : ℝ≥0∞)⁻¹ ^ 486) := by
  have h : qoT - qoTT ≤ 2 ^ 46 := by rw [qoT_eq, qoTT_eq]; norm_num
  have h' : ((Q + 2 * (qoT - qoTT) : ℕ) : ℝ≥0∞) ≤ (Q : ℝ≥0∞) + 2 ^ 47 := by
    have : Q + 2 * (qoT - qoTT) ≤ Q + 2 ^ 47 := by omega
    calc ((Q + 2 * (qoT - qoTT) : ℕ) : ℝ≥0∞) ≤ ((Q + 2 ^ 47 : ℕ) : ℝ≥0∞) := by exact_mod_cast this
      _ = (Q : ℝ≥0∞) + 2 ^ 47 := by push_cast; norm_num
  calc κT Q ≤ (((Q + 2 * (qoT - qoTT) : ℕ) : ℝ≥0∞) + 2 ^ 48) * ((2 : ℝ≥0∞)⁻¹ ^ 873 + (2 : ℝ≥0∞)⁻¹ ^ 486) :=
        κW_ρW0_le _
    _ ≤ ((Q : ℝ≥0∞) + 2 ^ 47 + 2 ^ 48) * ((2 : ℝ≥0∞)⁻¹ ^ 873 + (2 : ℝ≥0∞)⁻¹ ^ 486) := by gcongr

end

end GlueW

end V5z.StepWT

/-- info: 'V5z.StepWT.stepT_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.stepT_tight

/-- info: 'V5z.StepWT.GlueW.stepW_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.stepW_tight
