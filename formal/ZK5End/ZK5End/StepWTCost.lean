-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW`/`StepT`): the reductions' own calls (`CostT`, `CostW2`). The block counts are
-- `E2ECompleteness.Pcs.Cost`'s and `PcsKS5.VH`'s (`qc_commitmentWithH`, `cost_proveClaimWithH`,
-- `qc_reduceWithH5_bind`), carried to the model's `π` as `PlainZkTable.Represent` does for its oracle
-- (`queryCost_absorbWith`, `queryCost_implP`); leanerVM `mumbai` (6175f1a0, MIT OR Apache-2.0): `QueryCostAtMost`,
-- `isWeightBound_simulateQ`, `hashBlocks`.
import ZK5End.StepWTW2
import ZK5End.AdaptGlueT
import PlainZkTable.AdaptRepRun
import Soundness5.VHCost

/-!
# The reductions' own calls: `CostT`, `CostW2`

The environment of `StepT` (`preT₀ … postT`) and of `StepW` (`preW₀ … postT`) make, besides the distinguisher's
calls, the index's commitment (`comCost 24` block calls), the transcript's (`2` before `T`'s commitment, `8` after:
`s` and the prover's own reduction), and the index's opening (`qpo 24`, its claim clamped to `24` coordinates,
`clampN`); coins are free. So **`costT qo : CostT qo (2 qo + qIdx)`** and **`costW2 qo : CostW2 qo (2 qo + qIdx)`**,

  `qIdx = comCost 24 + 10 + qpo 24 = 38,032,877,632,644 < 2^46` (`qIdx_eq`, `qIdx_lt`),

the distinguisher counted four times (it is a part of four of the environment's computations: where the prover
stops, and after the proof), the other table's commitment and opening `qo` each.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-- At most `n` calls of `π`, `π⁻¹` (coins free). -/
abbrev QCR {α : Type} (X : OracleComp RandomPermutationOracles α) (n : ℕ) : Prop :=
  QueryCostAtMost X permutationCallCost n

theorem QCR.bind_le {α β : Type} {X : OracleComp RandomPermutationOracles α}
    {f : α → OracleComp RandomPermutationOracles β} {a b c : ℕ} (hX : QCR X a) (hf : ∀ x, QCR (f x) b)
    (h : a + b ≤ c) : QCR (X >>= f) c :=
  (hX.bind hf).mono h

theorem qcr_pure {α : Type} (a : α) (n : ℕ) : QCR (pure a : OracleComp RandomPermutationOracles α) n :=
  isWeightBound_pure _ _ _

/-! ### Coins are free -/

theorem queryCost_coinWord : QCR coinWord 0 := by
  unfold coinWord
  exact ((isWeightBound_query permutationCallCost _).bind (b := 0) fun _ ↦ qcr_pure _ _).mono (le_of_eq rfl)

theorem queryCost_sampleWords (n : ℕ) : QCR (sampleWords n) 0 := by
  unfold sampleWords
  have h : ∀ l : List ℕ, QCR (l.mapM fun _ ↦ coinWord) 0 := by
    intro l
    induction l with
    | nil => rw [List.mapM_nil]; exact qcr_pure _ _
    | cons a l ih =>
      rw [List.mapM_cons]
      exact queryCost_coinWord.bind_le (fun _ ↦ ih.bind_le (fun _ ↦ qcr_pure _ 0) le_rfl) le_rfl
  exact (h _).bind_le (fun _ ↦ qcr_pure _ 0) le_rfl

/-- Coin draws, then a free computation, are free (at any number of words). -/
theorem queryCost_sampleWords_bind {β : Type} (n : ℕ) {f : (Fin n → K) → OracleComp RandomPermutationOracles β}
    (hf : ∀ x, QCR (f x) 0) : QCR (sampleWords n >>= f) 0 :=
  (queryCost_sampleWords n).bind_le (b := 0) hf (le_of_eq rfl)

theorem queryCost_preW₀ : QCR preW₀ 0 := by
  unfold preW₀
  generalize padRows = n
  exact queryCost_sampleWords_bind n fun _ ↦ queryCost_sampleWords_bind n fun _ ↦
    queryCost_sampleWords_bind n fun _ ↦ qcr_pure _ 0

theorem queryCost_preT₀ : QCR preT₀ 0 := by
  unfold preT₀
  refine queryCost_preW₀.bind_le (b := 0) (fun _ ↦ ?_) (le_of_eq rfl)
  generalize wLayout.maskDim = n
  exact queryCost_sampleWords_bind n fun _ ↦ qcr_pure _ 0

/-! ### Keccak-256 over `π`, and the two calls carried to `π` -/

/-- **Keccak-256 of `x` over `π`**: `⌊|x| / 136⌋ + 1` calls. -/
theorem queryCost_keccak256 (x : List UInt8) : QCR (keccak256With queryPermutation x) (x.length / 136 + 1) := by
  simp only [KeccakHash.keccak256With]
  exact ((queryCost_absorbWithR _ _ _).bind (b := 0) fun _ ↦ qcr_pure _ _).mono (by simp [rate])

/-- **A computation of the two calls, over `π`**: as many calls of `π` as its blocks. -/
theorem costR {α : Type} {X : OracleComp KeccakCalls α} {n : ℕ} (h : QueryCostAtMost X LeanVM.Rpm.hashBlocks n) :
    QCR (simulateQ V5zCore.PlainZkTable.implR X) n :=
  isWeightBound_simulateQ V5zCore.PlainZkTable.implR LeanVM.Rpm.hashBlocks permutationCallCost queryCost_implR h

/-! ### The pieces -/

/-- **An opening** of a claim of at most `24` coordinates: `qpo 24` calls. -/
theorem queryCost_proveClaimWith (tree : LeanVM.Prover.Tree) (table : Array K) (c : Commitment) (claim : Claim)
    (hv : claim.point.length ≤ 24) :
    QCR (proveClaimWith queryPermutation nonceFuel tree table c claim) (V5zCore.PlainZkTable.qpo 24) := by
  rw [E2ECompleteness.Pcs.proveClaimWith_eqH]
  have e : E2ECompleteness.Pcs.proveClaimWithH (keccak256With queryPermutation) queryPermutation nonceFuel tree
      table c claim = simulateQ V5zCore.PlainZkTable.implR
        (E2ECompleteness.Pcs.proveClaimWithH callKeccak256 callKeccakF1600 nonceFuel tree table c claim) :=
    (E2ECompleteness.Pcs.simulateQ_proveClaimWithH V5zCore.PlainZkTable.implR _ _ _ _ _).symm
  rw [e]
  exact costR (E2ECompleteness.Pcs.Cost.cost_proveClaimWithH nonceFuel tree table c claim 24
    (V5zCore.PlainZkTable.blk 24) hv (by unfold V5zCore.PlainZkTable.blk; omega))

/-- **The reduction**: `7` calls (v5c uses `6`: label, `α`, `s`, `t` two blocks, `r`; the bound is kept). -/
theorem queryCost_reduceWith5 (lr : ℕ) (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) :
    QCR (reduceWith5 queryPermutation lr index stmt p) 7 := by
  have e : reduceWith5 queryPermutation lr index stmt p =
      simulateQ V5zCore.PlainZkTable.implR (PcsKS5.VH.reduceWithH5 callKeccak256 lr index stmt p) :=
    (PcsKS5.VH.simulateQ_reduceWithH5 V5zCore.PlainZkTable.implR lr index stmt p).symm
  rw [e]
  have h := PcsKS5.VH.qc_reduceWithH5_bind lr index stmt p pure 0 (fun o ↦ PcsKS.VH.Cost.qc_pure o 0)
  rw [bind_pure] at h
  exact (costR h).mono (by norm_num)

/-- The transcript's challenge after three scalars: `128` bytes, one call. -/
theorem length_squeeze3 (d : Digest) (cs : CommitmentScalars) :
    (digestBytes ((⟨d, []⟩ : Chain).absorbCommitment cs).state ++
      List.flatMap scalarBytes ((⟨d, []⟩ : Chain).absorbCommitment cs).pending).length = 128 := by
  simp [Chain.absorbCommitment, Chain.absorb, E2ECompleteness.length_digestBytes,
    E2ECompleteness.Pcs.length_scalarBytes]

/-- **From `W`'s commitment to `T`'s data** (`preT`): the label's hash and `α`, `2` calls (any circuit). -/
theorem queryCost_preT (c : HalfCircuit) (stmt : Statement) (index : Commitment) (cells uC vC : Array K)
    (wCom : Commitment) : QCR (preT queryPermutation c stmt index cells uC vC wCom) 2 := by
  unfold preT
  simp only [Chain.startWith, Chain.squeezeWith, bind_assoc, pure_bind]
  refine (queryCost_keccak256 _).bind_le (b := 1) (fun d ↦ ?_) ?_
  · refine (queryCost_keccak256 _).bind_le (b := 0) (fun x ↦ ?_) ?_
    · split <;> exact qcr_pure _ _
    · rw [length_squeeze3]
  · rw [PcsKS5.VH.length_label5]

/-- **From `T`'s commitment to the claims** (`midT`): `s` and the prover's own reduction, `8` calls (any
circuit). -/
theorem queryCost_midT (c : HalfCircuit) (stmt : Statement) (index : Commitment) (uC vC : Array K)
    (wCom : Commitment) (st : PreT) (tCom : Commitment) :
    QCR (midT queryPermutation c stmt index uC vC wCom st tCom) 8 := by
  unfold midT
  simp only [Chain.squeezeWith, bind_assoc, pure_bind]
  refine (queryCost_keccak256 _).bind_le (b := 7) (fun x ↦ ?_) ?_
  · exact (queryCost_reduceWith5 _ _ _ _).bind_le (b := 0)
      (fun o ↦ by rcases o with _ | r <;> exact qcr_pure _ _) le_rfl
  · rw [length_squeeze3]

/-! ### The environments' parts -/

section Parts

variable (stmt : Statement) (w : Secret) (D : Distinguisher5) {Q : ℕ}
  (hD : ∀ proof, QCR (D proof) Q)
include hD

theorem queryCost_preT₂ (st : StT) (wCom : Commitment) : QCR (preT₂ stmt D st wCom) (2 + Q) := by
  unfold preT₂
  refine (queryCost_preT _ _ _ _ _ _ _).bind_le (fun e ↦ ?_) le_rfl
  rcases e with _ | ⟨pt, dt⟩
  · exact (hD none).bind_le (fun _ ↦ qcr_pure _ 0) le_rfl
  · exact qcr_pure _ _

theorem queryCost_midT₁ (q : StT × Commitment × PreT) (tCom : Commitment) : QCR (midT₁ stmt D q tCom) (8 + Q) := by
  unfold midT₁
  refine (queryCost_midT _ _ _ _ _ _ _ _).bind_le (fun e ↦ ?_) le_rfl
  rcases e with _ | ⟨proof, r⟩
  · exact (hD none).bind_le (fun _ ↦ qcr_pure _ 0) le_rfl
  · exact qcr_pure _ _

theorem queryCost_midT₂ (q : StT × V5zCore.ReductionProof5 × Reduced) (oW : Option Compile.Proof) :
    QCR (midT₂ D q oW) (V5zCore.PlainZkTable.qpo 24 + Q) := by
  unfold midT₂
  rcases oW with _ | oW
  · exact (hD none).bind_le (fun _ ↦ qcr_pure _ 0) (by omega)
  · refine (queryCost_proveClaimWith _ _ _ _ (clampN_length 24 _)).bind_le (fun e ↦ ?_) le_rfl
    rcases e with _ | oσ
    · exact (hD none).bind_le (fun _ ↦ qcr_pure _ 0) le_rfl
    · exact qcr_pure _ _

theorem queryCost_postT (q : V5zCore.ReductionProof5 × Compile.Proof × Compile.Proof) (oT : Option Compile.Proof) :
    QCR (postT D q oT) Q := by
  unfold postT
  rcases oT with _ | oT
  · exact hD _
  · exact hD _

theorem queryCost_midW₁ (st : StW) (wCom : Commitment) : QCR (midW₁ stmt D st wCom) (2 + Q) := by
  unfold midW₁
  refine (queryCost_preT _ _ _ _ _ _ _).bind_le (fun e ↦ ?_) le_rfl
  rcases e with _ | ⟨pt, dt⟩
  · exact (hD none).bind_le (fun _ ↦ qcr_pure _ 0) le_rfl
  · exact qcr_pure _ _

theorem queryCost_midW₂ (q : StW × Commitment × PreT) (tCom : Commitment) : QCR (midW₂ stmt D q tCom) (8 + Q) := by
  unfold midW₂
  refine (queryCost_midT _ _ _ _ _ _ _ _).bind_le (fun e ↦ ?_) le_rfl
  rcases e with _ | ⟨proof, r⟩
  · exact (hD none).bind_le (fun _ ↦ qcr_pure _ 0) le_rfl
  · exact qcr_pure _ _

theorem queryCost_postW₁ (q : StW × V5zCore.ReductionProof5 × Reduced) (oW : Option Compile.Proof) :
    QCR (postW₁ D q oW) (V5zCore.PlainZkTable.qpo 24 + Q) := by
  unfold postW₁
  rcases oW with _ | oW
  · exact (hD none).bind_le (fun _ ↦ qcr_pure _ 0) (by omega)
  · refine (queryCost_proveClaimWith _ _ _ _ (clampN_length 24 _)).bind_le (fun e ↦ ?_) le_rfl
    rcases e with _ | oσ
    · exact (hD none).bind_le (fun _ ↦ qcr_pure _ 0) le_rfl
    · exact qcr_pure _ _

theorem shortClaims_midT₁ (q : StT × Commitment × PreT) (tCom : Commitment) :
    ShortClaims wLayout.n (midT₁ stmt D q tCom) := by
  intro st c cl h
  unfold midT₁ at h
  rw [mem_support_bind_iff] at h
  obtain ⟨e, -, he⟩ := h
  rcases e with _ | ⟨proof, r⟩
  · simp at he
  · simp only [support_pure, Set.mem_singleton_iff, Sum.inr.injEq, Prod.mk.injEq] at he
    obtain ⟨-, -, rfl⟩ := he
    exact clampN_length 26 _

theorem shortClaims_midW₂ (q : StW × Commitment × PreT) (tCom : Commitment) :
    ShortClaims wLayout.n (midW₂ stmt D q tCom) := by
  intro st c cl h
  unfold midW₂ at h
  rw [mem_support_bind_iff] at h
  obtain ⟨e, -, he⟩ := h
  rcases e with _ | ⟨proof, r⟩
  · simp at he
  · simp only [support_pure, Set.mem_singleton_iff, Sum.inr.injEq, Prod.mk.injEq] at he
    obtain ⟨-, -, rfl⟩ := he
    exact clampN_length 26 _

theorem shortClaims_postW₁ (q : StW × V5zCore.ReductionProof5 × Reduced) (oW : Option Compile.Proof) :
    ShortClaims tLayout.n (postW₁ D q oW) := by
  intro st c cl h
  unfold postW₁ at h
  rcases oW with _ | oW
  · simp at h
  · rw [mem_support_bind_iff] at h
    obtain ⟨e, -, he⟩ := h
    rcases e with _ | oσ
    · simp at he
    · simp only [support_pure, Set.mem_singleton_iff, Sum.inr.injEq, Prod.mk.injEq] at he
      obtain ⟨-, -, rfl⟩ := he
      exact clampN_length 28 _

end Parts

theorem queryCost_preT₁ (w : Secret) (p : (Fin padRows → K × K × K) × (Fin wLayout.maskDim → K)) :
    QCR (preT₁ w p) (E2ECompleteness.Pcs.Cost.comCost 24) := by
  unfold preT₁
  rw [← circuit5_cellVars]
  refine QCR.bind_le (queryCost_commitmentWith _ _) (b := 0) (fun x ↦ ?_) (le_of_eq rfl)
  rcases x with ⟨a, b⟩
  dsimp only
  exact qcr_pure _ _

/-- Coin draws are free, stated with the draw named (at a closed size, `QCR (sampleWords n) 0` is reduced by the
elaborator: keep the size out of any cost statement). -/
theorem qcr_of_sampleWords_eq {n : ℕ} {X : OracleComp RandomPermutationOracles (Fin n → K)}
    (h : sampleWords n = X) : QCR X 0 := h ▸ queryCost_sampleWords n

theorem queryCost_preW₁ (w : Secret) (pad : Fin padRows → K × K × K) :
    QCR (preW₁ w pad) (E2ECompleteness.Pcs.Cost.comCost 24) := by
  unfold preW₁
  rw [circuit5_cellVars]
  generalize hX : sampleWords tLayout.maskDim = X
  refine QCR.bind_le (b := E2ECompleteness.Pcs.Cost.comCost 24) (qcr_of_sampleWords_eq hX) ?_
    (le_of_eq (Nat.zero_add _))
  intro mT
  refine QCR.bind_le (queryCost_commitmentWith _ _) (b := 0) (fun x ↦ ?_) (le_of_eq rfl)
  rcases x with ⟨a, b⟩
  dsimp only
  exact qcr_pure _ _

/-! ### `CostT`, `CostW2` -/

/-- **The reduction's own calls**: the index's commitment, the transcript's ten, the index's opening. -/
def qIdx : ℕ := E2ECompleteness.Pcs.Cost.comCost 24 + 10 + V5zCore.PlainZkTable.qpo 24

theorem qIdx_eq : qIdx = 38032877632644 := by
  simp only [qIdx, E2ECompleteness.Pcs.Cost.comCost, V5zCore.PlainZkTable.qpo, V5zCore.PlainZkTable.blk,
    E2ECompleteness.Pcs.Cost.whirQ, E2ECompleteness.Pcs.Cost.blockFactor, LeanVM.Protocol.Verifier.costHeight,
    LeanVM.Protocol.Verifier.whirBound, nonceFuel]
  norm_num

theorem qIdx_lt : qIdx < 2 ^ 46 := by
  rw [qIdx_eq]
  norm_num

/-- **`CostT` discharged**: `T`'s environment makes at most `4 Q + 2 qo + qIdx` calls. -/
theorem costT (qo : ℕ) : CostT qo (2 * qo + qIdx) := by
  intro stmt w D Q hD
  refine ⟨0, E2ECompleteness.Pcs.Cost.comCost 24, 2 + Q, 8 + Q, V5zCore.PlainZkTable.qpo 24 + Q, Q, ?_,
    queryCost_preT₀, queryCost_preT₁ w, queryCost_preT₂ stmt D hD, queryCost_midT₁ stmt D hD,
    queryCost_midT₂ D hD, queryCost_postT D hD, shortClaims_midT₁ stmt D hD⟩
  unfold qIdx
  omega

/-- **`CostW2` discharged**: `W`'s environment (`T` around it) makes at most `4 Q + 2 qo + qIdx` calls. -/
theorem costW2 (qo : ℕ) : CostW2 qo (2 * qo + qIdx) := by
  intro stmt w D Q hD
  refine ⟨0, E2ECompleteness.Pcs.Cost.comCost 24, 2 + Q, 8 + Q, V5zCore.PlainZkTable.qpo 24 + Q, Q, ?_,
    queryCost_preW₀, queryCost_preW₁ w, queryCost_midW₁ stmt D hD, queryCost_midW₂ stmt D hD,
    queryCost_postW₁ D hD, queryCost_postT D hD, shortClaims_midW₂ stmt D hD, shortClaims_postW₁ D hD⟩
  unfold qIdx
  omega

/-! ### At `W`'s two operations counted `qoW` each -/

/-- **The reductions' calls at `qo = qoW`**: `QrT = QrW = 2 qoW + qIdx`. -/
def QrTW : ℕ := 2 * qoW + qIdx

theorem qoW_eq : qoW = 38032875011173 := by
  simp only [qoW, E2ECompleteness.Pcs.Cost.comCost, V5zCore.PlainZkTable.qpo, V5zCore.PlainZkTable.blk,
    E2ECompleteness.Pcs.Cost.whirQ, E2ECompleteness.Pcs.Cost.blockFactor, LeanVM.Protocol.Verifier.costHeight,
    LeanVM.Protocol.Verifier.whirBound, nonceFuel, V5zCore.wLayout_n]
  norm_num

theorem QrTW_eq : QrTW = 114098627654990 := by
  rw [QrTW, qoW_eq, qIdx_eq]

theorem QrTW_lt : QrTW < 2 ^ 47 := by
  rw [QrTW_eq]
  norm_num

/-- **`CostT` at `qoW`**: `T`'s environment makes at most `4 Q + 114,098,627,654,990` (`< 2^47`) calls. -/
theorem costT_qoW : CostT qoW QrTW := costT qoW

/-! ### The steps with the costs discharged -/

/-- **`StepT` from `T`'s single-table statement and the bad opening's bound**, the reduction's calls discharged
(`costT_qoW`): within `ε (4 Q + QrTW) + δ`, `QrTW = 114,098,627,654,990 < 2^47`. -/
theorem stepT_of_adaptiveSim {good : List E → Prop} {ε : ℕ → ℝ≥0∞} {δ : ℝ≥0∞}
    (hA : AdaptiveSimT good false qoW ε) (hflag : FlagT good δ) : StepT fun Q ↦ ε (4 * Q + QrTW) + δ :=
  stepT_of_adaptive hA costT_qoW hflag

/-- **`StepT` from `AdaptOne tLayout`** (`adaptiveSimT_of_adaptOne_qoW`) and the bad opening's bound. -/
theorem stepT_of_adaptOne {good : List E → Prop} {ε : ℕ → ℝ≥0∞} {δ : ℝ≥0∞}
    (hA : ∀ Qpre, AdaptOne tLayout good ε Qpre) (hflag : FlagT good δ) : StepT fun Q ↦ ε (4 * Q + QrTW) + δ :=
  stepT_of_adaptiveSim (adaptiveSimT_of_adaptOne_qoW hA) hflag

/-- **`StepW` from `W`'s single-table statement** (`T` around it, its two operations counted `qo` each) and the
bad opening's bound, the reduction's calls discharged (`costW2`): within `ε (4 Q + 2 qo + qIdx) + δ`. -/
theorem stepW_of_adaptiveSim {good : List E → Prop} {qo : ℕ} {ε : ℕ → ℝ≥0∞} {δ : ℝ≥0∞}
    (hA : AdaptiveSimW2 good true qo ε) (hflag : FlagW2 good δ) :
    StepW fun Q ↦ ε (4 * Q + (2 * qo + qIdx)) + δ :=
  stepW_of_adaptive hA (costW2 qo) hflag

end

end V5z.StepWT
