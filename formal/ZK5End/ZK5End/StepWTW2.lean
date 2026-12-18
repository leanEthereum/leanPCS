-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW` with `T` simulated first): the reduction of `StepW` to the single-table statement for
-- `W`'s layout, `T` (simulated) around it.
import ZK5End.StepWTT

/-!
# `StepW`: `W` tested, `T` simulated around it

The chain simulates `T` first (`End.lean`), so `StepW` is `hyb5 false true ≈ hyb5 true true`. **`W`'s adaptive
experiment** (`adaptBodyW2`) is the structured run of v5z around `W`: `pre₀` (the padding rows' coins); `W`'s mask
(the experiment's); `pre₁` (`T`'s mask, the index, the columns: `W`'s data, or a verdict); **`W` committed**;
`mid₁` (`α`, `T`'s table, or a verdict); **`T` committed by the world**; `mid₂` (`s`, the values, the reduction:
`W`'s claim, or a verdict); **`W` opened**; `post₁` (the index's opening: `T`'s claim, or a verdict); **`T` opened
by the world** (its leaves programmed after `W`'s opening); `post₂` (the verdict). Every part is a computation of
the model.

`AdaptiveSimW2 good simT qo ε` is the single-table statement (Theorem 1 with the claim point chosen after the
commitment, `T` around it, simulated if `simT`); `stepW_of_adaptive` the reduction (`hyb5_eq_adaptW2`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-- **`W`'s adaptive experiment's run** in the world `simW, simT` (`T` committed and opened by the world between
the parts). -/
def adaptBodyW2 (simW simT : Bool) {σ₀ σ₁ σ₂ σ₃ σ₄ : Type} (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K))))
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (post₂ : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) :
    StateT SimState ProbComp Bool := do
  let st₀ ← liftSim pre₀
  let r ← liftSim (sampleWords wLayout.maskDim)
  let e ← liftSim (pre₁ st₀)
  match e with
  | .inl b => pure b
  | .inr (st₁, D) => do
    let pW ← (hybPcs simW simT).commit wLayout.n (wLayout.table D r).toArray
    let e₁ ← liftSim (mid₁ st₁ pW.2)
    match e₁ with
    | .inl b => pure b
    | .inr (st₂, tt) => do
      let pT ← (hybPcs simW simT).commit tLayout.n tt
      let e₂ ← liftSim (mid₂ st₂ pT.2)
      match e₂ with
      | .inl b => pure b
      | .inr (st₃, cW, clW) => do
        let oW ← simOpen pW.1 cW clW
        let e₃ ← liftSim (post₁ st₃ oW)
        match e₃ with
        | .inl b => pure b
        | .inr (st₄, cT, clT) => do
          let oT ← simOpen pT.1 cT clT
          liftSim (post₂ st₄ oT)

/-- **`W`'s adaptive experiment** from the empty state. -/
def adaptExpW2 (simW simT : Bool) {σ₀ σ₁ σ₂ σ₃ σ₄ : Type} (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K))))
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (post₂ : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) : ProbComp Bool :=
  (adaptBodyW2 simW simT pre₀ pre₁ mid₁ mid₂ post₁ post₂).run' simS₀

/-- **`W`'s bad opening**: the run to `W`'s opening, `true` if its claim is bad (`BadOpen`). -/
def flagExpW2 (good : List E → Prop) (simW simT : Bool) {σ₀ σ₁ σ₂ σ₃ : Type}
    (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K))))
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim))) :
    ProbComp Bool :=
  (do
    let st₀ ← liftSim pre₀
    let r ← liftSim (sampleWords wLayout.maskDim)
    let e ← liftSim (pre₁ st₀)
    match e with
    | .inl _ => pure false
    | .inr (st₁, D) => do
      let table := (wLayout.table D r).toArray
      let pW ← (hybPcs simW simT).commit wLayout.n table
      let e₁ ← liftSim (mid₁ st₁ pW.2)
      match e₁ with
      | .inl _ => pure false
      | .inr (st₂, tt) => do
        let pT ← (hybPcs simW simT).commit tLayout.n tt
        let e₂ ← liftSim (mid₂ st₂ pT.2)
        match e₂ with
        | .inl _ => pure false
        | .inr (_, cW, clW) => pure (BadOpen good table pW.2 cW clW)).run' simS₀

/-- **The single-table statement for `W`** (Theorem 1 with the claim point chosen after the commitment, `T`
around it, simulated if `simT`; `StepW` takes `simT = true`): the worlds `false, simT` and `true, simT`, for
environments of `Q₀ + … + Q₅ + 2 qo ≤ Q` calls (`T`'s commitment and opening counted `qo` each) whose `W` claims have
at most `wLayout.n` coordinates and `T` claims at most `tLayout.n` (`ShortClaims`, for the openings' calls), within
`ε Q` plus the probability of a bad opening of `W` in the world `false, simT`. -/
def AdaptiveSimW2 (good : List E → Prop) (simT : Bool) (qo : ℕ) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ₀ σ₁ σ₂ σ₃ σ₄ : Type} (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K))))
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (post₂ : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ Q : ℕ),
    Q₀ + Q₁ + Q₂ + Q₃ + Q₄ + Q₅ + 2 * qo ≤ Q →
    QueryCostAtMost pre₀ permutationCallCost Q₀ → (∀ s, QueryCostAtMost (pre₁ s) permutationCallCost Q₁) →
    (∀ s c, QueryCostAtMost (mid₁ s c) permutationCallCost Q₂) →
    (∀ s c, QueryCostAtMost (mid₂ s c) permutationCallCost Q₃) →
    (∀ s o, QueryCostAtMost (post₁ s o) permutationCallCost Q₄) →
    (∀ s o, QueryCostAtMost (post₂ s o) permutationCallCost Q₅) →
    (∀ s c, ShortClaims wLayout.n (mid₂ s c)) → (∀ s o, ShortClaims tLayout.n (post₁ s o)) →
    Within (adaptExpW2 false simT pre₀ pre₁ mid₁ mid₂ post₁ post₂)
      (adaptExpW2 true simT pre₀ pre₁ mid₁ mid₂ post₁ post₂)
      (ε Q + Pr{let b ← flagExpW2 good false simT pre₀ pre₁ mid₁ mid₂}[b = true])

/-! ### The environment of `W`, `T` around it -/

/-- **`mid₁`**: `α`, `T`'s data (`preT`), `T`'s table. -/
def midW₁ (stmt : Statement) (D : Distinguisher5) (st : StW) (wCom : Commitment) :
    OracleComp RandomPermutationOracles (Bool ⊕ ((StW × Commitment × PreT) × Array K)) := do
  let e ← preT queryPermutation circuit5 stmt st.index st.cells st.uC st.vC wCom
  match e with
  | none => do
    let b ← D none
    return .inl b
  | some (pt, dt) => return .inr ((st, wCom, pt), MaskKer.embed circuit5.cellVars dt st.coins)

/-- **`mid₂`**: `s`, the values, the reduction (`midT`): `W`'s claim. -/
def midW₂ (stmt : Statement) (D : Distinguisher5) (q : StW × Commitment × PreT) (tCom : Commitment) :
    OracleComp RandomPermutationOracles
      (Bool ⊕ ((StW × V5zCore.ReductionProof5 × Reduced) × Commitment × Claim)) := do
  let e ← midT queryPermutation circuit5 stmt q.1.index q.1.uC q.1.vC q.2.1 q.2.2 tCom
  match e with
  | none => do
    let b ← D none
    return .inl b
  | some (proof, r) => return .inr ((q.1, proof, r), r.commitments.witness, clampN 26 r.claims.witness)

/-- **`post₁`**: the index's opening: `T`'s claim. -/
def postW₁ (D : Distinguisher5) (q : StW × V5zCore.ReductionProof5 × Reduced) (oW : Option Compile.Proof) :
    OracleComp RandomPermutationOracles
      (Bool ⊕ ((V5zCore.ReductionProof5 × Compile.Proof × Compile.Proof) × Commitment × Claim)) :=
  match oW with
  | none => do
    let b ← D none
    return .inl b
  | some oW => do
    let oσ ← proveClaimWith queryPermutation nonceFuel q.1.indexTree circuit5.wiringTable5 q.1.index
      (clampN 24 q.2.2.claims.wiring)
    match oσ with
    | none => do
      let b ← D none
      return .inl b
    | some oσ => return .inr ((q.2.1, oW, oσ), q.2.2.commitments.table, clampN 28 q.2.2.claims.copy)

theorem embed_coinsW (m : ℕ) (dt : MaskKer.TData) (pad : Fin padRows → K × K × K) (a b : Fin wLayout.maskDim → K)
    (t : Fin tLayout.maskDim → K) :
    MaskKer.embed m dt (RunCoins.ofCoins5 ⟨pad, a, t⟩) = MaskKer.embed m dt (RunCoins.ofCoins5 ⟨pad, b, t⟩) := by
  simp only [MaskKer.embed, RunCoins.ofCoins5]

theorem liftSim_midW₁ (stmt : Statement) (D : Distinguisher5) (st : StW) (wCom : Commitment) :
    simulateQ progOracle (midW₁ stmt D st wCom) = (do
      let e ← preT simPerm circuit5 stmt st.index st.cells st.uC st.vC wCom
      match e with
      | none => do
        let b ← simulateQ progOracle (D none)
        return .inl b
      | some (pt, dt) => return .inr ((st, wCom, pt), MaskKer.embed circuit5.cellVars dt st.coins)) := by
  unfold midW₁
  simp only [simulateQ_bind]
  rw [show simulateQ progOracle (preT queryPermutation circuit5 stmt st.index st.cells st.uC st.vC wCom) = _ from
    preT_hom queryPermutation (simHom progOracle) _ _ _ _ _ _ _]
  refine bind_congr fun e ↦ ?_
  rcases e with _ | ⟨pt, dt⟩ <;> simp [simulateQ_pure]

theorem liftSim_midW₂ (stmt : Statement) (D : Distinguisher5) (q : StW × Commitment × PreT) (tCom : Commitment) :
    simulateQ progOracle (midW₂ stmt D q tCom) = (do
      let e ← midT simPerm circuit5 stmt q.1.index q.1.uC q.1.vC q.2.1 q.2.2 tCom
      match e with
      | none => do
        let b ← simulateQ progOracle (D none)
        return .inl b
      | some (proof, r) => return .inr ((q.1, proof, r), r.commitments.witness, clampN 26 r.claims.witness)) := by
  unfold midW₂
  simp only [simulateQ_bind]
  rw [show simulateQ progOracle (midT queryPermutation circuit5 stmt q.1.index q.1.uC q.1.vC q.2.1 q.2.2 tCom) = _
    from midT_hom queryPermutation (simHom progOracle) _ _ _ _ _ _ _ _]
  refine bind_congr fun e ↦ ?_
  rcases e with _ | ⟨proof, r⟩ <;> simp [simulateQ_pure]

/-- **`hyb5 simW simT` is `W`'s adaptive experiment** with `T` around it. -/
theorem hyb5_body_eqW2 (simW simT : Bool) (stmt : Statement) (w : Secret) (D : Distinguisher5) :
    (do
      let coins ← liftSim sampleCoins5
      let proof ← proveWithPcs5 simPerm (hybPcs simW simT) nonceFuel circuit5 stmt (cells5 w)
        (RunCoins.ofCoins5 coins)
      simulateQ progOracle (D proof)) =
    adaptBodyW2 simW simT preW₀ (preW₁ w) (midW₁ stmt D) (midW₂ stmt D) (postW₁ D) (postT D) := by
  rw [sampleCoins5_eq]
  unfold adaptBodyW2 preW₁
  simp only [liftSim, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
  refine bind_congr fun pad ↦ ?_
  refine bind_congr fun mW ↦ ?_
  refine bind_congr fun mT ↦ ?_
  rw [proveWithPcs5_splitT,
    show simulateQ progOracle (commitmentWith queryPermutation circuit5.cellVars circuit5.wiringTable5) = _ from
      commitmentWith_hom (simHom progOracle) queryPermutation _ _]
  simp only [bind_assoc]
  refine bind_congr fun ⟨indexTree, index⟩ ↦ ?_
  simp only [pure_bind]
  rw [padCells_coins pad mW 0 mT, witnessTable5_eq _ _ (size_columnCoeffs _) pad mW mT,
    show circuit5.cellVars + 2 = wLayout.n from rfl]
  refine bind_congr fun ⟨wTree, wCom⟩ ↦ ?_
  dsimp only
  rw [liftSim_midW₁]
  simp only [bind_assoc]
  refine bind_congr fun e ↦ ?_
  rcases e with _ | ⟨pt, dt⟩
  · simp
  · simp only [pure_bind]
    rw [embed_coinsW _ dt pad mW 0 mT, show circuit5.cellVars + 4 = tLayout.n from rfl]
    simp only [bind_assoc]
    refine bind_congr fun ⟨tTree, tCom⟩ ↦ ?_
    dsimp only
    rw [liftSim_midW₂]
    simp only [bind_assoc]
    conv_lhs => rw [midT_clamp]
    refine bind_congr fun e ↦ ?_
    rcases e with _ | ⟨proof, r⟩
    · simp
    · simp only [Option.map_some, pure_bind, bind_assoc, clampR_commitments, clampR_witness, clampR_wiring,
        clampR_copy]
      dsimp only [hybPcs]
      refine bind_congr fun oW ↦ ?_
      rcases oW with _ | oW
      · simp [postW₁, simulateQ_pure]
      · simp only [postW₁, simulateQ_bind, bind_assoc]
        rw [show simulateQ progOracle (proveClaimWith queryPermutation nonceFuel indexTree circuit5.wiringTable5
            index (clampN 24 r.claims.wiring)) = _ from proveClaimWith_hom (simHom progOracle) queryPermutation _ _ _ _ _]
        refine bind_congr fun oσ ↦ ?_
        rcases oσ with _ | oσ
        · simp [simulateQ_pure]
        · simp only [simulateQ_pure, pure_bind, bind_assoc]
          refine bind_congr fun oT ↦ ?_
          rcases oT with _ | oT <;> simp [postT]

theorem hyb5_eq_adaptW2 (simW simT : Bool) (stmt : Statement) (w : Secret) (D : Distinguisher5) :
    hyb5 simW simT stmt w D =
      adaptExpW2 simW simT preW₀ (preW₁ w) (midW₁ stmt D) (midW₂ stmt D) (postW₁ D) (postT D) := by
  rw [adaptExpW2, ← hyb5_body_eqW2]
  rfl

/-! ### `StepW` from the single-table statement -/

/-- **The reduction's calls** (`W`'s environment, `T` around it): at most `4 Q + QrW` (`T`'s commitment and
opening, counted `qo` each in `AdaptiveSimW2`, included; the distinguisher in four parts, as in `CostT`), and the
claims short (clamped, `clampN`). -/
def CostW2 (qo QrW : ℕ) : Prop :=
  ∀ (stmt : Statement) (w : Secret) (D : Distinguisher5) (Q : ℕ),
    (∀ proof, QueryCostAtMost (D proof) permutationCallCost Q) →
    ∃ Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ : ℕ, Q₀ + Q₁ + Q₂ + Q₃ + Q₄ + Q₅ + 2 * qo ≤ 4 * Q + QrW ∧
      QueryCostAtMost preW₀ permutationCallCost Q₀ ∧
      (∀ s, QueryCostAtMost (preW₁ w s) permutationCallCost Q₁) ∧
      (∀ s c, QueryCostAtMost (midW₁ stmt D s c) permutationCallCost Q₂) ∧
      (∀ s c, QueryCostAtMost (midW₂ stmt D s c) permutationCallCost Q₃) ∧
      (∀ s o, QueryCostAtMost (postW₁ D s o) permutationCallCost Q₄) ∧
      (∀ s o, QueryCostAtMost (postT D s o) permutationCallCost Q₅) ∧
      (∀ s c, ShortClaims wLayout.n (midW₂ stmt D s c)) ∧ (∀ s o, ShortClaims tLayout.n (postW₁ D s o))

/-- `W`'s bad opening in the world `false, true`. -/
def flagW2 (good : List E → Prop) (stmt : Statement) (w : Secret) (D : Distinguisher5) : ProbComp Bool :=
  flagExpW2 good false true preW₀ (preW₁ w) (midW₁ stmt D) (midW₂ stmt D)

/-- **`W`'s opening is bad with probability at most `δ`** in the world `false, true` (for (N2): only when
`s ∈ K`, `formal/N2Claims`). -/
def FlagW2 (good : List E → Prop) (δ : ℝ≥0∞) : Prop :=
  ∀ (stmt : Statement) (w : Secret), Relation stmt w → ∀ D : Distinguisher5,
    Pr{let b ← flagW2 good stmt w D}[b = true] ≤ δ

set_option maxRecDepth 8000 in
/-- **`StepW` from the single-table statement for `W`** (`T` simulated around it), the reduction's calls
(`CostW2`) and the bad opening's probability (`FlagW2`): within `ε (4 Q + QrW) + δ`. -/
theorem stepW_of_adaptive {good : List E → Prop} {qo QrW : ℕ} {ε : ℕ → ℝ≥0∞} {δ : ℝ≥0∞}
    (hA : AdaptiveSimW2 good true qo ε) (hcost : CostW2 qo QrW) (hflag : FlagW2 good δ) :
    StepW fun Q ↦ ε (4 * Q + QrW) + δ := by
  intro stmt w hrel D Q hD
  obtain ⟨Q₀, Q₁, Q₂, Q₃, Q₄, Q₅, hsum, h₀, h₁, h₂, h₃, h₄, h₅, hs₂, hs₄⟩ := hcost stmt w D Q hD
  refine (fun h ↦ ?_) (hA (σ₀ := Fin padRows → K × K × K) (σ₁ := StW) (σ₂ := StW × Commitment × PreT)
    (σ₃ := StW × V5zCore.ReductionProof5 × Reduced)
    (σ₄ := V5zCore.ReductionProof5 × Compile.Proof × Compile.Proof)
    preW₀ (preW₁ w) (midW₁ stmt D) (midW₂ stmt D) (postW₁ D) (postT D) Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ (4 * Q + QrW) hsum
    ?_ ?_ ?_ ?_ ?_ ?_ hs₂ hs₄)
  · rw [hyb5_eq_adaptW2, hyb5_eq_adaptW2]
    exact Within.mono h (add_le_add_right (hflag stmt w hrel D) _)
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅

end

end V5z.StepWT
