-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepT`): the reduction of `StepT` to the single-table statement for `T`'s layout, in the
-- presence of `W`'s simulated commitment and opening.
import ZK5End.StepWTW

/-!
# `StepT`: the reduction to one table, `W` simulated around it

In `hyb5 true false` and `hyb5 true true` `W` is simulated (Merkle hybrid root, the opening programmed); only `T`
differs. **The adaptive experiment of `T`** (`adaptBodyT`) is the structured run of v5z around `T`: `pre₀` (the
padding rows' coins and `W`'s mask); `T`'s mask (the experiment's); `pre₁` (the index, the columns: `W`'s table);
**`W` committed by the world**; `pre₂` (`α`, `T`'s data, or a verdict); **`T` committed**; `mid₁` (`s`, the
values, the reduction: `W`'s claim, or a verdict); **`W` opened by the world**; `mid₂` (the index's opening: `T`'s
claim, or a verdict); **`T` opened**; `post` (the verdict). Every part is a computation of the model.

`AdaptiveSimT good qo ε` is the single-table statement `StepT` takes (Theorem 5 with the claim point chosen after
the commitment, `W`'s simulation around it; `W`'s two operations counted `qo` calls each); `stepT_of_adaptive`
the reduction (`hyb5_eq_adaptT`: `hyb5 true simT` **is** `T`'s adaptive experiment in the world `true, simT`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient.Transcript PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### `T`'s adaptive experiment -/

/-- **`T`'s adaptive experiment's run** in the world `simW, simT` (`W` committed and opened by the world between
the parts). -/
def adaptBodyT (simW simT : Bool) {σ₀ σ₁ σ₂ σ₃ σ₄ : Type} (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (σ₁ × Array K))
    (pre₂ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × (Fin tLayout.dataDim → K))))
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (post : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) :
    StateT SimState ProbComp Bool := do
  let st₀ ← liftSim pre₀
  let r ← liftSim (sampleWords tLayout.maskDim)
  let q ← liftSim (pre₁ st₀)
  let pW ← (hybPcs simW simT).commit wLayout.n q.2
  let e ← liftSim (pre₂ q.1 pW.2)
  match e with
  | .inl b => pure b
  | .inr (st₂, D) => do
    let pT ← (hybPcs simW simT).commit tLayout.n (tLayout.table D r).toArray
    let e₁ ← liftSim (mid₁ st₂ pT.2)
    match e₁ with
    | .inl b => pure b
    | .inr (st₃, cW, clW) => do
      let oW ← simOpen pW.1 cW clW
      let e₂ ← liftSim (mid₂ st₃ oW)
      match e₂ with
      | .inl b => pure b
      | .inr (st₄, cT, clT) => do
        let oT ← simOpen pT.1 cT clT
        liftSim (post st₄ oT)

/-- **`T`'s adaptive experiment** from the empty state. -/
def adaptExpT (simW simT : Bool) {σ₀ σ₁ σ₂ σ₃ σ₄ : Type} (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (σ₁ × Array K))
    (pre₂ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × (Fin tLayout.dataDim → K))))
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (post : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) : ProbComp Bool :=
  (adaptBodyT simW simT pre₀ pre₁ pre₂ mid₁ mid₂ post).run' simS₀

/-- **`T`'s bad opening**: the run to `T`'s opening, `true` if its claim's commitment is not `T`'s, its value not
the table's, or its point not `good`. -/
def flagExpT (good : List E → Prop) (simW simT : Bool) {σ₀ σ₁ σ₂ σ₃ σ₄ : Type}
    (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (σ₁ × Array K))
    (pre₂ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × (Fin tLayout.dataDim → K))))
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim))) :
    ProbComp Bool :=
  (do
    let st₀ ← liftSim pre₀
    let r ← liftSim (sampleWords tLayout.maskDim)
    let q ← liftSim (pre₁ st₀)
    let pW ← (hybPcs simW simT).commit wLayout.n q.2
    let e ← liftSim (pre₂ q.1 pW.2)
    match e with
    | .inl _ => pure false
    | .inr (st₂, D) => do
      let table := (tLayout.table D r).toArray
      let pT ← (hybPcs simW simT).commit tLayout.n table
      let e₁ ← liftSim (mid₁ st₂ pT.2)
      match e₁ with
      | .inl _ => pure false
      | .inr (st₃, cW, clW) => do
        let oW ← simOpen pW.1 cW clW
        let e₂ ← liftSim (mid₂ st₃ oW)
        match e₂ with
        | .inl _ => pure false
        | .inr (_, cT, clT) => pure (BadOpen good table pT.2 cT clT)).run' simS₀

/-- **The single-table statement for `T`** (Theorem 5 with the claim point chosen after the commitment, `W`
simulated around it): the worlds `true, false` and `true, true`, for environments of `Q₀ + … + Q₅ + 2 qo ≤ Q`
calls (`W`'s commitment and opening counted `qo` each), within `ε Q` plus the probability of a bad opening of `T`
in the world `true, false`. -/
def AdaptiveSimT (good : List E → Prop) (qo : ℕ) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ₀ σ₁ σ₂ σ₃ σ₄ : Type} (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (σ₁ × Array K))
    (pre₂ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × (Fin tLayout.dataDim → K))))
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (post : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ Q : ℕ),
    Q₀ + Q₁ + Q₂ + Q₃ + Q₄ + Q₅ + 2 * qo ≤ Q →
    QueryCostAtMost pre₀ permutationCallCost Q₀ → (∀ s, QueryCostAtMost (pre₁ s) permutationCallCost Q₁) →
    (∀ s c, QueryCostAtMost (pre₂ s c) permutationCallCost Q₂) →
    (∀ s c, QueryCostAtMost (mid₁ s c) permutationCallCost Q₃) →
    (∀ s o, QueryCostAtMost (mid₂ s o) permutationCallCost Q₄) →
    (∀ s o, QueryCostAtMost (post s o) permutationCallCost Q₅) →
    Within (adaptExpT true false pre₀ pre₁ pre₂ mid₁ mid₂ post) (adaptExpT true true pre₀ pre₁ pre₂ mid₁ mid₂ post)
      (ε Q + Pr{let b ← flagExpT good true false pre₀ pre₁ pre₂ mid₁ mid₂}[b = true])

/-! ### v5z's prover cut at `T`'s commitment and opening -/

/-- The prover's state at `T`'s data: the chain after `α`. -/
structure PreT where
  ch : Chain
  α : E

section With

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- **From `W`'s commitment to `T`'s data**: the chain, `α`, `h`, `q`, the correction; `none` where the prover
stops. -/
def preT (c : HalfCircuit) (stmt : Statement) (index : Commitment) (cells uC vC : Array K) (wCom : Commitment) :
    m (Option (PreT × MaskKer.TData)) := do
  let mv := c.cellVars
  let np := 2 ^ (mv - 1)
  let ch ← Chain.startWith F (label5 index stmt)
  let wS := CommitmentScalars.of wCom
  let ch := ch.absorbCommitment wS
  let (α, ch) ← ch.squeezeWith F
  let hC := hCoeffs c cells α
  let (qC, ddC) := quotientRaw c stmt cells uC vC hC α
  let (suC, svC) := c.sigmaCoeffs
  let some dt := tableData np qC ddC hC (suC.getD (np - 1) 0 * svC.getD (np - 1) 0) | return none
  return some (⟨ch, α⟩, dt)

/-- **From `T`'s commitment to the claims**: `s`, the values, the reduction. -/
def midT (c : HalfCircuit) (stmt : Statement) (index : Commitment) (uC vC : Array K) (wCom : Commitment)
    (st : PreT) (tCom : Commitment) : m (Option (V5zCore.ReductionProof5 × Reduced)) := do
  let tS := CommitmentScalars.of tCom
  let ch := st.ch.absorbCommitment tS
  let (s, _) ← ch.squeezeWith F
  let (vals, nextU, nextV) := valuesAt5 c uC vC s
  let proof : V5zCore.ReductionProof5 := ⟨CommitmentScalars.of wCom, tS, vals, nextU, nextV⟩
  let some r ← reduceWith5 F c.logRows index stmt proof | return none
  return some (proof, r)

end With

section Lawful

variable {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)

/-- **The prover cut at `T`'s commitment and opening.** -/
theorem proveWithPcs5_splitT {Hd : Type} (pcs : PcsOps m Hd) (fuel : ℕ) (c : HalfCircuit) (stmt : Statement)
    (cells₀ : Array K) (coins : RunCoins) :
    proveWithPcs5 F pcs fuel c stmt cells₀ coins = (do
      let (indexTree, index) ← commitmentWith F c.cellVars c.wiringTable5
      let cells := padCells c cells₀ coins
      let (uC, vC) := columnCoeffs c cells
      let (wTree, wCom) ← pcs.commit (c.cellVars + 2) (witnessTable5 uC vC coins)
      let some (st, dt) ← preT F c stmt index cells uC vC wCom | return none
      let (tTree, tCom) ← pcs.commit (c.cellVars + 4) (MaskKer.embed c.cellVars dt coins)
      let some (proof, r) ← midT F c stmt index uC vC wCom st tCom | return none
      let some oW ← pcs.openClaim wTree r.commitments.witness r.claims.witness | return none
      let some oσ ← proveClaimWith F fuel indexTree c.wiringTable5 index r.claims.wiring | return none
      let some oT ← pcs.openClaim tTree r.commitments.table r.claims.copy | return none
      return some ⟨proof, ⟨oW, oσ, oT⟩⟩) := by
  unfold proveWithPcs5 preT midT
  simp only [bind_assoc]
  refine bind_congr fun ⟨indexTree, index⟩ ↦ ?_
  refine bind_congr fun ⟨wTree, wCom⟩ ↦ ?_
  simp only [bind_assoc]
  refine bind_congr fun ch ↦ ?_
  refine bind_congr fun ⟨α, ch'⟩ ↦ ?_
  dsimp only
  simp only [Array.getD_eq_getD_getElem?]
  split
  · rename_i hdt
    simp only [hdt, pure_bind, bind_assoc]
    refine bind_congr fun ⟨tTree, tCom⟩ ↦ ?_
    refine bind_congr fun ⟨s, ch''⟩ ↦ ?_
    dsimp only
    refine bind_congr fun r ↦ ?_
    rcases r with _ | r
    · simp
    · simp only [pure_bind]
      rfl
  · rename_i hnone
    rcases hdt : tableData _ _ _ _ _ with _ | dt
    · simp [hdt]
    · exact absurd hdt (hnone dt)

theorem preT_hom {n : Type → Type} [Monad n] [LawfulMonad n] (φ : MH m n) (c : HalfCircuit) (stmt : Statement)
    (index : Commitment) (cells uC vC : Array K) (wCom : Commitment) :
    φ.app (preT F c stmt index cells uC vC wCom) =
      preT (fun x ↦ φ.app (F x)) c stmt index cells uC vC wCom := by
  unfold preT
  simp only [φ.app_bind, startWith_hom, squeezeWith_hom]
  refine bind_congr fun ch ↦ ?_
  refine bind_congr fun ⟨α, ch'⟩ ↦ ?_
  dsimp only
  split <;> simp only [φ.app_pure]

theorem midT_hom {n : Type → Type} [Monad n] [LawfulMonad n] (φ : MH m n) (c : HalfCircuit) (stmt : Statement)
    (index : Commitment) (uC vC : Array K) (wCom : Commitment) (st : PreT) (tCom : Commitment) :
    φ.app (midT F c stmt index uC vC wCom st tCom) =
      midT (fun x ↦ φ.app (F x)) c stmt index uC vC wCom st tCom := by
  unfold midT
  simp only [φ.app_bind, squeezeWith_hom, reduceWith5_hom]
  refine bind_congr fun x ↦ ?_
  refine bind_congr fun r ↦ ?_
  rcases r with _ | r <;> simp only [φ.app_pure]

end Lawful

end

end V5z.StepWT
