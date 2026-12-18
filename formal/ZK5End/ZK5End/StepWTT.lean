-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepT`): the reduction of `StepT` to the single-table statement for `T`'s layout, in the
-- presence of `W`'s simulated commitment and opening.
import ZK5End.StepWTW
import Soundness5.VH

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
    (pre₂ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × MaskKer.TData)))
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
    let pT ← (hybPcs simW simT).commit tLayout.n (MaskKer.embed 24 D (RunCoins.ofMaskT r))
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
    (pre₂ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × MaskKer.TData)))
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (post : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) : ProbComp Bool :=
  (adaptBodyT simW simT pre₀ pre₁ pre₂ mid₁ mid₂ post).run' simS₀

/-- **`T`'s bad opening**: the run to `T`'s opening, `true` if its claim's commitment is not `T`'s, its value not
the table's, or its point not `good` (`BadOpen`), or its point has more than `tLayout.n` coordinates (`AdaptOne`'s
`BadOne` at `tLayout`). -/
def flagExpT (good : List E → Prop) (simW simT : Bool) {σ₀ σ₁ σ₂ σ₃ σ₄ : Type}
    (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (σ₁ × Array K))
    (pre₂ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × MaskKer.TData)))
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
      let table := MaskKer.embed 24 D (RunCoins.ofMaskT r)
      let pT ← (hybPcs simW simT).commit tLayout.n table
      let e₁ ← liftSim (mid₁ st₂ pT.2)
      match e₁ with
      | .inl _ => pure false
      | .inr (st₃, cW, clW) => do
        let oW ← simOpen pW.1 cW clW
        let e₂ ← liftSim (mid₂ st₃ oW)
        match e₂ with
        | .inl _ => pure false
        | .inr (_, cT, clT) =>
          pure (BadOpen good table pT.2 cT clT || decide (tLayout.n < clT.point.length))).run' simS₀

/-- **Short claims**: every claim `m` can return has at most `n` coordinates (`W`'s, for `W`'s opening to make at
most `qo` calls). -/
def ShortClaims {σ : Type} (n : ℕ) (m : OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) :
    Prop :=
  ∀ st c (cl : Claim), (Sum.inr (st, c, cl) : Bool ⊕ (σ × Commitment × Claim)) ∈ support m → cl.point.length ≤ n

/-- **The single-table statement for `T`** (Theorem 5 with the claim point chosen after the commitment, `W`
around it, simulated if `simW`; `StepT` takes `simW = false`): the worlds `simW, false` and `simW, true`, for environments of `Q₀ + … + Q₅ + 2 qo ≤ Q`
calls (`W`'s commitment and opening counted `qo` each) whose `W` claims have at most `wLayout.n` coordinates
(`ShortClaims`), within `ε Q` plus the probability of a bad opening of `T` in the world `simW, false`. -/
def AdaptiveSimT (good : List E → Prop) (simW : Bool) (qo : ℕ) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ₀ σ₁ σ₂ σ₃ σ₄ : Type} (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (σ₁ × Array K))
    (pre₂ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × MaskKer.TData)))
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (post : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ Q : ℕ),
    Q₀ + Q₁ + Q₂ + Q₃ + Q₄ + Q₅ + 2 * qo ≤ Q →
    QueryCostAtMost pre₀ permutationCallCost Q₀ → (∀ s, QueryCostAtMost (pre₁ s) permutationCallCost Q₁) →
    (∀ s c, QueryCostAtMost (pre₂ s c) permutationCallCost Q₂) →
    (∀ s c, QueryCostAtMost (mid₁ s c) permutationCallCost Q₃) →
    (∀ s o, QueryCostAtMost (mid₂ s o) permutationCallCost Q₄) →
    (∀ s o, QueryCostAtMost (post s o) permutationCallCost Q₅) →
    (∀ s c, ShortClaims wLayout.n (mid₁ s c)) →
    Within (adaptExpT simW false pre₀ pre₁ pre₂ mid₁ mid₂ post) (adaptExpT simW true pre₀ pre₁ pre₂ mid₁ mid₂ post)
      (ε Q + Pr{let b ← flagExpT good simW false pre₀ pre₁ pre₂ mid₁ mid₂}[b = true])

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
  let ch := (⟨st.ch.state, []⟩ : Chain).absorbCommitment tS
  let (s, _) ← ch.squeezeWith F
  let (vals, nextU, nextV) := valuesAt5 c uC vC s
  let proof : V5zCore.ReductionProof5 := ⟨CommitmentScalars.of wCom, tS, vals, nextU, nextV⟩
  let some r ← reduceWith5 F c.logRows index stmt proof | return none
  return some (proof, r)

end With

section Lawful

variable {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)

/-- A challenge's chain has nothing pending: `midT` reads only its state. -/
theorem squeezeWith_bind_norm (c : Chain) {β : Type} (f : E × Chain → m β) :
    (c.squeezeWith F >>= f) = (c.squeezeWith F >>= fun p ↦ f (p.1, (⟨p.2.state, []⟩ : Chain))) := by
  simp only [Chain.squeezeWith, bind_assoc, pure_bind]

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
  conv_lhs => rw [squeezeWith_bind_norm]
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

/-! ### The claims, of bounded length

The environment's parts are run from any state, so their calls are bounded only if the claims they open or hand on
have bounded points: `clampN n` keeps a claim of at most `n` coordinates and empties a longer one's point. The
reduction's claims have `26`, `24`, `28` (`PcsKS5.VH.claimsAt5_lengths`), so clamping them there changes nothing
(`midT_clamp`). -/

/-- A claim of at most `n` coordinates as is; a longer one's point emptied. -/
def clampN (n : ℕ) (cl : Claim) : Claim := if cl.point.length ≤ n then cl else ⟨[], cl.value⟩

/-- The reduction's claims clamped: `W`'s to `26` coordinates, the index's to `24`, `T`'s to `28`. -/
def clampR (r : Reduced) : Reduced :=
  ⟨r.commitments, ⟨clampN 26 r.claims.witness, clampN 24 r.claims.wiring, clampN 28 r.claims.copy⟩⟩

theorem clampN_length (n : ℕ) (cl : Claim) : (clampN n cl).point.length ≤ n := by
  unfold clampN
  split_ifs with h
  · exact h
  · simp

theorem clampN_of_le {n : ℕ} {cl : Claim} (h : cl.point.length ≤ n) : clampN n cl = cl := by
  simp [clampN, h]

@[simp] theorem clampN_clampN (n : ℕ) (cl : Claim) : clampN n (clampN n cl) = clampN n cl :=
  clampN_of_le (clampN_length n cl)

@[simp] theorem clampR_commitments (r : Reduced) : (clampR r).commitments = r.commitments := rfl
@[simp] theorem clampR_witness (r : Reduced) : (clampR r).claims.witness = clampN 26 r.claims.witness := rfl
@[simp] theorem clampR_wiring (r : Reduced) : (clampR r).claims.wiring = clampN 24 r.claims.wiring := rfl
@[simp] theorem clampR_copy (r : Reduced) : (clampR r).claims.copy = clampN 28 r.claims.copy := rfl

/-- **The reduction's claims are unchanged by the clamp** at the deployed `22` rows. -/
theorem clampR_map_claimsAt5 (cms : Commitments) (stmt : Statement) (α s c0 c23 r : E) (vals : Fin 4 → E)
    (nU nV : E) :
    Option.map clampR (Option.map (fun cl ↦ (⟨cms, cl⟩ : Reduced)) (claimsAt5 22 stmt α s c0 c23 r vals nU nV)) =
      Option.map (fun cl ↦ (⟨cms, cl⟩ : Reduced)) (claimsAt5 22 stmt α s c0 c23 r vals nU nV) := by
  rcases h : claimsAt5 22 stmt α s c0 c23 r vals nU nV with _ | cl
  · rfl
  · obtain ⟨h1, h2, h3⟩ := PcsKS5.VH.claimsAt5_lengths (by norm_num) h
    simp only [Option.map_some, Option.some.injEq]
    simp only [cellVars] at h1 h2 h3
    simp only [clampR, clampN_of_le (le_of_eq h1), clampN_of_le (le_of_eq h2), clampN_of_le (le_of_eq h3)]

section Clamp

variable {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)

/-- **The reduction at `22` rows, its output clamped.** -/
theorem reduceWith5_bind_clamp {lr : ℕ} (hl : lr = 22) (index : Commitment) (stmt : Statement)
    (p : V5zCore.ReductionProof5) {β : Type} (f : Option Reduced → m β) :
    (reduceWith5 F lr index stmt p >>= f) = (reduceWith5 F lr index stmt p >>= fun o ↦ f (o.map clampR)) := by
  subst hl
  unfold reduceWith5
  by_cases hs : Supported 22
  · simp only [hs, not_true_eq_false, ↓reduceIte, bind_assoc]
    refine bind_congr fun c ↦ ?_
    rcases hw : readCommitment c p.witness with _ | ⟨w, c₁⟩
    · simp
    dsimp only
    try simp only [bind_assoc]
    refine bind_congr fun x₁ ↦ ?_
    rcases x₁ with ⟨α, c₂⟩
    dsimp only
    rcases hh : readCommitment c₂ p.table with _ | ⟨h, c₃⟩
    · simp
    dsimp only
    try simp only [bind_assoc]
    refine bind_congr fun x₂ ↦ ?_
    rcases x₂ with ⟨s, c₄⟩
    dsimp only
    try simp only [bind_assoc]
    refine bind_congr fun x₃ ↦ ?_
    rcases x₃ with ⟨c0, c₅⟩
    dsimp only
    try simp only [bind_assoc]
    refine bind_congr fun x₄ ↦ ?_
    rcases x₄ with ⟨c23, c₆⟩
    dsimp only
    try simp only [bind_assoc]
    refine bind_congr fun x₅ ↦ ?_
    rcases x₅ with ⟨r, c₇⟩
    dsimp only
    simp only [pure_bind]
    rw [clampR_map_claimsAt5]
  · simp [hs]

theorem circuit5_logRows : circuit5.logRows = 22 := rfl

/-- **`midT`'s claims clamped** change nothing. -/
theorem midT_clamp (stmt : Statement) (index : Commitment) (uC vC : Array K) (wCom : Commitment) (st : PreT)
    (tCom : Commitment) {β : Type} (f : Option (V5zCore.ReductionProof5 × Reduced) → m β) :
    (midT F circuit5 stmt index uC vC wCom st tCom >>= f) =
      (midT F circuit5 stmt index uC vC wCom st tCom >>= fun o ↦ f (o.map fun x ↦ (x.1, clampR x.2))) := by
  unfold midT
  try simp only [bind_assoc]
  refine bind_congr fun x ↦ ?_
  rcases x with ⟨s, ch⟩
  dsimp only
  try simp only [bind_assoc]
  rw [reduceWith5_bind_clamp F circuit5_logRows]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | r <;> simp

end Clamp

/-! ### The environment of `T` -/

/-- What `pre₁` hands on: the coins (`T`'s mask zero), the index, the columns. -/
structure StT where
  coins : RunCoins
  indexTree : Tree
  index : Commitment
  cells : Array K
  uC : Array K
  vC : Array K

/-- **`pre₀`**: the padding rows' coins, `W`'s mask. -/
def preT₀ : OracleComp RandomPermutationOracles ((Fin padRows → K × K × K) × (Fin wLayout.maskDim → K)) := do
  let pad ← preW₀
  let mW ← sampleWords wLayout.maskDim
  return (pad, mW)

/-- **`pre₁`**: the index's commitment, the cells, the columns; `W`'s table. -/
def preT₁ (w : Secret) (p : (Fin padRows → K × K × K) × (Fin wLayout.maskDim → K)) :
    OracleComp RandomPermutationOracles (StT × Array K) := do
  let coins := RunCoins.ofCoins5 ⟨p.1, p.2, 0⟩
  let (indexTree, index) ← commitmentWith queryPermutation circuit5.cellVars circuit5.wiringTable5
  let cells := padCells circuit5 (cells5 w) coins
  let (uC, vC) := columnCoeffs circuit5 cells
  return (⟨coins, indexTree, index, cells, uC, vC⟩, witnessTable5 uC vC coins)

/-- **`pre₂`**: `α`, `T`'s data (`preT`); the distinguisher on `none`. -/
def preT₂ (stmt : Statement) (D : Distinguisher5) (st : StT) (wCom : Commitment) :
    OracleComp RandomPermutationOracles (Bool ⊕ ((StT × Commitment × PreT) × MaskKer.TData)) := do
  let e ← preT queryPermutation circuit5 stmt st.index st.cells st.uC st.vC wCom
  match e with
  | none => do
    let b ← D none
    return .inl b
  | some (pt, dt) => return .inr ((st, wCom, pt), dt)

/-- **`mid₁`**: `s`, the values, the reduction (`midT`): `W`'s claim. -/
def midT₁ (stmt : Statement) (D : Distinguisher5) (q : StT × Commitment × PreT) (tCom : Commitment) :
    OracleComp RandomPermutationOracles
      (Bool ⊕ ((StT × V5zCore.ReductionProof5 × Reduced) × Commitment × Claim)) := do
  let e ← midT queryPermutation circuit5 stmt q.1.index q.1.uC q.1.vC q.2.1 q.2.2 tCom
  match e with
  | none => do
    let b ← D none
    return .inl b
  | some (proof, r) => return .inr ((q.1, proof, r), r.commitments.witness, clampN 26 r.claims.witness)

/-- **`mid₂`**: the index's opening: `T`'s claim. -/
def midT₂ (D : Distinguisher5) (q : StT × V5zCore.ReductionProof5 × Reduced) (oW : Option Compile.Proof) :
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

/-- **`post`**: the proof, the distinguisher. -/
def postT (D : Distinguisher5) (q : V5zCore.ReductionProof5 × Compile.Proof × Compile.Proof)
    (oT : Option Compile.Proof) : OracleComp RandomPermutationOracles Bool :=
  match oT with
  | none => D none
  | some oT => D (some ⟨q.1, ⟨q.2.1, q.2.2, oT⟩⟩)

attribute [irreducible] preT₀ preT₁

theorem padCellsT_rfl (pad : Fin padRows → K × K × K) (a : Fin wLayout.maskDim → K) (t t' : Fin tLayout.maskDim → K)
    (c : HalfCircuit) (cells : Array K) :
    padCells c cells (RunCoins.ofCoins5 ⟨pad, a, t⟩) = padCells c cells (RunCoins.ofCoins5 ⟨pad, a, t'⟩) := rfl

theorem witnessTableT_rfl (pad : Fin padRows → K × K × K) (a : Fin wLayout.maskDim → K)
    (t t' : Fin tLayout.maskDim → K) (uC vC : Array K) :
    witnessTable5 uC vC (RunCoins.ofCoins5 ⟨pad, a, t⟩) = witnessTable5 uC vC (RunCoins.ofCoins5 ⟨pad, a, t'⟩) :=
  rfl

theorem embedT_coins (dt : MaskKer.TData) (pad : Fin padRows → K × K × K) (a : Fin wLayout.maskDim → K)
    (t : Fin tLayout.maskDim → K) :
    MaskKer.embed 24 dt (RunCoins.ofCoins5 ⟨pad, a, t⟩) = MaskKer.embed 24 dt (RunCoins.ofMaskT t) := by
  simp only [MaskKer.embed, RunCoins.ofCoins5, RunCoins.ofMaskT]

/-- **`T`'s table**: `MaskKer.embed` at the deployed size reads only `T`'s mask coordinates
(`MaskKer.embed_eq_table`: it is `tLayout.table dt.vec mT`, word for word). -/
theorem embedT_eq (dt : MaskKer.TData) (pad : Fin padRows → K × K × K) (a : Fin wLayout.maskDim → K)
    (t : Fin tLayout.maskDim → K) :
    MaskKer.embed circuit5.cellVars dt (RunCoins.ofCoins5 ⟨pad, a, t⟩) = MaskKer.embed 24 dt (RunCoins.ofMaskT t) := by
  rw [circuit5_cellVars, embedT_coins]

theorem liftSim_preT₂ (stmt : Statement) (D : Distinguisher5) (st : StT) (wCom : Commitment) :
    simulateQ progOracle (preT₂ stmt D st wCom) = (do
      let e ← preT simPerm circuit5 stmt st.index st.cells st.uC st.vC wCom
      match e with
      | none => do
        let b ← simulateQ progOracle (D none)
        return .inl b
      | some (pt, dt) => return .inr ((st, wCom, pt), dt)) := by
  unfold preT₂
  simp only [simulateQ_bind]
  rw [show simulateQ progOracle (preT queryPermutation circuit5 stmt st.index st.cells st.uC st.vC wCom) = _ from
    preT_hom queryPermutation (simHom progOracle) _ _ _ _ _ _ _]
  refine bind_congr fun e ↦ ?_
  rcases e with _ | ⟨pt, dt⟩ <;> simp [simulateQ_bind, simulateQ_pure]

theorem liftSim_midT₁ (stmt : Statement) (D : Distinguisher5) (q : StT × Commitment × PreT) (tCom : Commitment) :
    simulateQ progOracle (midT₁ stmt D q tCom) = (do
      let e ← midT simPerm circuit5 stmt q.1.index q.1.uC q.1.vC q.2.1 q.2.2 tCom
      match e with
      | none => do
        let b ← simulateQ progOracle (D none)
        return .inl b
      | some (proof, r) => return .inr ((q.1, proof, r), r.commitments.witness, clampN 26 r.claims.witness)) := by
  unfold midT₁
  simp only [simulateQ_bind]
  rw [show simulateQ progOracle (midT queryPermutation circuit5 stmt q.1.index q.1.uC q.1.vC q.2.1 q.2.2 tCom) = _
    from midT_hom queryPermutation (simHom progOracle) _ _ _ _ _ _ _ _]
  refine bind_congr fun e ↦ ?_
  rcases e with _ | ⟨proof, r⟩ <;> simp [simulateQ_bind, simulateQ_pure]

/-- **`hyb5 simW simT` is `T`'s adaptive experiment** for `T`'s environment, in the world `simW, simT`. -/
theorem hyb5_body_eqT (simW simT : Bool) (stmt : Statement) (w : Secret) (D : Distinguisher5) :
    (do
      let coins ← liftSim sampleCoins5
      let proof ← proveWithPcs5 simPerm (hybPcs simW simT) nonceFuel circuit5 stmt (cells5 w)
        (RunCoins.ofCoins5 coins)
      simulateQ progOracle (D proof)) =
    adaptBodyT simW simT preT₀ (preT₁ w) (preT₂ stmt D) (midT₁ stmt D) (midT₂ D) (postT D) := by
  rw [sampleCoins5_eq]
  unfold adaptBodyT preT₀ preT₁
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
  rw [padCellsT_rfl pad mW mT 0 circuit5 (cells5 w), witnessTableT_rfl pad mW mT 0,
    show circuit5.cellVars + 2 = wLayout.n from rfl]
  refine bind_congr fun ⟨wTree, wCom⟩ ↦ ?_
  dsimp only
  rw [liftSim_preT₂]
  simp only [bind_assoc]
  refine bind_congr fun e ↦ ?_
  rcases e with _ | ⟨pt, dt⟩
  · simp
  · simp only [pure_bind]
    rw [embedT_eq, show circuit5.cellVars + 4 = tLayout.n from rfl]
    simp only [bind_assoc]
    refine bind_congr fun ⟨tTree, tCom⟩ ↦ ?_
    dsimp only
    rw [liftSim_midT₁]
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
      · simp [midT₂, simulateQ_bind, simulateQ_pure]
      · simp only [midT₂, simulateQ_bind, bind_assoc]
        rw [show simulateQ progOracle (proveClaimWith queryPermutation nonceFuel indexTree circuit5.wiringTable5
            index (clampN 24 r.claims.wiring)) = _ from proveClaimWith_hom (simHom progOracle) queryPermutation _ _ _ _ _]
        refine bind_congr fun oσ ↦ ?_
        rcases oσ with _ | oσ
        · simp [simulateQ_bind, simulateQ_pure]
        · simp only [simulateQ_pure, pure_bind, bind_assoc]
          refine bind_congr fun oT ↦ ?_
          rcases oT with _ | oT <;> simp [postT]

/-- **`hyb5 simW simT` is `T`'s adaptive experiment.** -/
theorem hyb5_eq_adaptT (simW simT : Bool) (stmt : Statement) (w : Secret) (D : Distinguisher5) :
    hyb5 simW simT stmt w D =
      adaptExpT simW simT preT₀ (preT₁ w) (preT₂ stmt D) (midT₁ stmt D) (midT₂ D) (postT D) := by
  rw [adaptExpT, ← hyb5_body_eqT]
  rfl

/-! ### `StepT` from the single-table statement -/

/-- **The reduction's calls** (`T`'s environment): at most `4 Q + QrT` when the distinguisher makes `Q` (`W`'s
commitment and opening, counted `qo` each in `AdaptiveSimT`, included in `QrT`). The distinguisher is in four
parts (`pre₂`, `mid₁`, `mid₂` call it where the prover stops, `post` on the proof), each bounded on its own, so
`Q` counts four times. `W`'s claim has at most `wLayout.n` coordinates (the reduction's, `ShortClaims`). -/
def CostT (qo QrT : ℕ) : Prop :=
  ∀ (stmt : Statement) (w : Secret) (D : Distinguisher5) (Q : ℕ),
    (∀ proof, QueryCostAtMost (D proof) permutationCallCost Q) →
    ∃ Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ : ℕ, Q₀ + Q₁ + Q₂ + Q₃ + Q₄ + Q₅ + 2 * qo ≤ 4 * Q + QrT ∧
      QueryCostAtMost preT₀ permutationCallCost Q₀ ∧
      (∀ s, QueryCostAtMost (preT₁ w s) permutationCallCost Q₁) ∧
      (∀ s c, QueryCostAtMost (preT₂ stmt D s c) permutationCallCost Q₂) ∧
      (∀ s c, QueryCostAtMost (midT₁ stmt D s c) permutationCallCost Q₃) ∧
      (∀ s o, QueryCostAtMost (midT₂ D s o) permutationCallCost Q₄) ∧
      (∀ s o, QueryCostAtMost (postT D s o) permutationCallCost Q₅) ∧
      (∀ s c, ShortClaims wLayout.n (midT₁ stmt D s c))

/-- `T`'s bad opening in the real world. -/
def flagT (good : List E → Prop) (stmt : Statement) (w : Secret) (D : Distinguisher5) : ProbComp Bool :=
  flagExpT good false false preT₀ (preT₁ w) (preT₂ stmt D) (midT₁ stmt D) (midT₂ D)

/-- **`T`'s opening is bad with probability at most `δ`** in the real world (for (N2): only when `s ∈ K`,
`formal/N2Claims`), or its point longer than `tLayout.n` (never, for v5z's copy claim). -/
def FlagT (good : List E → Prop) (δ : ℝ≥0∞) : Prop :=
  ∀ (stmt : Statement) (w : Secret), Relation stmt w → ∀ D : Distinguisher5,
    Pr{let b ← flagT good stmt w D}[b = true] ≤ δ

set_option maxRecDepth 8000 in
/-- **`StepT` from the single-table statement for `T`** (`W` real around it), the reduction's calls (`CostT`)
and the bad opening's probability (`FlagT`): within `ε (4 Q + QrT) + δ`. -/
theorem stepT_of_adaptive {good : List E → Prop} {qo QrT : ℕ} {ε : ℕ → ℝ≥0∞} {δ : ℝ≥0∞}
    (hA : AdaptiveSimT good false qo ε) (hcost : CostT qo QrT) (hflag : FlagT good δ) :
    StepT fun Q ↦ ε (4 * Q + QrT) + δ := by
  intro stmt w hrel D Q hD
  obtain ⟨Q₀, Q₁, Q₂, Q₃, Q₄, Q₅, hsum, h₀, h₁, h₂, h₃, h₄, h₅, hs⟩ := hcost stmt w D Q hD
  refine (fun h ↦ ?_) (hA (σ₀ := (Fin padRows → K × K × K) × (Fin wLayout.maskDim → K)) (σ₁ := StT)
    (σ₂ := StT × Commitment × PreT) (σ₃ := StT × V5zCore.ReductionProof5 × Reduced)
    (σ₄ := V5zCore.ReductionProof5 × Compile.Proof × Compile.Proof)
    preT₀ (preT₁ w) (preT₂ stmt D) (midT₁ stmt D) (midT₂ D) (postT D) Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ (4 * Q + QrT) hsum
    ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [realExperiment5_eq, hyb5_eq_adaptT, hyb5_eq_adaptT]
    exact Within.mono h (add_le_add_right (hflag stmt w hrel D) _)
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact hs

end

end V5z.StepWT
