-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `FlagT`): `T`'s flag run with Keccak-256 a call, generic in the circuit and its arrays, in the
-- stages' shape. After WP-Q's `Completeness5/Staging5.lean` (`expHG5_eq_staged`, `stageBG`, `proofOfG`) and
-- `E2ECompleteness`'s two-call forms (`startWithH`, `squeezeWithH`, `commitmentWithH`); leanerVM `mumbai`
-- (6175f1a0, MIT OR Apache-2.0).
import ZK5End.StepWTFlagRom
import Completeness5.Staging5

/-!
# `T`'s flag run in the stages' shape, generic

`psiG` is the flag's run over `π` after the coins (the index's and `W`'s commitments, `preT`, `T`'s commitment,
`midT`, the verdict `badT` on `T`'s claim), for any circuit, cells, coins and `T`'s layout. **`psiG_eq`**: it is the
first component of `flagRunG` (the stages' shape) answered over `π`, given the stages' arrays are the run's
(`expHG5_eq_staged`'s hypotheses). `flagRunT_eqG`: the deployed `flagRunT` is `flagRunG` at the honest arrays.
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Prover (Tree)
open PcsQuotient PcsQuotient.Domain PcsQuotient.Transcript PcsQuotient5
open E2ECompleteness.Pcs (startWithH squeezeWithH commitmentWithH simulateQ_commitmentWithH simulateQ_startWithH
  simulateQ_squeezeWithH in3)
open Common (RandomPermutationOracles queryPermutation)

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### `preT`, `midT` with Keccak-256 a call -/

section WithH

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest)

/-- `preT` with Keccak-256 `H`. -/
def preTH (c : HalfCircuit) (stmt : Statement) (index : Commitment) (cells uC vC : Array K) (wCom : Commitment) :
    m (Option (PreT × MaskKer.TData)) := do
  let mv := c.cellVars
  let np := 2 ^ (mv - 1)
  let ch ← startWithH H (label5 index stmt)
  let wS := CommitmentScalars.of wCom
  let ch := ch.absorbCommitment wS
  let (α, ch) ← squeezeWithH H ch
  let hC := hCoeffs c cells α
  let (qC, ddC) := quotientRaw c stmt cells uC vC hC α
  let (suC, svC) := c.sigmaCoeffs
  let some dt := tableData np qC ddC hC (suC.getD (np - 1) 0 * svC.getD (np - 1) 0) | return none
  return some (⟨ch, α⟩, dt)

/-- `midT` with Keccak-256 `H`. -/
def midTH (c : HalfCircuit) (stmt : Statement) (index : Commitment) (uC vC : Array K) (wCom : Commitment)
    (st : PreT) (tCom : Commitment) : m (Option (V5zCore.ReductionProof5 × Reduced)) := do
  let tS := CommitmentScalars.of tCom
  let ch := (⟨st.ch.state, []⟩ : Chain).absorbCommitment tS
  let (s, _) ← squeezeWithH H ch
  let (vals, nextU, nextV) := valuesAt5 c uC vC s
  let proof : V5zCore.ReductionProof5 := ⟨CommitmentScalars.of wCom, tS, vals, nextU, nextV⟩
  let some r ← reduceWith5H H c.logRows index stmt proof | return none
  return some (proof, r)

end WithH

theorem preT_eqH {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState) (c : HalfCircuit)
    (stmt : Statement) (index : Commitment) (cells uC vC : Array K) (wCom : Commitment) :
    preT F c stmt index cells uC vC wCom = preTH (keccak256With F) c stmt index cells uC vC wCom := rfl

theorem midT_eqH {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState) (c : HalfCircuit)
    (stmt : Statement) (index : Commitment) (uC vC : Array K) (wCom : Commitment) (st : PreT) (tCom : Commitment) :
    midT F c stmt index uC vC wCom st tCom = midTH (keccak256With F) c stmt index uC vC wCom st tCom := rfl

section Commute

variable {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl KeccakCalls r)

theorem simulateQ_preTH (c : HalfCircuit) (stmt : Statement) (index : Commitment) (cells uC vC : Array K)
    (wCom : Commitment) :
    simulateQ impl (preTH callKeccak256 c stmt index cells uC vC wCom) =
      preTH (implH impl) c stmt index cells uC vC wCom := by
  unfold preTH
  simp only [simulateQ_bind, simulateQ_startWithH, simulateQ_squeezeWithH]
  refine bind_congr fun ch ↦ bind_congr fun x ↦ ?_
  rcases x with ⟨α, ch'⟩
  dsimp only
  split <;> simp only [simulateQ_pure]

theorem simulateQ_midTH (c : HalfCircuit) (stmt : Statement) (index : Commitment) (uC vC : Array K)
    (wCom : Commitment) (st : PreT) (tCom : Commitment) :
    simulateQ impl (midTH callKeccak256 c stmt index uC vC wCom st tCom) =
      midTH (implH impl) c stmt index uC vC wCom st tCom := by
  unfold midTH
  simp only [simulateQ_bind, simulateQ_squeezeWithH]
  refine bind_congr fun x ↦ ?_
  rcases x with ⟨s, ch'⟩
  dsimp only
  simp only [simulateQ_bind, simulateQ_reduceWith5H]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | r <;> simp only [simulateQ_pure]

end Commute

/-! ### The flag's run, generic -/

section Generic

variable (good : List E → Prop) (c : HalfCircuit) (stmt : Statement) (cells₀ : Array K) (rc : RunCoins)
  (Wt : Array K) (tdF : E → Option MaskKer.TData) (Tt : MaskKer.TData → Array K) (vF : E → (Fin 4 → E) × E × E)

/-- **The flag's run after the coins**, Keccak-256 a call: the index's and `W`'s commitments, `preT`, `T`'s
commitment, `midT`, the verdict on `T`'s claim. -/
def psiGH : OracleComp KeccakCalls Bool := do
  let (indexTree, index) ← commitmentWithH callKeccak256 c.cellVars c.wiringTable5
  let cells := padCells c cells₀ rc
  let (uC, vC) := columnCoeffs c cells
  let (_, wCom) ← commitmentWithH callKeccak256 (c.cellVars + 2) (witnessTable5 uC vC rc)
  let e ← preTH callKeccak256 c stmt index cells uC vC wCom
  match e with
  | none => pure false
  | some (pt, dt) => do
    let (_, tCom) ← commitmentWithH callKeccak256 (c.cellVars + 4) (Tt dt)
    let e₁ ← midTH callKeccak256 c stmt index uC vC wCom pt tCom
    match e₁ with
    | none => pure false
    | some (_, rd) => pure (badT good (Tt dt) tCom rd.commitments.table rd.claims.copy)

/-- **The flag's run after the coins over `π`.** -/
def psiG : OracleComp RandomPermutationOracles Bool := do
  let (indexTree, index) ← commitmentWith queryPermutation c.cellVars c.wiringTable5
  let cells := padCells c cells₀ rc
  let (uC, vC) := columnCoeffs c cells
  let (_, wCom) ← commitmentWith queryPermutation (c.cellVars + 2) (witnessTable5 uC vC rc)
  let e ← preT queryPermutation c stmt index cells uC vC wCom
  match e with
  | none => pure false
  | some (pt, dt) => do
    let (_, tCom) ← commitmentWith queryPermutation (c.cellVars + 4) (Tt dt)
    let e₁ ← midT queryPermutation c stmt index uC vC wCom pt tCom
    match e₁ with
    | none => pure false
    | some (_, rd) => pure (badT good (Tt dt) tCom rd.commitments.table rd.claims.copy)

/-- Stage A of the flag's run, generic (`stageAT`'s body). -/
def stageAG' : OracleComp KeccakCalls (AuxA5 × Digest × CommitmentScalars) := do
  let (indexTree, index) ← commitmentWithH callKeccak256 c.cellVars c.wiringTable5
  let (wTree, wCom) ← commitmentWithH callKeccak256 (c.cellVars + 2) Wt
  let s₀ ← callKeccak256 (label5 index stmt)
  return ((index, indexTree, index, wTree, wCom), s₀, .of wCom)

/-- The flag's tail, generic (`flagC`'s body). -/
def flagCG (a : AuxA5) (b : AuxB5) (_s₁ s₂ : Digest) : OracleComp KeccakCalls Bool := do
  match ← reduceWith5H callKeccak256 c.logRows a.2.2.1 stmt (proofOfG vF a b s₂) with
  | none => return false
  | some r => return badT good (Tt b.1) b.2.2 r.commitments.table r.claims.copy

/-- **The flag's run in the stages' shape, generic.** -/
def flagRunG : OracleComp KeccakCalls (Bool × (E × Option E)) :=
  stagedV challengeOf (stageAG' c stmt Wt) (stageBG c tdF Tt) (flagCG good c stmt Tt vF)

/-- **Over `π`, the generic run is its two-call form.** -/
theorem psiG_eq_simulateQ :
    psiG good c stmt cells₀ rc Tt =
      simulateQ keccakCallsOverQueryPermutation (psiGH good c stmt cells₀ rc Tt) := by
  unfold psiG psiGH
  simp only [simulateQ_bind, simulateQ_commitmentWithH, E2ECompleteness.Pcs.implH_keccakCallsOverQueryPermutation,
    E2ECompleteness.Pcs.commitmentWith_eqH]
  refine bind_congr fun x ↦ ?_
  rcases x with ⟨it, idx⟩
  dsimp only
  try simp only [simulateQ_bind, simulateQ_commitmentWithH, E2ECompleteness.Pcs.implH_keccakCallsOverQueryPermutation]
  refine bind_congr fun y ↦ ?_
  rcases y with ⟨wt, wc⟩
  dsimp only
  try simp only [simulateQ_bind]
  rw [simulateQ_preTH, E2ECompleteness.Pcs.implH_keccakCallsOverQueryPermutation, preT_eqH]
  refine bind_congr fun e ↦ ?_
  rcases e with _ | ⟨pt, dt⟩
  · simp only [simulateQ_pure]
  · try simp only [simulateQ_bind, simulateQ_commitmentWithH, E2ECompleteness.Pcs.implH_keccakCallsOverQueryPermutation]
    refine bind_congr fun z ↦ ?_
    rcases z with ⟨tt, tc⟩
    dsimp only
    try simp only [simulateQ_bind]
    rw [simulateQ_midTH, E2ECompleteness.Pcs.implH_keccakCallsOverQueryPermutation, midT_eqH]
    refine bind_congr fun o ↦ ?_
    rcases o with _ | ⟨_, rd⟩ <;> simp only [simulateQ_pure]

/-- **The generic flag's run is the stages' run's verdict**, the stages' arrays being the run's. -/
theorem psiGH_eq
    (hW : witnessTable5 (columnCoeffs c (padCells c cells₀ rc)).1 (columnCoeffs c (padCells c cells₀ rc)).2 rc = Wt)
    (htd : ∀ α : E, tableData (2 ^ (c.cellVars - 1))
      (quotientRaw c stmt (padCells c cells₀ rc) (columnCoeffs c (padCells c cells₀ rc)).1
        (columnCoeffs c (padCells c cells₀ rc)).2 (hCoeffs c (padCells c cells₀ rc) α) α).1
      (quotientRaw c stmt (padCells c cells₀ rc) (columnCoeffs c (padCells c cells₀ rc)).1
        (columnCoeffs c (padCells c cells₀ rc)).2 (hCoeffs c (padCells c cells₀ rc) α) α).2
      (hCoeffs c (padCells c cells₀ rc) α)
      (c.sigmaCoeffs.1.getD (2 ^ (c.cellVars - 1) - 1) 0 * c.sigmaCoeffs.2.getD (2 ^ (c.cellVars - 1) - 1) 0) =
        tdF α)
    (hV : ∀ s, valuesAt5 c (columnCoeffs c (padCells c cells₀ rc)).1 (columnCoeffs c (padCells c cells₀ rc)).2 s =
      vF s) :
    psiGH good c stmt cells₀ rc Tt = (·.1) <$> flagRunG good c stmt Wt tdF Tt vF := by
  simp only [psiGH, flagRunG, stagedV, stageAG', stageBG, flagCG, proofOfG, preTH, midTH, startWithH,
    squeezeWithH, bind_assoc, pure_bind, map_bind, hW, htd, hV]
  simp only [in3, Chain.absorbCommitment, Chain.absorb, CommitmentScalars.stream, List.nil_append,
    List.cons_append]
  refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun s₁ ↦ ?_
  rcases tdF (challengeOf s₁) with _ | dt
  · simp
  simp only [bind_assoc, pure_bind, map_bind]
  refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun o ↦ ?_
  rcases o with _ | r <;> simp

end Generic

end

end V5z.StepWT
