-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `E2ECompleteness/PcsStaging.lean` (today's protocol) to v5z; leanerVM `mumbai` 6175f1a0, MIT OR
-- Apache-2.0 (https://github.com/Verified-zkEVM/leanerVM: the runners with a hash, through `PcsWithHash`).
import Completeness5.Experiment5
import E2ECompleteness.PcsStaging

/-!
# v5z's two-call experiment in the stages' shape

`expH5 stmt w coins` (the setup, the honest prover, the verifier, with Keccak-256 and Keccak-f[1600] the calls) is
the staged run `stagedRun5 stmt w coins = stagedV challengeOf stageA5 stageB5 stageC5` (`Completeness5/Defs.lean`),
its verdict the first component (`expH5_eq_staged`):

* `stageA5`: the setup, the prover's index and `W`'s commitments, the label's hash `s₀`;
* `s₁ = H(s₀ ‖ W)`, `α = challengeOf s₁`; `stageB5`: `T`'s data (`honestTData`, `none` where the prover's
  `tableData` fails) and its commitment;
* `s₂ = H(s₁ ‖ T)`, `s = challengeOf s₂`; `stageC5`: the values, the prover's own reduction (`reduceWith5H`,
  which recomputes the chain from the label), the three openings, then the verifier.

**How.** The equality is proved for any setup, circuit, cells and arrays (`expHG5_eq_staged`, the stages' arrays
the prover's by four hypotheses), then instantiated: `expH5` and `stagedRun5` are the generic terms at the deployed
instance by `rfl` (`expH5_eqG`, `stagedRun5_eqG`), and the prover's arrays are the honest tables of `Defs.lean` once
`hc5.cellVars = 24` (`tableData_hc5`). At the deployed instance `T`'s data is a closed computation on `2^24`-word
arrays, which the kernel reduces as soon as it must reduce a match on it; so `stageBG` names `stageB5`'s own matchers,
and the kernel compares `stageB5` and `stageBG` term by term.
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Prover (Tree)
open PcsQuotient PcsQuotient.Domain PcsQuotient.Transcript
open E2ECompleteness.Pcs (startWithH squeezeWithH commitmentWithH proveClaimWithH realPcsH in3)

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder PcsQuotient5.membership5 PcsQuotient5.circuitV5c

namespace PcsQuotient5

/-- The deployed half circuit has `2^22` rows. -/
private theorem hc5_logRows' : hc5.logRows = 22 := membership5_logRows

/-- The deployed half circuit's cells take `24` variables. -/
private theorem hc5_cellVars' : hc5.cellVars = 24 := by
  rw [HalfCircuit.cellVars, hc5_logRows']

/-- The prover's `T` data is the honest one. -/
private theorem tableData_hc5 (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5) (α : E) :
    tableData (2 ^ (hc5.cellVars - 1))
      (quotientRaw hc5 stmt (padCells hc5 (cellsOf5 w) (RunCoins.ofCoins5 coins))
        (columnCoeffs hc5 (padCells hc5 (cellsOf5 w) (RunCoins.ofCoins5 coins))).1
        (columnCoeffs hc5 (padCells hc5 (cellsOf5 w) (RunCoins.ofCoins5 coins))).2
        (hCoeffs hc5 (padCells hc5 (cellsOf5 w) (RunCoins.ofCoins5 coins)) α) α).1
      (quotientRaw hc5 stmt (padCells hc5 (cellsOf5 w) (RunCoins.ofCoins5 coins))
        (columnCoeffs hc5 (padCells hc5 (cellsOf5 w) (RunCoins.ofCoins5 coins))).1
        (columnCoeffs hc5 (padCells hc5 (cellsOf5 w) (RunCoins.ofCoins5 coins))).2
        (hCoeffs hc5 (padCells hc5 (cellsOf5 w) (RunCoins.ofCoins5 coins)) α) α).2
      (hCoeffs hc5 (padCells hc5 (cellsOf5 w) (RunCoins.ofCoins5 coins)) α)
      (hc5.sigmaCoeffs.1.getD (2 ^ (hc5.cellVars - 1) - 1) 0 *
        hc5.sigmaCoeffs.2.getD (2 ^ (hc5.cellVars - 1) - 1) 0) =
    honestTData stmt w coins α := by
  rw [hc5_cellVars']
  rfl

-- `T`'s data is a closed computation on `2^24`-word arrays: never reduce a match on it.
attribute [local irreducible] tableData honestTData

/-! ## For any circuit, cells and honest arrays -/

section Generic

variable (setup : OracleComp KeccakCalls (Tree × Commitment)) (c : HalfCircuit) (cells₀ : Array K) (rc : RunCoins)
  (fuel vLogRows : ℕ) (stmt : Statement) (Wt : Array K) (tdF : E → Option MaskKer.TData)
  (Tt : MaskKer.TData → Array K) (vF : E → (Fin 3 → E) × E × E)

/-- The two-call experiment for any setup, circuit and cells (`expH5`'s body). -/
def expHG5 : OracleComp KeccakCalls Bool := do
  let idx ← Prod.snd <$> setup
  match ← proveWith5H callKeccak256 callKeccakF1600 fuel c stmt cells₀ rc with
  | none => return false
  | some proof => verifyWith5H callKeccak256 callKeccakF1600 vLogRows idx stmt proof

/-- Stage A for any setup, circuit and `W` (`stageA5`'s body). -/
def stageAG : OracleComp KeccakCalls (AuxA5 × Digest × CommitmentScalars) := do
  let idx ← Prod.snd <$> setup
  let (indexTree, index) ← commitmentWithH callKeccak256 c.cellVars c.wiringTable5
  let (wTree, wCom) ← commitmentWithH callKeccak256 (c.cellVars + 2) Wt
  let s₀ ← callKeccak256 (label5 index stmt)
  return ((idx, indexTree, index, wTree, wCom), s₀, .of wCom)

-- `stageB5`'s body with its own two matchers: the kernel then compares `stageB5` and `stageBG` term by term, and
-- never reduces the match on `T`'s data (a closed computation on `2^24`-word arrays at the deployed instance).
set_option linter.auxLemma false in
/-- Stage B for any circuit, `T`'s data `tdF` and layout `Tt` (`stageB5`'s body, its matchers named). -/
def stageBG (_a : AuxA5) (s₁ : Digest) : OracleComp KeccakCalls (Option (AuxB5 × CommitmentScalars)) :=
  stageB5.match_1 (motive := fun _ ↦ OracleComp KeccakCalls (Option (AuxB5 × CommitmentScalars)))
    (tdF (challengeOf s₁)) (fun _ ↦ pure none) fun dt ↦
    commitmentWithH callKeccak256 (c.cellVars + 4) (Tt dt) >>= fun x ↦
      completenessExperiment5.match_3 (motive := fun _ ↦ OracleComp KeccakCalls (Option (AuxB5 × CommitmentScalars)))
        x fun tTree tCom ↦ pure (some ((dt, tTree, tCom), .of tCom))

/-- The reduction proof for any values `vF` (`proofOf5`'s body). -/
def proofOfG (a : AuxA5) (b : AuxB5) (s₂ : Digest) : V5zCore.ReductionProof5 :=
  ⟨.of a.2.2.2.2, .of b.2.2, (vF (challengeOf s₂)).1, (vF (challengeOf s₂)).2.1, (vF (challengeOf s₂)).2.2⟩

/-- The prover's tail for any circuit and arrays (`proverTail5`'s body). -/
def proverTailG (a : AuxA5) (b : AuxB5) (s₂ : Digest) : OracleComp KeccakCalls (Option Proof5) := do
  let proof := proofOfG vF a b s₂
  let some r ← reduceWith5H callKeccak256 c.logRows a.2.2.1 stmt proof | return none
  let some oW ← proveClaimWithH callKeccak256 callKeccakF1600 fuel a.2.2.2.1 Wt
    r.commitments.witness r.claims.witness | return none
  let some oσ ← proveClaimWithH callKeccak256 callKeccakF1600 fuel a.2.1 c.wiringTable5 a.2.2.1
    r.claims.wiring | return none
  let some oT ← proveClaimWithH callKeccak256 callKeccakF1600 fuel b.2.1 (Tt b.1)
    r.commitments.table r.claims.copy | return none
  return some ⟨proof, ⟨oW, oσ, oT⟩⟩

/-- Stage C for any circuit and arrays (`stageC5`'s body). -/
def stageCG (a : AuxA5) (b : AuxB5) (_s₁ s₂ : Digest) : OracleComp KeccakCalls Bool := do
  match ← proverTailG c fuel stmt Wt Tt vF a b s₂ with
  | none => return false
  | some proof => verifyWith5H callKeccak256 callKeccakF1600 vLogRows a.1 stmt proof

/-- The staged run for any setup, circuit and arrays. -/
def stagedRunG : OracleComp KeccakCalls (Bool × (E × Option E)) :=
  stagedV challengeOf (stageAG setup c stmt Wt) (stageBG c tdF Tt) (stageCG c fuel vLogRows stmt Wt Tt vF)

end Generic

/-- **For any setup, circuit and cells, the two-call experiment is the staged run's verdict**, the stages' arrays
being the prover's (`hW`, `htd`, `hT`, `hV`). -/
theorem expHG5_eq_staged (setup : OracleComp KeccakCalls (Tree × Commitment)) (c : HalfCircuit) (cells₀ : Array K)
    (rc : RunCoins) (fuel vLogRows : ℕ) (stmt : Statement) (Wt : Array K) (tdF : E → Option MaskKer.TData)
    (Tt : MaskKer.TData → Array K) (vF : E → (Fin 3 → E) × E × E)
    (hW : witnessTable5 (columnCoeffs c (padCells c cells₀ rc)).1 (columnCoeffs c (padCells c cells₀ rc)).2 rc = Wt)
    (htd : ∀ α : E, tableData (2 ^ (c.cellVars - 1))
      (quotientRaw c stmt (padCells c cells₀ rc) (columnCoeffs c (padCells c cells₀ rc)).1
        (columnCoeffs c (padCells c cells₀ rc)).2 (hCoeffs c (padCells c cells₀ rc) α) α).1
      (quotientRaw c stmt (padCells c cells₀ rc) (columnCoeffs c (padCells c cells₀ rc)).1
        (columnCoeffs c (padCells c cells₀ rc)).2 (hCoeffs c (padCells c cells₀ rc) α) α).2
      (hCoeffs c (padCells c cells₀ rc) α)
      (c.sigmaCoeffs.1.getD (2 ^ (c.cellVars - 1) - 1) 0 * c.sigmaCoeffs.2.getD (2 ^ (c.cellVars - 1) - 1) 0) =
        tdF α)
    (hT : ∀ dt, MaskKer.embed c.cellVars dt rc = Tt dt)
    (hV : ∀ s, valuesAt5 c (columnCoeffs c (padCells c cells₀ rc)).1 (columnCoeffs c (padCells c cells₀ rc)).2 s =
      vF s) :
    expHG5 setup c cells₀ rc fuel vLogRows stmt =
      (·.1) <$> stagedRunG setup c fuel vLogRows stmt Wt tdF Tt vF := by
  simp only [expHG5, proveWith5H, proveWithPcs5H, realPcsH, stagedRunG, stagedV, stageAG, stageBG, stageCG,
    proverTailG, proofOfG, startWithH, squeezeWithH, bind_assoc, pure_bind, map_bind, hW, htd, hT, hV]
  simp only [in3, Chain.absorbCommitment, Chain.absorb, CommitmentScalars.stream, List.nil_append,
    List.cons_append]
  refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun s₁ ↦ ?_
  rcases tdF (challengeOf s₁) with _ | dt
  · simp
  simp only [bind_assoc, pure_bind, map_bind]
  refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun o ↦ ?_
  rcases o with _ | r
  · simp
  simp only [bind_assoc]
  refine bind_congr fun o₁ ↦ ?_
  rcases o₁ with _ | o₁
  · simp
  simp only [bind_assoc]
  refine bind_congr fun o₂ ↦ ?_
  rcases o₂ with _ | o₂
  · simp
  simp only [bind_assoc]
  refine bind_congr fun o₃ ↦ ?_
  rcases o₃ with _ | o₃ <;> simp

/-- `expH5` is the generic experiment at the deployed instance. -/
private theorem expH5_eqG (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5) :
    expH5 stmt w coins =
      expHG5 (setupWith5H callKeccak256) hc5 (cellsOf5 w) (RunCoins.ofCoins5 coins) nonceFuel hc5.logRows stmt :=
  rfl

/-- `stagedRun5` is the generic staged run at the deployed instance. -/
private theorem stagedRun5_eqG (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5) :
    stagedRun5 stmt w coins =
      stagedRunG (setupWith5H callKeccak256) hc5 nonceFuel hc5.logRows stmt (honestW w coins)
        (honestTData stmt w coins) (honestT coins) (honestVals w coins) :=
  rfl

/-- **The two-call experiment is the staged run's verdict.** -/
theorem expH5_eq_staged (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5) :
    expH5 stmt w coins = (·.1) <$> stagedRun5 stmt w coins := by
  rw [expH5_eqG, stagedRun5_eqG]
  refine expHG5_eq_staged _ _ _ _ _ _ _ _ _ _ _ rfl (tableData_hc5 stmt w coins) (fun dt ↦ ?_) fun _ ↦ rfl
  rw [hc5_cellVars']
  rfl

end PcsQuotient5

/-- info: 'PcsQuotient5.expHG5_eq_staged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.expHG5_eq_staged

/-- info: 'PcsQuotient5.expH5_eq_staged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.expH5_eq_staged
