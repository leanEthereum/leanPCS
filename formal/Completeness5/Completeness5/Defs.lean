-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q): v5z's completeness statement and the interfaces of its proof. The prover
-- and verifier are `formal/Statement5`'s (`PcsQuotient5`), rewritten with Keccak-256 an explicit call as
-- `E2ECompleteness/PcsWithHash.lean` does for today's protocol (leanerVM, https://github.com/Verified-zkEVM/leanerVM,
-- branch `mumbai`, commit 6175f1a0, MIT OR Apache-2.0: the runners with a hash, `KeccakCalls`).
import E2ECompleteness.PcsWithHash
import E2ECompleteness.PcsExperiment
import E2ECompleteness.PcsChain
import PcsQuotient5
import Kc5Circuit.Padded
import Kc3Circuit

/-!
# v5c's completeness: the statement and the interfaces

**The statement** (`PcsQuotient5.Completeness5 δ`, the analogue of `PcsQuotient.Completeness` for v5z): the setup
(the deployed index's commitment, `setupC5`), uniform coins (`sampleCoins5`: the padding rows' words, `W`'s and
`T`'s mask coordinates, `V5zCore.Coins5`), the honest prover (`proveWith5` on the deployed half circuit `hc5`, `2^25`
nonces a proof of work) and the verifier (`verifyWith5`), in one random permutation; the honest proof of a statement
with a witness is rejected with probability at most `δ`.

**The interfaces** between the proof's layers:

* *with two calls* (`…5H`): the prover and the verifier with Keccak-256 a function `H` and Keccak-f[1600] a
  function `F` (`reduceWith5H`, `verifyWith5H`, `proveWithPcs5H`, `proveWith5H`), and the two-call experiment
  `expH5`;
* *the stages* (`stagedV`, `stageA5`, `stageB5`, `stageC5`, `stagedRun5`): the two-call experiment cut at the two
  challenges that can make the honest prover fail, `α` (after `W`'s commitment) and `s` (after `T`'s); `B` returns
  `none` where the prover does (`tableData` fails);
* *the honest tables* (`honest*`): the prover's arrays for a secret and coins, as functions of the challenges;
* **`HonestClaims5 A S`**: off `α ∈ A` the table `T` exists, and off `s ∈ S α` the reduction returns claims that the
  three tables satisfy. The algebra proves it for `A` the labels and the roots of the `b` correction's denominator
  (`WiringCheck5`), `S α` the degenerate `s`; the probability layer turns it into `Completeness5`.
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Prover (Tree)
open PcsQuotient PcsQuotient.Domain PcsQuotient.Transcript
open Common (RandomPermutationOracles runWithRandomPermutation queryPermutation)
open E2ECompleteness.Pcs (startWithH squeezeWithH commitmentWithH proveClaimWithH realPcsH checkAllWithH in3)
open scoped ENNReal

set_option autoImplicit false

/-! ## v5c's circuit is today's with the anchors changed

`membership5 = circuitV5c (membership 22)` keeps the rows' number, `logRows` and `usedRows`; its rows and wiring are
rebuilt (the anchors), which no proof here evaluates: the lemmas below are the only ones that unfold it. -/

namespace PcsQuotient5

theorem circuitV5c_rows_size (c : Circuit) : (circuitV5c c).rows.size = c.rows.size := by
  simp [circuitV5c, Array.size_ofFn]

theorem membership5_rows_size : (membership5 22).rows.size = 2 ^ 22 := by
  rw [membership5, circuitV5c_rows_size, Kc3Closed.rows_size]

theorem circuitV5c_logRows (c : Circuit) : (circuitV5c c).logRows = c.logRows := rfl

theorem circuitV5c_usedRows (c : Circuit) : (circuitV5c c).usedRows = c.usedRows := rfl

theorem membership5_logRows : (membership5 22).logRows = 22 := by
  rw [membership5, circuitV5c_logRows]; exact Kc5Circuit.logRows_eq

theorem membership5_usedRows : (membership5 22).usedRows = Kc5Circuit.usedR := by
  rw [membership5, circuitV5c_usedRows]; exact Kc5Circuit.usedRows_eq

end PcsQuotient5

-- The membership circuit is a closed term of `2^22` rows: never evaluate it.
attribute [local irreducible] PcsQuotient.membershipBuilder PcsQuotient5.membership5 PcsQuotient5.circuitV5c

namespace PcsQuotient5

/-! ## The deployed system -/

/-- **The deployed half circuit**: v5c's membership circuit (`2^22` rows, `membership5`) with its padded wiring. -/
def hc5 : HalfCircuit := HalfCircuit.of (membership5 logRows)

/-- The circuit's cells of a secret (the padding rows are the prover's to fill): v5c's circuit `membership5` has
today's cells but for the `Y` cells `37`, `41` (`0`) and the `V` cells `39`, `43` (`1`, `3`) of anchors `9`, `10`
(`Kc5Circuit.cells5`); written here as that patch of today's cells. **Not proved equal to
`(membership5 logRows).cells`** (a fold argument over the circuit's `2^22` rows, left open). -/
def cellsOf5 (w : Secret) : Array K :=
  ((membership logRows).cells (membershipInputs w)).mapIdx fun i v ↦
    if i = 37 ∨ i = 41 then 0 else if i = 39 then 1 else if i = 43 then three else v

section With

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- **The setup** over `F`: the deployed index's WHIR commitment (`σ_u`, `σ_v`'s coefficients, `2^24` words) and its
tree. -/
def setupC5 : m (Tree × Commitment) := commitmentWith F hc5.cellVars hc5.wiringTable5

/-- **The honest prover** over `F`: `proveWith5` on the deployed half circuit, `2^25` nonces a proof of work. -/
def prover5 (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5) : m (Option Proof5) :=
  proveWith5 F nonceFuel hc5 stmt (cellsOf5 w) (RunCoins.ofCoins5 coins)

/-- **The verifier** over `F`, on the circuit committed as `index`. -/
def verifierC5 (index : Commitment) (stmt : Statement) (proof : Proof5) : m Bool :=
  verifyWith5 F hc5.logRows index stmt proof

end With

/-- The coins' words: three a padding row, `W`'s and `T`'s mask coordinates. -/
def coinWords5 : ℕ := 3 * V5zCore.padRows + V5zCore.wLayout.maskDim + V5zCore.tLayout.maskDim

/-- The coins of raw words: padding row `k`'s `(X, Y, C)` words `3k, 3k + 1, 3k + 2`, then `W`'s mask coordinates,
then `T`'s. -/
def coins5Of (ws : List UInt64) : V5zCore.Coins5 :=
  let word (k : ℕ) : K := K.ofLane (ws.getD k 0)
  ⟨fun k ↦ (word (3 * k.val), word (3 * k.val + 1), word (3 * k.val + 2)),
    fun i ↦ word (3 * V5zCore.padRows + i.val),
    fun i ↦ word (3 * V5zCore.padRows + V5zCore.wLayout.maskDim + i.val)⟩

/-- The raw coins' draw: `coinWords5` uniform words. -/
def rawCoins5 : OracleComp RandomPermutationOracles (List UInt64) :=
  (List.range coinWords5).mapM fun _ ↦ coinWord

/-- **Uniform coins** from the model's coins. -/
def sampleCoins5 : OracleComp RandomPermutationOracles V5zCore.Coins5 := coins5Of <$> rawCoins5

/-- **The completeness experiment**: the setup, the honest prover's proof with uniform coins, then the verifier's
verdict, all over `π`; no proof is a failure. -/
noncomputable def completenessExperiment5 (stmt : Statement) (w : Secret) : ProbComp Bool :=
  runWithRandomPermutation do
    let (_, index) ← setupC5 queryPermutation
    let coins ← sampleCoins5
    match ← prover5 queryPermutation stmt w coins with
    | none => return false
    | some proof => verifierC5 queryPermutation index stmt proof

/-- **Completeness in the random-permutation model** (v5z): the honest prover's proof of a statement it has a
witness for is rejected with probability at most `δ`. -/
def Completeness5 (δ : ℝ≥0∞) : Prop :=
  ∀ (stmt : Statement) (w : Secret), Relation stmt w →
    Pr{let v ← completenessExperiment5 stmt w}[v = false] ≤ δ

/-! ## With two calls -/

section WithH

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest) (F : KeccakState → m KeccakState)

/-- `reduceWith5` with Keccak-256 `H`. -/
def reduceWith5H (logRows : ℕ) (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) :
    m (Option Reduced) := do
  if ¬ Supported logRows then return none
  let c ← startWithH H (label5 index stmt)
  let some (witness, c) := readCommitment c p.witness | return none
  let (α, c) ← squeezeWithH H c
  let some (table, c) := readCommitment c p.table | return none
  let (s, c) ← squeezeWithH H c
  let c := (((List.ofFn p.vals).foldl Chain.absorb c).absorb p.nextU).absorb p.nextV
  let (t, c) ← squeezeWithH H c
  let (r, _) ← squeezeWithH H c
  return (claimsAt5 logRows stmt α s t r p.vals p.nextU p.nextV).map fun claims ↦ ⟨⟨witness, table⟩, claims⟩

/-- `verifyWith5` with Keccak-256 `H`. -/
def verifyWith5H (logRows : ℕ) (index : Commitment) (stmt : Statement) (proof : Proof5) : m Bool := do
  match ← reduceWith5H H logRows index stmt proof.reduction with
  | none => return false
  | some r => checkAllWithH H F (r.checks index proof.openings)

/-- `proveWithPcs5` with Keccak-256 `H`. -/
def proveWithPcs5H {Hd : Type} (pcs : PcsOps m Hd) (fuel : ℕ) (c : HalfCircuit) (stmt : Statement)
    (cells₀ : Array K) (coins : RunCoins) : m (Option Proof5) := do
  let mv := c.cellVars
  let np := 2 ^ (mv - 1)
  let sigmaHat := c.wiringTable5
  let (indexTree, index) ← commitmentWithH H mv sigmaHat
  let cells := padCells c cells₀ coins
  let (uC, vC) := columnCoeffs c cells
  let (wTree, wCom) ← pcs.commit (mv + 2) (witnessTable5 uC vC coins)
  let ch ← startWithH H (label5 index stmt)
  let wS := CommitmentScalars.of wCom
  let ch := ch.absorbCommitment wS
  let (α, ch) ← squeezeWithH H ch
  let hC := hCoeffs c cells α
  let (qC, ddC) := quotientRaw c stmt cells uC vC hC α
  let (suC, svC) := c.sigmaCoeffs
  let some dt := tableData np qC ddC hC (suC.getD (np - 1) 0 * svC.getD (np - 1) 0) | return none
  let (tTree, tCom) ← pcs.commit (mv + 4) (MaskKer.embed mv dt coins)
  let tS := CommitmentScalars.of tCom
  let ch := ch.absorbCommitment tS
  let (s, _) ← squeezeWithH H ch
  let (vals, nextU, nextV) := valuesAt5 c uC vC s
  let proof : V5zCore.ReductionProof5 := ⟨wS, tS, vals, nextU, nextV⟩
  let some r ← reduceWith5H H c.logRows index stmt proof | return none
  let some oW ← pcs.openClaim wTree r.commitments.witness r.claims.witness | return none
  let some oσ ← proveClaimWithH H F fuel indexTree sigmaHat index r.claims.wiring | return none
  let some oT ← pcs.openClaim tTree r.commitments.table r.claims.copy | return none
  return some ⟨proof, ⟨oW, oσ, oT⟩⟩

/-- `proveWith5` with Keccak-256 `H`. -/
def proveWith5H (fuel : ℕ) (c : HalfCircuit) (stmt : Statement) (cells₀ : Array K) (coins : RunCoins) :
    m (Option Proof5) :=
  proveWithPcs5H H F (realPcsH H F fuel) fuel c stmt cells₀ coins

/-- `setupC5` with Keccak-256 `H`. -/
def setupWith5H : m (Tree × Commitment) := commitmentWithH H hc5.cellVars hc5.wiringTable5

end WithH

/-- **The experiment with two calls**, for given coins: the setup, the prover and the verifier, with Keccak-256 and
Keccak-f[1600] the calls. -/
def expH5 (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5) : OracleComp KeccakCalls Bool := do
  let idx ← Prod.snd <$> setupWith5H callKeccak256
  match ← proveWith5H callKeccak256 callKeccakF1600 nonceFuel hc5 stmt (cellsOf5 w) (RunCoins.ofCoins5 coins) with
  | none => return false
  | some proof => verifyWith5H callKeccak256 callKeccakF1600 hc5.logRows idx stmt proof

/-! ## The honest tables, as functions of the challenges -/

section Honest

variable (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5)

/-- The run's coins. -/
def honestRun : RunCoins := RunCoins.ofCoins5 coins

/-- The cells with the padding rows filled. -/
def honestCells : Array K := padCells hc5 (cellsOf5 w) (honestRun coins)

/-- `ũ`'s and `ṽ`'s coefficients (`W`'s data). -/
def honestUV : Array K × Array K := columnCoeffs hc5 (honestCells w coins)

/-- **`W`**, in the `h, a` layout. -/
def honestW : Array K := witnessTable5 (honestUV w coins).1 (honestUV w coins).2 (honestRun coins)

/-- `h`'s coefficients at `α`. -/
def honestH (α : E) : Array E := hCoeffs hc5 (honestCells w coins) α

/-- `q` and `D_u D_v` before the correction, at `α`. -/
def honestRaw (α : E) : Array E × Array E :=
  quotientRaw hc5 stmt (honestCells w coins) (honestUV w coins).1 (honestUV w coins).2 (honestH w coins α) α

/-- `c_u c_v`, the half-wirings' top coefficients' product. -/
def sigmaTop : K := hc5.sigmaCoeffs.1.getD (2 ^ 23 - 1) 0 * hc5.sigmaCoeffs.2.getD (2 ^ 23 - 1) 0

/-- **`T`'s data** at `α` (`none` where the prover fails). -/
def honestTData (α : E) : Option MaskKer.TData :=
  tableData (2 ^ 23) (honestRaw stmt w coins α).1 (honestRaw stmt w coins α).2 (honestH w coins α) sigmaTop

/-- **`T`**, in the kernel layout, of its data. -/
def honestT (dt : MaskKer.TData) : Array K := MaskKer.embed 24 dt (honestRun coins)

/-- **The values at `s`**: `X, C, S` and `next_u, next_v`. -/
def honestVals (s : E) : (Fin 3 → E) × E × E :=
  valuesAt5 hc5 (honestUV w coins).1 (honestUV w coins).2 s

/-- **The four partial values at `s`**: `ũ(s), ũ(s + 1), ṽ(s), ṽ(s + 1)`, as `valuesAt5` computes them (the witness
claim at a rank-one point reads `W` through these; at the conic point only through `X, C, S`). -/
def honestVals4 (s : E) : Fin 4 → E :=
  let h := hc5.cellVars - 1
  let digits := (digitsOf s h).take h
  let pair (coeffs : Array K) : E × E :=
    let a := novelEval coeffs 0 2 (digits.drop 1)
    let b := novelEval coeffs 1 2 (digits.drop 1)
    (a + s * b, a + (s + 1) * b)
  let (x, v) := pair (honestUV w coins).1
  let (y, cc) := pair (honestUV w coins).2
  ![x, v, y, cc]

end Honest

/-- **The honest tables satisfy the three claims off the degenerate challenges**: off `α ∈ A` the prover's `T`
exists, and off `s ∈ S α` the reduction returns claims (for every `t` with `1 + t + s ≠ 0` and every `r`) that `W`, the index and `T` satisfy. -/
def HonestClaims5 (A : Finset E) (S : E → Finset E) : Prop :=
  ∀ (stmt : Statement) (w : Secret), Relation stmt w → ∀ (coins : V5zCore.Coins5) (α : E), α ∉ A →
    ∃ dt, honestTData stmt w coins α = some dt ∧
      ∀ s, s ∉ S α → ∀ t r : E, 1 + t + s ≠ 0 → ∃ cl : Claims,
        claimsAt5 hc5.logRows stmt α s t r (honestVals w coins s).1 (honestVals w coins s).2.1
          (honestVals w coins s).2.2 = some cl ∧
        tableEval (honestW w coins) cl.witness.point = cl.witness.value ∧
        tableEval hc5.wiringTable5 cl.wiring.point = cl.wiring.value ∧
        tableEval (honestT coins dt) cl.copy.point = cl.copy.value

/-! ## The stages -/

section Stages

variable {α β : Type}

/-- **The shape of the staged run**: `A` up to the seeded state `s₀` and `W`'s commitment; `s₁ = H(s₀ ‖ W)`
(`α = chal s₁`); `B` from `s₁` to `T`'s commitment, or `none` (the prover fails); `s₂ = H(s₁ ‖ T)` (`s = chal s₂`);
`C` the rest (the prover's reduction and openings, the verifier). Its output carries the verdict, `α` and `s`
(`none` when `B` fails). -/
def stagedV (chal : Digest → E) (A : OracleComp KeccakCalls (α × Digest × CommitmentScalars))
    (B : α → Digest → OracleComp KeccakCalls (Option (β × CommitmentScalars)))
    (C : α → β → Digest → Digest → OracleComp KeccakCalls Bool) :
    OracleComp KeccakCalls (Bool × (E × Option E)) := do
  let x ← A
  let s₁ ← callKeccak256 (in3 x.2.1 x.2.2)
  match ← B x.1 s₁ with
  | none => return (false, (chal s₁, none))
  | some y =>
    let s₂ ← callKeccak256 (in3 s₁ y.2)
    let v ← C x.1 y.1 s₁ s₂
    return (v, (chal s₁, some (chal s₂)))

/-- **The degenerate challenges** of a staged run's output: `α ∈ A`, or `s ∈ S α`. -/
def BadV (A : Finset E) (S : E → Finset E) (z : E × Option E) : Prop :=
  z.1 ∈ A ∨ ∃ s, z.2 = some s ∧ s ∈ S z.1

end Stages

/-- What stage A hands on: the setup's commitment, the prover's index tree and commitment, `W`'s tree and
commitment. -/
abbrev AuxA5 : Type := Commitment × Tree × Commitment × Tree × Commitment

/-- What stage B hands on: `T`'s data, tree and commitment. -/
abbrev AuxB5 : Type := MaskKer.TData × Tree × Commitment

section DeployedStages

variable (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5)

/-- **Stage A**: the setup, the prover's index and `W`'s commitments, the label's hash `s₀`. -/
def stageA5 : OracleComp KeccakCalls (AuxA5 × Digest × CommitmentScalars) := do
  let idx ← Prod.snd <$> setupWith5H callKeccak256
  let (indexTree, index) ← commitmentWithH callKeccak256 hc5.cellVars hc5.wiringTable5
  let (wTree, wCom) ← commitmentWithH callKeccak256 (hc5.cellVars + 2) (honestW w coins)
  let s₀ ← callKeccak256 (label5 index stmt)
  return ((idx, indexTree, index, wTree, wCom), s₀, .of wCom)

/-- **Stage B**: from `s₁` (`α`), `T`'s data and commitment, or `none`. -/
def stageB5 (_a : AuxA5) (s₁ : Digest) : OracleComp KeccakCalls (Option (AuxB5 × CommitmentScalars)) := do
  match honestTData stmt w coins (challengeOf s₁) with
  | none => return none
  | some dt =>
    let (tTree, tCom) ← commitmentWithH callKeccak256 (hc5.cellVars + 4) (honestT coins dt)
    return some ((dt, tTree, tCom), .of tCom)

/-- The prover's reduction proof, from `s₂` (`s`). -/
def proofOf5 (a : AuxA5) (b : AuxB5) (s₂ : Digest) : V5zCore.ReductionProof5 :=
  ⟨.of a.2.2.2.2, .of b.2.2, (honestVals w coins (challengeOf s₂)).1, (honestVals w coins (challengeOf s₂)).2.1,
    (honestVals w coins (challengeOf s₂)).2.2⟩

/-- **The prover's tail** from `s₂`: its reduction and the three openings. -/
def proverTail5 (a : AuxA5) (b : AuxB5) (s₂ : Digest) : OracleComp KeccakCalls (Option Proof5) := do
  let proof := proofOf5 w coins a b s₂
  let some r ← reduceWith5H callKeccak256 hc5.logRows a.2.2.1 stmt proof | return none
  let some oW ← proveClaimWithH callKeccak256 callKeccakF1600 nonceFuel a.2.2.2.1 (honestW w coins)
    r.commitments.witness r.claims.witness | return none
  let some oσ ← proveClaimWithH callKeccak256 callKeccakF1600 nonceFuel a.2.1 hc5.wiringTable5 a.2.2.1
    r.claims.wiring | return none
  let some oT ← proveClaimWithH callKeccak256 callKeccakF1600 nonceFuel b.2.1 (honestT coins b.1)
    r.commitments.table r.claims.copy | return none
  return some ⟨proof, ⟨oW, oσ, oT⟩⟩

/-- **Stage C**: the prover's tail, then the verifier. -/
def stageC5 (a : AuxA5) (b : AuxB5) (_s₁ s₂ : Digest) : OracleComp KeccakCalls Bool := do
  match ← proverTail5 stmt w coins a b s₂ with
  | none => return false
  | some proof => verifyWith5H callKeccak256 callKeccakF1600 hc5.logRows a.1 stmt proof

/-- **The staged run** of the deployed two-call experiment. -/
def stagedRun5 : OracleComp KeccakCalls (Bool × (E × Option E)) :=
  stagedV challengeOf (stageA5 stmt w coins) (stageB5 stmt w coins) (stageC5 stmt w coins)

end DeployedStages

end PcsQuotient5
