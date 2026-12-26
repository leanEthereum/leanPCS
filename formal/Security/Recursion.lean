module

public import Security.Pi1
public import Spec.Recursion

/-!
# The recursion's security statements

For each fold of π2 (`Spec.Pi2.Fold`: D8t's fold values, S32's block fold), the leanVM recursion's frame: π2's PIOP
contract, whose circuit runs π1-rec4's verifier on π1's proof and hashes π1's three claims, in a proof frame whose
block proves π1's three claims and π2's own. In the random-permutation model (`Security/Rpm.lean`): both setups
committed by leanPCS over the permutation, π2's transcript and every opening over the permutation; what π2's circuit
computes (π1's Fiat–Shamir, the claims' `h40`) is Keccak-f[1600] itself, and so `pcs_statement`, which the block
compares with the circuit's hashes.

* **Knowledge soundness as an explicit reduction** (`KnowledgeSoundnessReduction`), for every program, in π1's scope
  or not: an adversary that makes a frame accepted while π1's extractor finds no valid execution does so with
  probability at most π2's bound (`pi2Bound`, 157.1 bits in both folds as `−log₂ sup min(1, ε)/T`), plus the
  probabilities that two adversaries built from it explicitly (with π2's extractor) break π1-rec4 accepted by its
  recorded graph (what π2's circuit runs) with Keccak-f[1600] as its Fiat–Shamir, or find an `h40` collision (two
  inputs of the frame's statement or of a claim's hash); π2's extractor is leanPCS's on `W`, read at the cells of π2's
  circuit, so nothing in them is chosen by the proof. Keccak-f[1600] is a fixed function: those two terms are the
  Fiat–Shamir heuristic and SHAKE256-320's collision resistance for these adversaries, not bounds in the model. The
  first's analogue with the random permutation as π1's Fiat–Shamir is bounded by `Pi1.RecordedKnowledgeSoundness`
  (`ksBound Q + hazardBound Q`) for programs in π1's scope (`Pi1.Deployment.Valid`: the last instruction not a
  `JUMP`), such as the deployed one (checked by the evaluated `pi1Setups`), and an adversary given π1's setup
  commitment alone (`pi1Adversary` is given both setups).
* **Completeness** (`Completeness`): the honest frame (π1's prover, then π2's) is accepted, but with probability at
  most `completenessBound` and that of π1's honest run at Keccak-f[1600] failing on its own, a term no theorem
  bounds.
-/

@[expose] public section

namespace Security.Recursion

open Spec Spec.LeanIsa

/-- **The deployments of a fold**: at 128 signatures (the reference) and 8 (the benchmark's). -/
def deployments (fold : Spec.Pi2.Fold) : List Spec.Recursion.Deployment :=
  [Spec.Recursion.reference fold, Spec.Recursion.bench8 fold]

/-- **The setups**: π1's and π2's commitments, and the calls they made. -/
structure Setup where
  pi1 : Spec.LeanPcs.Commitment
  pi2 : Spec.LeanPcs.Commitment
  log : Rpm.Log
  deriving Inhabited

/-- The program's IV, the contracts' parameter (`PROGRAM_IV`: the setup commitment binds the program). -/
def programIv : Bytes := Spec.Pi1.Data.programIv

/-- **π2's circuit** of a deployment at π1's setup commitment: compiled from π1's verifier recorded there
(`Spec.Recursion.circuitAt`). -/
def circuitAt (deployment : Spec.Recursion.Deployment) (pi1Setup : Spec.LeanPcs.Commitment) : Spec.Pi2.Circuit :=
  Spec.Recursion.circuitAt deployment.fold deployment.pi1Shape programIv pi1Setup

/-- **π2's instance** of a deployment at the setups (`Spec.Recursion.instanceAt`). -/
def instanceAt (deployment : Spec.Recursion.Deployment) (setup : Setup) : Spec.Pi2.Instance :=
  Spec.Recursion.instanceAt deployment.fold deployment.pi1Shape programIv setup.pi1 setup.pi2

/-- **The setup** of a deployment and a program, in the model: π1's setup words committed by leanPCS over the random
permutation, then π2's (`σ` of the circuit compiled at π1's setup commitment). None if either has no commitment. -/
def setup (deployment : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) : Rpm.Comp (Option Setup) := do
  let (pi1, pi1Log) ← Frame.honestCommitment (Spec.Pi1.setupShape deployment.pi1Shape)
    (Spec.Pi1.setupWords program deployment.pi1Shape)
  match pi1 with
  | none => return none
  | some pi1 =>
    let circuit := circuitAt deployment pi1
    let (pi2, pi2Log) ← Frame.honestCommitment circuit.setupShape (Spec.Pi2.setupWords circuit)
    return pi2.map fun pi2 ↦ ⟨pi1, pi2, pi1Log ++ pi2Log⟩

/-- π1 as the recursion deploys it: the deployment's shape and the program. -/
def pi1Deployment (deployment : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) : Pi1.Deployment :=
  ⟨deployment.pi1Shape, program⟩

/-- **The statement π2's contract returns** on a reduction (`Spec.Pi2.Instance.verifyFrameWith`'s), at
Keccak-f[1600]: `pcs_statement` of π1's claim hashes as the stream carries them and of the claims the instance
encodes. -/
def statementOf (inst : Spec.Pi2.Instance) (reduced : Spec.Pi2.Reduced) : Bytes :=
  Spec.Frame.statementOfHashes (reduced.hashes ++ (inst.claims reduced).map Spec.Frame.claimHash)

/-- **π2's verifier in the model** on the PIOP's input `claim ‖ transcript`: its Fiat–Shamir over the random
permutation, at the setups (`instanceAt`). -/
def reduceOf (deployment : Spec.Recursion.Deployment) (setup : Setup) (input : Bytes) :
    Rpm.Comp (Option Spec.Pi2.Reduced) :=
  (instanceAt deployment setup).verifyWith Rpm.queryPermutation (input.take Spec.Pi2.claimBytesLen)
    (input.drop Spec.Pi2.claimBytesLen)

/-- **π2's PIOP contract in the model**: π2's verifier of the fold, its Fiat–Shamir over the random permutation, at
the setups (`instanceAt`), returning `pcs_statement` of π1's claim hashes and π2's claims at Keccak-f[1600]
(`statementOf`), as π2's circuit computes π1's claims' hashes and the block the statement (at Keccak-f[1600] it is
`Spec.Pi2.Instance.verifyFrameWith`). -/
def piop (deployment : Spec.Recursion.Deployment) (setup : Setup) (input : Bytes) : Rpm.Comp (Option Bytes) :=
  (·.map (statementOf (instanceAt deployment setup))) <$> reduceOf deployment setup input

/-- **A recursion frame accepted**: `Frame.frameAccepts` with π2's PIOP contract and `pcs_statement` at
Keccak-f[1600]. -/
def accepts (deployment : Spec.Recursion.Deployment) (setup : Setup) (attempt : Frame.Attempt) : Rpm.Comp Bool :=
  Frame.frameAccepts (piop deployment setup) Frame.concretePcsStatement attempt.data attempt.openings

/-- The frame's message: π1's public input. -/
def publicInputOf (data : Bytes) : Bytes := ((Spec.Frame.resolvedClaim data).map (·.msg)).getD []

/-! ## Knowledge soundness -/

/-- **Where π2's witness holds π1's stream**, at a deployment and π1's setup commitment: the cells of π2's circuit's
plan (`Spec.Pi2.StreamCell`), which the proofs compute from the compiler's run. -/
abbrev StreamCells : Type := Spec.Recursion.Deployment → Spec.LeanPcs.Commitment → List Spec.Pi2.StreamCell

/-- **π2's extractor**, explicit: π1's stream as π2's witness holds it, read at its cells (`Spec.Pi2.pi1StreamOf`)
from the positions' values (`Spec.Pi2.positionValues`) of the words leanPCS's extractor `pcsExtractor` reads under
`W`'s commitment (`Instance.witnessCommitment` of the frame's transcript) from the queries of the setups and the
adversary (coins and calls); empty where there is no commitment or no words. It neither calls the permutation nor runs
the adversary again. -/
def pi2Extractor (cells : StreamCells) (pcsExtractor : Security.LeanPcs.CommitmentExtractor)
    (deployment : Spec.Recursion.Deployment) (setup : Setup) (attempt : Frame.Attempt) (log : Rpm.Log) : Bytes :=
  let inst := instanceAt deployment setup
  match (Spec.Frame.transcript attempt.data).bind inst.witnessCommitment with
  | none => []
  | some witness =>
    match pcsExtractor inst.circuit.witnessShape witness log with
    | none => []
    | some words =>
      Spec.Pi2.pi1StreamOf (cells deployment setup.pi1) (Spec.Pi2.positionValues inst.circuit.logN words.toList)

/-- **An extractor**: the Keccak VM's witness from the deployment and the program (the statement), the setups, the
frame and the queries of the setups and the adversary (coins and calls) with their answers. -/
abbrev Extractor : Type :=
  Spec.Recursion.Deployment → Spec.KeccakVm.Program → Setup → Frame.Attempt → Rpm.Log → Spec.KeccakVm.Witness

/-- **The recursion's extractor**: π1's, at π1's deployment (`pi1Deployment`), on the frame's public input and the
stream π2's extractor reads off the frame (`pi2Extractor`). -/
def extractorOf (pi1Extractor : Pi1.Extractor) (pcsExtractor : Security.LeanPcs.CommitmentExtractor) (cells : StreamCells) :
    Extractor :=
  fun deployment program setup attempt log ↦ pi1Extractor (pi1Deployment deployment program)
    (publicInputOf attempt.data) (pi2Extractor cells pcsExtractor deployment setup attempt log) log

/-- An adversary: given the setups, a frame and its openings, with coins, `π` and `π⁻¹`. -/
abbrev Adversary : Type := Setup → Rpm.Comp Frame.Attempt

/-- What the experiment outputs: the frame, the calls of the setups and the adversary, the verdict, the setups (the
default where a setup has no commitment). -/
structure Outcome where
  attempt : Frame.Attempt
  log : Rpm.Log
  accepted : Bool
  setup : Setup

/-- **The knowledge-soundness experiment**: the setups, the adversary given them (its calls recorded), then the frame
checked. A setup with no commitment makes the frame rejected. -/
def experiment (deployment : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (adversary : Adversary) :
    Rpm.Comp Outcome := do
  match ← setup deployment program with
  | none => return ⟨default, [], false, default⟩
  | some setup =>
    let (attempt, log) ← Frame.recorded (adversary setup)
    let accepted ← accepts deployment setup attempt
    return ⟨attempt, setup.log ++ log, accepted, setup⟩

/-- **The adversary breaks knowledge soundness**: the frame is accepted, and the extracted witness is not a valid
execution of the program on the frame's public input (`KvHolds`). -/
def BreaksKnowledgeSoundness (extractor : Extractor) (deployment : Spec.Recursion.Deployment)
    (program : Spec.KeccakVm.Program) (outcome : Outcome) : Prop :=
  outcome.accepted = true ∧
    ¬ Spec.KeccakVm.KvHolds program (publicInputOf outcome.attempt.data)
      (extractor deployment program outcome.setup outcome.attempt outcome.log)

/-! ### π2's bound -/

/-- **π2's rounds a call**: the challenges of π2's Fiat–Shamir chain in their bad sets, the rounds summed, each over
the two words a commitment can be read as (the sole candidate of leanPCS's level-`0` list that fits the commitment's
out-of-domain answer, in each of two readings of the word): `2^29 + 2^14` (the copy argument's `α` and `γ`, `t`'s
identity of degree at most `4N + 1`, `N = 2^24` with D8t's fold values, `2^23` with S32's block fold), and the
out-of-domain events (two candidates made to agree, a candidate made to fit late, both below `2^17`):
`(2^29 + 2^18) / 2^192`, `2^-163.0`, in both folds. -/
def pi2RoundError : Spec.Pi2.Fold → Rat
  | .values => (2 ^ 29 + 2 ^ 18) / 2 ^ 192
  | .block => (2 ^ 29 + 2 ^ 18) / 2 ^ 192

/-- **π2's bound** at `Q` calls of `π`, `π⁻¹`: its rounds summed and `3 · 2^-160` for the openings (leanPCS's
extraction of π2's own three claims, the frame's last three, with `W`'s and `Q`'s out-of-domain binding; and the
setups' honest commitments, whose words the openings must extract) a call, charged on the adversary's calls and `2^42`
more (the setups' two commitments and π2's setup's honest opening, the verifier's, the block's), and the collisions
(the transcript's 40-byte states, leanPCS's digests): `(Q + 2^42) (pi2RoundError fold + 3 / 2^160) + (Q + 2^42)² /
2^315`: 157.1 bits as `−log₂ sup min(1, ε)/T`, `T = Q + 2^42`, in both folds (with the quadratic term;
the linear terms alone, 158.36 bits). -/
def pi2Bound (fold : Spec.Pi2.Fold) (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 42) * (pi2RoundError fold + 3 / 2 ^ 160) + ((Q : Rat) + 2 ^ 42) ^ 2 / 2 ^ 315

/-! ### The adversaries the reduction builds -/

/-- **π1's adversary**: the adversary, its calls recorded; then π1's public input (the frame's), π1's stream (π2's
extractor's) and the frame's first three openings (π1's claims). It makes the adversary's calls and no other. -/
def pi1Adversary (cells : StreamCells) (pcsExtractor : Security.LeanPcs.CommitmentExtractor)
    (deployment : Spec.Recursion.Deployment) (adversary : Adversary) (setup : Setup) : Rpm.Comp Pi1.Attempt := do
  let (attempt, log) ← Frame.recorded (adversary setup)
  return ⟨publicInputOf attempt.data, pi2Extractor cells pcsExtractor deployment setup attempt (setup.log ++ log),
    attempt.openings.take 3⟩

/-- What π1's experiment outputs: the setups, π1's attempt, the calls of the setups and the adversary, π1's verdict
with Keccak-f[1600] as its Fiat–Shamir. -/
structure Pi1Outcome where
  setup : Option Setup
  attempt : Pi1.Attempt
  log : Rpm.Log
  accepted : Bool
  deriving Inhabited

/-- **π1 accepted by its recorded graph with Keccak-f[1600] as its Fiat–Shamir** (`Pi1.recordedAcceptsWith` at
`Spec.Frame.keccakPermutation`): π1's recorded graph (`Spec.Pi1.record`, what π2's circuit runs) at π1's contract IV
returns three claims, the openings are of exactly those claims, each well-formed, and leanPCS's verifier over the
random permutation accepts every opening. -/
def pi1Accepts (deployment : Pi1.Deployment) (setup : Spec.LeanPcs.Commitment) (attempt : Pi1.Attempt) : Rpm.Comp Bool :=
  match (Spec.Pi1.record deployment.shape setup).run
      (Spec.Pi1.contractIv deployment.shape deployment.programIv setup) attempt.publicInput attempt.stream with
  | none => pure false
  | some claims => do
    let verdicts ← attempt.openings.mapM fun (claim, proof) ↦
      Spec.LeanPcs.verifyBytesWith Rpm.queryPermutation Spec.Frame.logInvRate claim proof
    return attempt.openings.map Prod.fst == claims && claims.all Spec.Frame.wellFormed && verdicts.all id

/-- **π1-rec4's experiment with Keccak-f[1600] as its Fiat–Shamir**, in the recursion: the setups, an adversary given
them (its calls recorded), then π1 checked (`pi1Accepts`: π1's recorded graph at Keccak-f[1600], the openings over
the random permutation). -/
def pi1KeccakExperiment (deployment : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp Pi1.Attempt) : Rpm.Comp Pi1Outcome := do
  match ← setup deployment program with
  | none => return default
  | some setup =>
    let (attempt, log) ← Frame.recorded (adversary setup)
    let accepted ← pi1Accepts (pi1Deployment deployment program) setup.pi1 attempt
    return ⟨some setup, attempt, setup.log ++ log, accepted⟩

/-- **π1 broken with Keccak-f[1600]**: π1 is accepted by its recorded graph on a public input of 32 bytes, and π1's
extractor finds no valid execution (`Pi1.BreaksKnowledgeSoundness`'s event). -/
def Pi1Breaks (pi1Extractor : Pi1.Extractor) (deployment : Spec.Recursion.Deployment)
    (program : Spec.KeccakVm.Program) (outcome : Pi1Outcome) : Prop :=
  outcome.accepted = true ∧ outcome.attempt.publicInput.length = 32 ∧
    ¬ Spec.KeccakVm.KvHolds program outcome.attempt.publicInput
      (pi1Extractor (pi1Deployment deployment program) outcome.attempt.publicInput outcome.attempt.stream
        outcome.log)

/-- **An `h40` collision** at Keccak-f[1600]: a tag and two different inputs of one `h40` (each `h40` is one
SHAKE256-320 call, `Spec.Frame.h40_eq`). -/
def H40Collision (c : Bytes × Bytes × Bytes) : Prop :=
  c.2.1 ≠ c.2.2 ∧ Spec.Frame.h40 c.1 c.2.1 = Spec.Frame.h40 c.1 c.2.2

/-- **The `h40` inputs a frame's statement compares** (`statementOf` against the block's `pcs_statement`): the
statement's, of the declared claims' hashes and of those π2's contract hashes (the stream's π1 claim hashes, then its
own claims'); then each declared claim against the claim π2's contract hashes at its place, π2's own claims the last
ones: those before them against π1's hashed claims `pi1Claims`, then π2's own. -/
def h40Inputs (inst : Spec.Pi2.Instance) (reduced : Spec.Pi2.Reduced) (declared pi1Claims : List Bytes) :
    List (Bytes × Bytes × Bytes) :=
  let k := declared.length - (inst.claims reduced).length
  (Spec.Frame.statementTag, Spec.Frame.statementInput (declared.map Spec.Frame.claimHash),
      Spec.Frame.statementInput (reduced.hashes ++ (inst.claims reduced).map Spec.Frame.claimHash)) ::
    ((declared.take k).zip (pi1Claims.take reduced.hashes.length) ++ (declared.drop k).zip (inst.claims reduced)).map
      fun (x, y) ↦ (Spec.Frame.claimTag, x, y)

/-- **The collision adversary**: the adversary, its calls recorded; then π2's verifier in the model on the frame
(`reduceOf`), and the `h40` inputs the frame's statement compares (`h40Inputs`), π1's hashed claims those π1's
recorded graph returns, with Keccak-f[1600], on π2's extractor's stream; none if π2's verifier rejects. -/
def collisionAdversary (cells : StreamCells) (pcsExtractor : Security.LeanPcs.CommitmentExtractor)
    (deployment : Spec.Recursion.Deployment) (adversary : Adversary) (setup : Setup) :
    Rpm.Comp (List (Bytes × Bytes × Bytes)) := do
  let (attempt, log) ← Frame.recorded (adversary setup)
  let stream := pi2Extractor cells pcsExtractor deployment setup attempt (setup.log ++ log)
  let pi1Claims := ((Spec.Pi1.record deployment.pi1Shape setup.pi1).run
    (Spec.Pi1.contractIv deployment.pi1Shape programIv setup.pi1) (publicInputOf attempt.data) stream).getD []
  match Spec.Frame.piopInput attempt.data with
  | none => pure []
  | some input =>
    return match ← reduceOf deployment setup input with
      | some reduced =>
        h40Inputs (instanceAt deployment setup) reduced (attempt.openings.map Prod.fst) pi1Claims
      | none => []

/-- **The collision experiment**: the setups, then the collision adversary given them. -/
def collisionExperiment (deployment : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp (List (Bytes × Bytes × Bytes))) : Rpm.Comp (List (Bytes × Bytes × Bytes)) := do
  match ← setup deployment program with
  | none => return []
  | some setup => adversary setup

/-- **Knowledge soundness of the recursion as an explicit reduction**, of a fold, for π1's extractor and leanPCS's,
π2's witness read at the cells `cells`: at each deployment and every program, in π1's scope or not, an adversary of at
most `Q` calls of `π`, `π⁻¹`, whatever the setups, breaks knowledge soundness (with π1's extractor) with probability at most `pi2Bound fold Q`, plus
the probabilities that `pi1Adversary` breaks π1-rec4 accepted by its recorded graph with Keccak-f[1600] as its
Fiat–Shamir, and that `collisionAdversary` outputs an `h40` collision. Both are built from the adversary and π2's
extractor (`pi2Extractor`, leanPCS's extractor on `W`, read at `cells`); the first makes the adversary's calls only,
the second those and π2's verifier's. The first term's analogue over the random permutation,
`Pi1.RecordedKnowledgeSoundness` (bound `ksBound Q + hazardBound Q`), holds for programs in π1's scope
(`Pi1.Deployment.Valid`), such as the deployed one (`Security.Contracts.Pi1SetupsAreDeployed`), and for an adversary
given π1's setup commitment alone; `pi1Adversary` is also given π2's setup commitment and the setups' calls (`Setup`).
For a program ending in a `JUMP` the π1 term may be close to 1. -/
def KnowledgeSoundnessReduction (fold : Spec.Pi2.Fold) (pi1Extractor : Pi1.Extractor)
    (pcsExtractor : Security.LeanPcs.CommitmentExtractor) (cells : StreamCells) : Prop :=
  ∀ deployment ∈ deployments fold, ∀ (program : Spec.KeccakVm.Program) (adversary : Adversary) (Q : Nat),
    (∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) →
    Rpm.Pr (Rpm.run (experiment deployment program adversary))
        (BreaksKnowledgeSoundness (extractorOf pi1Extractor pcsExtractor cells) deployment program) ≤
      pi2Bound fold Q +
        Rpm.Pr (Rpm.run (pi1KeccakExperiment deployment program (pi1Adversary cells pcsExtractor deployment adversary)))
          (Pi1Breaks pi1Extractor deployment program) +
        Rpm.Pr (Rpm.run (collisionExperiment deployment program
            (collisionAdversary cells pcsExtractor deployment adversary)))
          (fun outcome ↦ ∃ c ∈ outcome, H40Collision c)

/-! ## Completeness -/

/-- **A completeness choice**: π1's public input, the witness, and the PIOP contract's address the frame names. -/
structure CompletenessChoice where
  publicInput : Bytes
  witness : Spec.KeccakVm.Witness
  address : Bytes
  deriving Inhabited

/-- **In scope**: a 32-byte public input, a witness that is a valid execution of the program on it and fits the
shape, and a nonzero 20-byte address. -/
def CompletenessChoice.Valid (deployment : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (choice : CompletenessChoice) : Prop :=
  choice.publicInput.length = 32 ∧
    Spec.KeccakVm.KvHolds program choice.publicInput choice.witness ∧
    Spec.Pi1.Fits deployment.pi1Shape program choice.witness = true ∧
    choice.address.length = Spec.Frame.piopBytes ∧ choice.address.any (· != 0) = true

/-- What the completeness experiment outputs: the choice, the verdict, and whether π1's honest run at Keccak-f[1600]
failed on its own (no proof, or π1's verifier at Keccak-f[1600] or π1's recorded graph, which π2's circuit computes,
not returning the proof's claims: the graph differs from the verifier only by the merge hazard). -/
structure CompletenessOutcome where
  choice : CompletenessChoice
  accepted : Bool
  pi1Fails : Bool
  deriving Inhabited

/-- **The completeness experiment**: the setups, the adversary's choice, π1's honest prover (its Fiat–Shamir with
Keccak-f[1600], its commitments and openings over the random permutation), π2's honest prover over the random
permutation (on the frame's resolved claim and π1's stream, its witness by the plan of π2's circuit at π1's setup
commitment, `Spec.Pi2.planAt`), then the frame (`claim ‖ pcs_statement of the claims ‖ π2's transcript`, π1's and
π2's openings) checked. -/
def completenessExperiment (deployment : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) : Rpm.Comp CompletenessOutcome := do
  match ← setup deployment program with
  | none => return ⟨← adversary default, false, false⟩
  | some setup =>
    let choice ← adversary setup
    match ← Spec.Pi1.proveWith Spec.Frame.keccakPermutation Rpm.queryPermutation deployment.pi1Shape programIv
        program choice.publicInput choice.witness with
    | none => return ⟨choice, false, true⟩
    | some pi1 =>
      let pi1Claims := pi1.openings.map Prod.fst
      let pi1Fails :=
        Id.run (Spec.Pi1.verifyWith Spec.Frame.keccakPermutation deployment.pi1Shape setup.pi1 programIv
            choice.publicInput pi1.stream) != some pi1Claims ||
          (Spec.Pi1.record deployment.pi1Shape setup.pi1).run
              (Spec.Pi1.contractIv deployment.pi1Shape programIv setup.pi1) choice.publicInput pi1.stream !=
            some pi1Claims
      let claim : Spec.Frame.ResolvedClaim := ⟨Spec.Frame.emptyKey choice.address, choice.publicInput⟩
      match ← Spec.Pi2.proveWith Rpm.queryPermutation (instanceAt deployment setup)
          (Spec.Pi2.planAt deployment.fold deployment.pi1Shape programIv setup.pi1) claim.bytes pi1.stream with
      | none => return ⟨choice, false, pi1Fails⟩
      | some pi2 =>
        let claims := pi1Claims ++ pi2.openings.map Prod.fst
        let data := Spec.Frame.proofFrame claim (Spec.Frame.pcsStatement claims) pi2.transcript
        let accepted ← accepts deployment setup ⟨data, pi1.openings ++ pi2.openings⟩
        return ⟨choice, accepted, pi1Fails⟩

/-- **The completeness bound** of a fold at `Q` calls of the adversary, the honest run's calls (the setups', the
provers' and the frame check's: at most `2^35`) added to the adversary's: `(Q + 2^35) / 2^160 + (Q + 2^35)² / 2^317`
for π2's run's degenerate challenges (a fresh answer in a bad set, or a collision of the permutation's answers, the
transcript's 40-byte states included), and leanPCS's completeness for π2's own openings (π1's refused make π1's run
fail on its own):
`(Q + 2^35) / 2^160 + (Q + 2^35)² / 2^317 + ownClaims · Security.LeanPcs.completenessBound (Q + 2^35)`.
-/
def completenessBound (fold : Spec.Pi2.Fold) (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 35) / 2 ^ 160 + ((Q : Rat) + 2 ^ 35) ^ 2 / 2 ^ 317 +
    (fold.ownClaims : Rat) * Security.LeanPcs.completenessBound (Q + 2 ^ 35)

/-- **Completeness of the recursion**, of a fold: at each deployment and every program, an adversary of at most `Q`
calls of `π`, `π⁻¹` chooses a public input, a witness and an address; the choice is in scope and yet the honest frame
is rejected with probability at most `completenessBound fold Q` plus the probability that the choice is in scope and
π1's honest run at Keccak-f[1600] fails on its own. -/
def Completeness (fold : Spec.Pi2.Fold) : Prop :=
  ∀ deployment ∈ deployments fold, ∀ (program : Spec.KeccakVm.Program)
    (adversary : Setup → Rpm.Comp CompletenessChoice) (Q : Nat),
    (∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) →
    Rpm.Pr (Rpm.run (completenessExperiment deployment program adversary))
        (fun outcome ↦ outcome.choice.Valid deployment program ∧ outcome.accepted = false) ≤
      completenessBound fold Q +
        Rpm.Pr (Rpm.run (completenessExperiment deployment program adversary))
          (fun outcome ↦ outcome.choice.Valid deployment program ∧ outcome.pi1Fails = true)

end Security.Recursion

end
