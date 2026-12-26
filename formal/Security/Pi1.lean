module

public import Security.Frame
public import Spec.Pi1.Prover
public import Spec.Pi1.Record
public import Spec.Pi1.Data.Shapes

/-!
# π1-rec4's security statements

In the random-permutation model (`Security/Rpm.lean`), π1-rec4 on its own: its setup committed by leanPCS over the
permutation, its verifier's Fiat–Shamir over the permutation, and its three claims proven by the block, each opening
accepted by leanPCS's verifier (`acceptsWith`).

* **Knowledge soundness** (`KnowledgeSoundness`) against the Keccak VM's relation (`Spec.KeccakVm.KvHolds`), on
  public inputs of 32 bytes, for a straight-line extractor that reads the proof's stream, at the reference shapes and
  every program in scope (`Deployment.Valid`: `2^logBytecode` instructions, the last not a `JUMP`; `pi1-setup-check`
  checks the deployed program); bound `ksBound Q`: 155.98 bits, the worst case over every number of calls `T` as
  `−log₂ sup min(1, ε)/T`. No running time is asked of the extractor.
* **Knowledge soundness by the recorded graph** (`RecordedKnowledgeSoundness`): the same with π1 accepted by its
  recorded graph (`recordedAcceptsWith`: `Spec.Pi1.record`, what π2's circuit runs); bound
  `ksBound Q + hazardBound Q` (155.63 bits), the graph differing from the verifier only by the merge hazard.
* **Completeness** (`Completeness`) of the honest prover; bound `completenessBound Q`.

π1 has no contract of its own: in the recursion π2's circuit runs its recorded graph with Keccak-f[1600] itself
(`Security.Recursion`), where π1 is accepted as `recordedAcceptsWith` accepts it with `fs` Keccak-f[1600].
-/

@[expose] public section

namespace Security.Pi1

open Spec Spec.Keccak

/-- **What π1 is deployed with**: its shape and the Keccak VM's program. -/
structure Deployment where
  shape : Spec.Pi1.Shape
  program : Spec.KeccakVm.Program
  deriving Inhabited

/-- The program's IV, the contract's parameter (`PROGRAM_IV`, the same for every program: the setup commitment binds
the program). -/
def Deployment.programIv (_ : Deployment) : Bytes := Spec.Pi1.Data.programIv

/-- **The reference shapes**: 128 signatures (the reference) and 8 (the benchmark's). -/
def shapes : List Spec.Pi1.Shape := [Spec.Pi1.Data.reference, Spec.Pi1.Data.bench8]

/-- **A program in scope**: `2^logBytecode` instructions, the shape's bytecode size (`Spec.KeccakVm.Program.Valid`),
its last instruction not a `JUMP` (`Spec.KeccakVm.SentinelSafe`: leanVM's compiler pads the last slot with a `SET`;
the verifier does not check it, and for a program ending in a `JUMP` its constraints accept runs that are not
executions). The memory's and the tables' sizes are the shape's, admissible at the reference shapes. -/
def Deployment.Valid (deployment : Deployment) : Prop :=
  deployment.program.Valid ∧ Spec.KeccakVm.SentinelSafe deployment.program ∧
    deployment.program.logSize = deployment.shape.logBytecode

instance (program : Spec.KeccakVm.Program) : Decidable (Spec.KeccakVm.SentinelSafe program) :=
  match h : program.code[2 ^ program.logSize - 1]? with
  | none => isTrue fun _ hi ↦ by rw [h] at hi; cases hi
  | some ins =>
    if hj : ins.opcode = .jump then isFalse fun hs ↦ hs ins h hj
    else isTrue fun _ hi ↦ by rw [h] at hi; cases hi; exact hj

instance (deployment : Deployment) : Decidable deployment.Valid := by
  unfold Deployment.Valid; infer_instance

/-- **The deployed setup commitments**: at the reference shape the one its contracts bind (`SetupRoots::REFERENCE`),
at the benchmark's its proof's (`F`). -/
def deployedSetups : List (Spec.Pi1.Shape × Spec.LeanPcs.Commitment) :=
  [(Spec.Pi1.Data.reference, Spec.Pi1.Data.setupReference), (Spec.Pi1.Data.bench8, Spec.Pi1.Data.setupBench8)]

/-- **The setup**: π1's setup words committed by leanPCS over the random permutation, and the calls it made. -/
def setup (deployment : Deployment) : Rpm.Comp (Option Spec.LeanPcs.Commitment × Rpm.Log) :=
  Frame.honestCommitment (Spec.Pi1.setupShape deployment.shape)
    (Spec.Pi1.setupWords deployment.program deployment.shape)

/-- **A π1 proof as submitted**: the public input, the stream, and the openings given to the block. -/
structure Attempt where
  publicInput : Bytes
  stream : Bytes
  openings : List (Bytes × Bytes)
  deriving Inhabited

/-- **π1 accepted**, its Fiat–Shamir over `fs`: the verifier (`Spec.Pi1.verifyWith`) returns three claims, the
openings are of exactly those claims, each well-formed, and leanPCS's verifier over the random permutation accepts
every opening. -/
def acceptsWith (fs : KeccakState → Rpm.Comp KeccakState) (deployment : Deployment) (setup : Spec.LeanPcs.Commitment)
    (attempt : Attempt) : Rpm.Comp Bool := do
  match ← Spec.Pi1.verifyWith fs deployment.shape setup deployment.programIv attempt.publicInput attempt.stream with
  | none => pure false
  | some claims =>
    let verdicts ← attempt.openings.mapM fun (claim, proof) ↦
      Spec.LeanPcs.verifyBytesWith Rpm.queryPermutation Spec.Frame.logInvRate claim proof
    return attempt.openings.map Prod.fst == claims && claims.all Spec.Frame.wellFormed && verdicts.all id

/-! ## Knowledge soundness -/

/-- **A straight-line extractor**: the Keccak VM's witness from the deployment (the shape and the program: the
statement), the public input, the proof's stream and the queries of the setup and the adversary (coins and calls) with
their answers, oldest first. It runs nothing again: it reads the stream for the commitment it extracts under (`C1`'s
root and out-of-domain answer), and the program for the execution's step count. -/
abbrev Extractor : Type := Deployment → Bytes → Bytes → Rpm.Log → Spec.KeccakVm.Witness

/-- An adversary: given the setup commitment, a public input, a stream and openings, with coins, `π` and `π⁻¹`. -/
abbrev Adversary : Type := Spec.LeanPcs.Commitment → Rpm.Comp Attempt

/-- What the experiment outputs: the attempt, the queries of the setup and the adversary, the verdict. -/
structure Outcome where
  attempt : Attempt
  log : Rpm.Log
  accepted : Bool

/-- **The knowledge-soundness experiment**: the setup, the adversary given its commitment (its calls recorded), then
π1 checked over the random permutation. A setup with no commitment makes the attempt rejected. -/
def knowledgeSoundnessExperiment (deployment : Deployment) (adversary : Adversary) : Rpm.Comp Outcome := do
  let (commitment, setupLog) ← setup deployment
  match commitment with
  | none => return ⟨default, setupLog, false⟩
  | some commitment =>
    let (attempt, log) ← Frame.recorded (adversary commitment)
    let accepted ← acceptsWith Rpm.queryPermutation deployment commitment attempt
    return ⟨attempt, setupLog ++ log, accepted⟩

/-- **The adversary breaks knowledge soundness**: π1 is accepted on a public input of 32 bytes (the deployed one's
length: the recursion's frames carry 32), and the extracted witness is not a valid execution of the program on it
(`KvHolds`). -/
def BreaksKnowledgeSoundness (extractor : Extractor) (deployment : Deployment) (outcome : Outcome) : Prop :=
  outcome.accepted = true ∧ outcome.attempt.publicInput.length = 32 ∧
    ¬ Spec.KeccakVm.KvHolds deployment.program outcome.attempt.publicInput
      (extractor deployment outcome.attempt.publicInput outcome.attempt.stream outcome.log)

/-- **The knowledge-soundness bound** at `Q` calls of `π`, `π⁻¹`: `2^-162` a call, charged on the adversary's calls
and `2^41` more (the setup's commitment, the verifier's `2^8 + 2`), for π1-rec4's rounds on the Fiat–Shamir chain
(the sum over its rounds of each round's error times the words its commitments can be read as before it: two a
commitment, the sole candidate of leanPCS's level-0 list fitting the commitment's out-of-domain answer in each of two
readings; at most `2^-163` at both shapes, `Pi1.Sound.hcs_of`), and the out-of-domain events (two candidates made to
agree, a candidate made to fit late, below `2^-170`); `2^-157` a call for leanPCS's
extraction of the three claims and of the setup (its commitment's `2^21` calls and its honest opening's `2^31`); the
collisions (the transcript's 40-byte states, leanPCS's digests), quadratic:
`(Q + 2^41) / 2^162 + (Q + 2^41) / 2^157 + (Q + 2^41)² / 2^313`; 155.98 bits as `−log₂ sup min(1, ε)/T`, `T = Q + 2^41`
(the linear terms alone, 156.96 bits). -/
def ksBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 41) / 2 ^ 162 + ((Q : Rat) + 2 ^ 41) / 2 ^ 157 + ((Q : Rat) + 2 ^ 41) ^ 2 / 2 ^ 313

/-- **Knowledge soundness of π1-rec4** for the extractor `extractor`, at each reference shape and every program in
scope (`Deployment.Valid`): an adversary of at most `Q` calls of `π`, `π⁻¹`, whatever the setup commitment, makes π1
accepted on a 32-byte public input while the extracted witness does not satisfy `KvHolds` with probability at most
`ksBound Q`. -/
def KnowledgeSoundness (extractor : Extractor) : Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes → deployment.Valid →
  ∀ (adversary : Adversary) (Q : Nat), (∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) →
    Rpm.Pr (Rpm.run (knowledgeSoundnessExperiment deployment adversary))
        (BreaksKnowledgeSoundness extractor deployment) ≤ ksBound Q

/-! ## Knowledge soundness by the recorded graph -/

/-- **π1 accepted by its recorded graph**, its Fiat–Shamir over `fs`: the contract's IV, then π1's recorded graph
(`Spec.Pi1.record`, what π2's circuit runs) returns three claims; the openings are checked as in `acceptsWith`. -/
def recordedAcceptsWith (fs : KeccakState → Rpm.Comp KeccakState) (deployment : Deployment)
    (setup : Spec.LeanPcs.Commitment) (attempt : Attempt) : Rpm.Comp Bool := do
  let iv ← Spec.Pi1.contractIvWith fs deployment.shape deployment.programIv setup
  match ← (Spec.Pi1.record deployment.shape setup).runWith fs iv attempt.publicInput attempt.stream with
  | none => pure false
  | some claims =>
    let verdicts ← attempt.openings.mapM fun (claim, proof) ↦
      Spec.LeanPcs.verifyBytesWith Rpm.queryPermutation Spec.Frame.logInvRate claim proof
    return attempt.openings.map Prod.fst == claims && claims.all Spec.Frame.wellFormed && verdicts.all id

/-- **The knowledge-soundness experiment by the recorded graph**: `knowledgeSoundnessExperiment` with π1 accepted by
its recorded graph over the random permutation (`recordedAcceptsWith`). -/
def recordedExperiment (deployment : Deployment) (adversary : Adversary) : Rpm.Comp Outcome := do
  let (commitment, setupLog) ← setup deployment
  match commitment with
  | none => return ⟨default, setupLog, false⟩
  | some commitment =>
    let (attempt, log) ← Frame.recorded (adversary commitment)
    let accepted ← recordedAcceptsWith Rpm.queryPermutation deployment commitment attempt
    return ⟨attempt, setupLog ++ log, accepted⟩

/-- **The merge hazard's bound** at `Q` calls of `π`, `π⁻¹`: π2's circuit runs π1's recorded graph
(`Spec.Pi1.record`), whose merges of points are by node where the verifier's are by value; they differ only at a root
`t` of `Z_bad = (y_0 + X)(y_0 + p_0)`, of degree at most `2^17`, `p_0` drawn before `t` (`Pi1.Hazard`). `2^-174` a call
for `t`, charged on the adversary's calls and `2^41` more (the setup's commitment, the verifier's prefix); the chain's
collisions, quadratic: `(Q + 2^41) / 2^174 + (Q + 2^41)² / 2^313`. -/
def hazardBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 41) / 2 ^ 174 + ((Q : Rat) + 2 ^ 41) ^ 2 / 2 ^ 313

/-- **Knowledge soundness of π1-rec4 accepted by its recorded graph** (as π2's circuit runs it), for the extractor
`extractor`, at each reference shape and every program in scope: as `KnowledgeSoundness`, at
`ksBound Q + hazardBound Q` (the graph differs from the verifier only by the merge hazard). -/
def RecordedKnowledgeSoundness (extractor : Extractor) : Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes → deployment.Valid →
  ∀ (adversary : Adversary) (Q : Nat), (∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) →
    Rpm.Pr (Rpm.run (recordedExperiment deployment adversary))
        (BreaksKnowledgeSoundness extractor deployment) ≤ ksBound Q + hazardBound Q

/-! ## Completeness -/

/-- **A completeness choice**: a public input and a witness. -/
structure CompletenessChoice where
  publicInput : Bytes
  witness : Spec.KeccakVm.Witness
  deriving Inhabited

/-- **In scope**: the witness is a valid execution of the program on the public input, it fits the shape, and the
public input has 32 bytes (the recursion's frames carry 32; the prover hashes the public input, so its calls are
bounded only on bounded inputs). -/
def CompletenessChoice.Valid (deployment : Deployment) (choice : CompletenessChoice) : Prop :=
  Spec.KeccakVm.KvHolds deployment.program choice.publicInput choice.witness ∧
    Spec.Pi1.Fits deployment.shape deployment.program choice.witness = true ∧ choice.publicInput.length = 32

/-- A completeness adversary: given the setup commitment, a choice, with coins, `π` and `π⁻¹`. -/
abbrev CompletenessAdversary : Type := Spec.LeanPcs.Commitment → Rpm.Comp CompletenessChoice

/-- **The completeness experiment**: the setup, the adversary's choice, the honest prover over the random
permutation, then π1 checked; rejected if no proof is made or the setup has no commitment. -/
def completenessExperiment (deployment : Deployment) (adversary : CompletenessAdversary) :
    Rpm.Comp (CompletenessChoice × Bool) := do
  let (commitment, _) ← setup deployment
  match commitment with
  | none => return (← adversary default, false)
  | some commitment =>
    let choice ← adversary commitment
    match ← Spec.Pi1.proveWith Rpm.queryPermutation Rpm.queryPermutation deployment.shape deployment.programIv
        deployment.program choice.publicInput choice.witness with
    | none => return (choice, false)
    | some proof =>
      return (choice, ← acceptsWith Rpm.queryPermutation deployment commitment
        ⟨choice.publicInput, proof.stream, proof.openings⟩)

/-- **The completeness bound** at `Q` calls of the adversary: `2^-160` for each call whose answer may be one of the
honest run's challenges (the adversary's, which may grind its choice, and the honest prover's and verifier's, at most
`2^34`), the challenge degenerate (a bus `β` that makes a pulled fingerprint vanish on an active row, a point `t` where
the verifier's vanishing ratios degenerate); `2^-316` for each pair of calls, the collisions that would unbind a
challenge from the honest run (two of `C1`'s trees with one root, a root computed after its challenge, a capacity
reached by an inverse call); and leanPCS's completeness for the three openings, the prover's `2^33` calls added to the
adversary's: `(Q + 2^34) / 2^160 + (Q + 2^34)² / 2^316 + 3 · Security.LeanPcs.completenessBound (Q + 2^33)`. -/
def completenessBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 34) / 2 ^ 160 + ((Q : Rat) + 2 ^ 34) ^ 2 / 2 ^ 316 + 3 * Security.LeanPcs.completenessBound (Q + 2 ^
    33)

/-- **Completeness of π1-rec4**, at each reference shape and every program: an adversary of at most `Q` calls of `π`,
`π⁻¹` chooses a public input and a witness; the choice is in scope and yet the honest proof is rejected, or none is
made, with probability at most `completenessBound Q`. -/
def Completeness : Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes →
  ∀ (adversary : CompletenessAdversary) (Q : Nat),
    (∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) →
    Rpm.Pr (Rpm.run (completenessExperiment deployment adversary))
        (fun outcome ↦ outcome.1.Valid deployment ∧ outcome.2 = false) ≤ completenessBound Q

end Security.Pi1

end
