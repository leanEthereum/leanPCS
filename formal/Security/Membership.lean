module

public import Security.Frame
public import Spec.Membership.Prover

/-!
# Membership v5d's security statements

In the random-permutation model (`Probability.lean`), for the deployed membership proof (`Spec.Membership`): its PIOP
contract run in a proof frame (`Security.Frame`), the index committed by leanPCS over the permutation (`setup`), every
Keccak-256 (the transcript, `h40`) and SHAKE256-320 (leanPCS's trees) call a call of the permutation.

* **Knowledge soundness** (`KnowledgeSoundness`): a straight-line extractor reads the statement, the frame and the
  queries the setup and the adversary made (their coins and calls), and finds a witness whenever the frame is
  accepted; bound `ksBound Q`: `2^-93` at `Q = 0`, about `Q · 2^-126` above, 126 bits as `Q/ε` at `Q = 2^64`, `≥ 1`
  from `Q ≈ 2^126`. No running time is asked of the extractor.
* **Completeness** (`Completeness`): the honest prover's frame is accepted; bound `completenessBound Q`.
* **Zero knowledge** in leanPCS's model of a simulator (`Simulator`, as `Security.LeanPcs.Simulator`): in the ideal
world a
  stateful simulator answers every call of `π`, `π⁻¹` and makes the proofs from the statements alone. One proof
  (`ZeroKnowledge`), with a phase of calls before the statement is chosen (`ZeroKnowledgePre`), several proofs on one
  state of the simulator (`ZeroKnowledgeMulti`); bound `zkBound Q = (Q + 2^33)/2^119 + (Q + 2^33)²/2^195 + 2^-123`:
  `2^-86` at `Q = 0`, the quadratic term ahead from `Q ≈ 2^76`, `≥ 1` from `Q ≈ 2^97.5` (`zkMultiBound k Q`: about
  `k (k + 1) · 2^-86` at `Q = 0`). For well-formed statements (`WellFormed`: a key of a PIOP contract with no
  `piop_key`, as the deployed contract requires).
* **Simulation-extractability** (`SimExtractable`): knowledge soundness while the simulator answers every call and
  gives simulated proofs of statements of the adversary's choice (`Simulable`), for a frame whose check reads no
  answer from what a simulated proof programmed (`Simulator.fromProof`), the extractor reading the queries made before
  the check. The exclusion is the simulator's own predicate, which zero knowledge does not constrain; for the deployed
  simulator it leaves out every frame that reuses a simulated proof's commitments, Merkle paths or openings (a
  simulated proof under another key, its `W` under another `root`): weaker than the usual notion, which asks a fresh
  statement or proof instead.

The honest prover's coins are uniform words (`uniformDraw`): the deployed prover draws them from ChaCha12 under a
Keccak-256 key (`Spec.Chacha`), so the deployed prover's zero knowledge rests on ChaCha12's pseudorandomness too.
-/

@[expose] public section

namespace Security.Membership

open Spec Spec.Field Spec.Keccak Spec.LeanIsa
open Spec.Membership (Statement Witness Relation Proof)

/-! ## The deployed membership proof in the model -/

/-- **The setup**: the index committed by leanPCS over the random permutation, and the calls it made. -/
def setup : Rpm.Comp (Option Spec.LeanPcs.Commitment × Rpm.Log) :=
  Frame.honestCommitment Spec.Membership.indexShape (Spec.Membership.indexWords ())

/-- **The PIOP contract in the model**, at the index commitment `index`: the verifier over the random permutation
(`Spec.Membership.verifyFrameWith`), returning `pcs_statement` of its three claims, computed over the permutation. -/
def piop (index : Spec.LeanPcs.Commitment) (input : Bytes) : Rpm.Comp (Option Bytes) := do
  match ← Spec.Membership.verifyFrameWith Rpm.queryPermutation index input with
  | none => pure none
  | some claims => some <$> Frame.idealPcsStatement claims

/-- **A membership frame accepted**: `Frame.frameAccepts` with membership's PIOP contract at `index`. -/
def accepts (index : Spec.LeanPcs.Commitment) (attempt : Frame.Attempt) : Rpm.Comp Bool :=
  Frame.frameAccepts (piop index) Frame.idealPcsStatement attempt.data attempt.openings

/-- **The statement a frame names**: `msg = y ‖ root`, the key the PIOP contract's address and its `piop_key`. -/
def statementOf (claim : Spec.Frame.ResolvedClaim) : Statement :=
  ⟨claim.msg.take 32, claim.msg.drop 32, claim.key⟩

/-- **The honest prover's coins**: `count` uniform words of `K` for every stream it draws. -/
def uniformDraw (_stream : UInt64) (count : Nat) : Rpm.Comp (List K) :=
  Rpm.liftCoins (Security.LeanPcs.draws count Security.LeanPcs.uniformWord)

/-- **The honest proof** of `statement` from `witness` over the random permutation, with uniform coins. -/
def honestProof (statement : Statement) (witness : Witness) : Rpm.Comp (Option Proof) :=
  Spec.Membership.proveWith Rpm.queryPermutation uniformDraw statement witness

/-- **The honest frame**: the proof's transcript after the statement's resolved claim and `pcs_statement` of its
claims, and its openings. -/
def honestFrame (statement : Statement) (proof : Proof) : Rpm.Comp Frame.Attempt := do
  let pcsStatement ← Frame.idealPcsStatement (proof.openings.map Prod.fst)
  return ⟨Spec.Frame.proofFrame statement.resolvedClaim pcsStatement proof.transcript, proof.openings⟩

/-- **The calls a proof**, `2^33`: the bounds charge each proof, honest or simulated, and the setup's and the
verifier's calls, as that many calls of `π`, `π⁻¹`. -/
def proofCalls : Nat := 2 ^ 33

/-! ## Knowledge soundness -/

/-- **A straight-line extractor**: a witness from the statement, the frame's data and the queries of the setup and
the adversary (coins and calls) with their answers (`Security.Rpm.Log`), oldest first. It neither calls the permutation
nor
runs the adversary again; no running time is asked of it. -/
abbrev Extractor : Type := Statement → Bytes → Rpm.Log → Witness

/-- **The extractor finds a witness** for a frame: the frame names a resolved claim, and the extracted witness is in
the relation with its statement. -/
def Extracts (extractor : Extractor) (data : Bytes) (log : Rpm.Log) : Prop :=
  ∃ claim, Spec.Frame.resolvedClaim data = some claim ∧
    Relation (statementOf claim) (extractor (statementOf claim) data log)

/-- An adversary: given the index commitment, a frame and its openings, with coins, `π` and `π⁻¹`. -/
abbrev Adversary : Type := Spec.LeanPcs.Commitment → Rpm.Comp Frame.Attempt

/-- What the experiment outputs: the frame, the queries of the setup and the adversary, the verdict. -/
structure Outcome where
  attempt : Frame.Attempt
  log : Rpm.Log
  accepted : Bool

/-- **The knowledge-soundness experiment**: the setup, the adversary given the index commitment (its queries recorded),
then the frame checked (`accepts`). An index with no commitment makes the frame rejected. -/
def knowledgeSoundnessExperiment (adversary : Adversary) : Rpm.Comp Outcome := do
  let (index, setupLog) ← setup
  match index with
  | none => return ⟨default, setupLog, false⟩
  | some index =>
    let (attempt, log) ← Frame.recorded (adversary index)
    let accepted ← accepts index attempt
    return ⟨attempt, setupLog ++ log, accepted⟩

/-- **The adversary breaks knowledge soundness**: the frame is accepted and the extractor finds no witness. -/
def BreaksKnowledgeSoundness (extractor : Extractor) (outcome : Outcome) : Prop :=
  outcome.accepted = true ∧ ¬ Extracts extractor outcome.attempt.data outcome.log

/-- **The knowledge-soundness bound** at `Q` calls of `π`, `π⁻¹`: `2^-126` a call (the rounds' largest error times
`W`'s and `T`'s lists, `docs/membership.md` §4), charged on the adversary's calls and `2^33` more (the setup's and
the verifier's), the transcript's Keccak-256 collisions, and leanPCS's extraction of the three claims:
`(Q + 2^33) / 2^126 + (Q + 2^33)² / 2^255 + 3 · extractionBound (Q + 2^33)`. About `2^-62` at `Q = 2^64`: 126 bits as
`Q/ε`; `2^-93` at `Q = 0`; `≥ 1` from `Q ≈ 2^126`. -/
def ksBound (Q : Nat) : Rat :=
  ((Q : Rat) + proofCalls) / 2 ^ 126 + ((Q : Rat) + proofCalls) ^ 2 / 2 ^ 255 +
    3 * Security.LeanPcs.extractionBound (Q + proofCalls)

/-- **Knowledge soundness**, for the extractor `extractor`: an adversary of at most `Q` calls of `π`, `π⁻¹` on every
path, whatever the index commitment, makes a frame accepted from which the extractor finds no witness with
probability at most `ksBound Q`. -/
def KnowledgeSoundness (extractor : Extractor) : Prop :=
  ∀ (adversary : Adversary) (Q : Nat), (∀ index, (adversary index).QueryCostAtMost Rpm.permutationCallCost Q) →
    Rpm.Pr (Rpm.run (knowledgeSoundnessExperiment adversary)) (BreaksKnowledgeSoundness extractor) ≤ ksBound Q

/-! ## Completeness -/

/-- **A completeness choice**: a statement and a witness. -/
structure CompletenessChoice where
  statement : Statement
  witness : Witness
  deriving Inhabited

/-- **A well-formed statement**: its key names a PIOP contract with no `piop_key` (`Frame.EmptyKey`: a nonzero 20-byte
address, then 12 zero bytes; 32 bytes in all). The deployed contract rejects every other key (`verifyFrameAt`,
`Spec.Membership.Statement.wellFormed`), so the zero-knowledge statements are about these statements alone. -/
def WellFormed (statement : Statement) : Prop := Frame.EmptyKey statement.piop

/-- **In scope**: the witness is in the relation with the statement, and the statement's key names a PIOP contract
with no `piop_key`. -/
def CompletenessChoice.Valid (choice : CompletenessChoice) : Prop :=
  Relation choice.statement choice.witness ∧ Frame.EmptyKey choice.statement.piop

/-- A completeness adversary: given the index commitment, a choice, with coins, `π` and `π⁻¹`. -/
abbrev CompletenessAdversary : Type := Spec.LeanPcs.Commitment → Rpm.Comp CompletenessChoice

/-- **The completeness experiment**: the setup, the adversary's choice, the honest proof with uniform coins, then
its frame checked; rejected if no proof is made or the index has no commitment. -/
def completenessExperiment (adversary : CompletenessAdversary) : Rpm.Comp (CompletenessChoice × Bool) := do
  let (index, _) ← setup
  match index with
  | none => return (← adversary default, false)
  | some index =>
    let choice ← adversary index
    match ← honestProof choice.statement choice.witness with
    | none => return (choice, false)
    | some proof => return (choice, ← accepts index (← honestFrame choice.statement proof))

/-- **The completeness bound** at `Q` calls of the adversary: the honest run's degenerate challenges (`α`: `2^24 + 6`
values; `s`: the `5 · 2^23 + 12` roots of the reduction's denominators; the conic's `t = 1 + s`), each a fresh
Keccak-256 answer, `2^-166` a call of the game, and the transcript's capacity collisions and changed answers; and
leanPCS's completeness for the three openings; every call of the game charged, the adversary's and `2^33` more (the
setup's commitment, the honest prover's four commitments and three openings, about `2^31` each, its grinds nearly all
of it, and the frame check's):
`(Q + 2^33) / 2^160 + (Q + 2^33)² / 2^250 + 3 · Security.LeanPcs.completenessBound (Q + 2^33)`, about `2^-127` at `Q =
0`. -/
def completenessBound (Q : Nat) : Rat :=
  ((Q : Rat) + proofCalls) / 2 ^ 160 + ((Q : Rat) + proofCalls) ^ 2 / 2 ^ 250 +
    3 * Security.LeanPcs.completenessBound (Q + proofCalls)

/-- **Completeness**: an adversary of at most `Q` calls of `π`, `π⁻¹` chooses a statement and a witness; the choice
is in scope and yet the honest frame is rejected, or none is made, with probability at most `completenessBound Q`. -/
def Completeness : Prop :=
  ∀ (adversary : CompletenessAdversary) (Q : Nat),
    (∀ index, (adversary index).QueryCostAtMost Rpm.permutationCallCost Q) →
    Rpm.Pr (Rpm.run (completenessExperiment adversary)) (fun outcome ↦ outcome.1.Valid ∧ outcome.2 = false) ≤
      completenessBound Q

/-! ## The simulator -/

/-- **A simulator**, as leanPCS's (`Security.LeanPcs.Simulator`): its state, from `start`; how it answers a call of `π`
or
`π⁻¹`; and a proof of a statement, or none. Each step flips coins and updates the state. It is given the statement
alone, never a witness. In the ideal worlds it answers every call of `π`, `π⁻¹` of the distinguisher, so it may
program the permutation as it likes, as long as the distinguisher cannot tell. `fromProof s₀ s₁ s q`: in the state
`s`, it answers the call `q` from what the simulated proof that took its state from `s₀` to `s₁` programmed; only
simulation-extractability reads it. -/
structure Simulator where
  State : Type
  start : State
  answer : State → Rpm.PermutationQuery → Rpm.Coins (KeccakState × State)
  prove : State → Statement → Rpm.Coins (Option Proof × State)
  fromProof : State → State → State → Rpm.PermutationQuery → Bool

/-- The ideal worlds' queries: a coin flipped, a call of `π` or `π⁻¹` answered by the simulator. -/
def Simulator.handle (simulator : Simulator) : (q : Rpm.Query) → StateT simulator.State Rpm.Coins q.Answer
  | .coin n => StateT.lift (Rpm.coin n)
  | .permutation q => fun state ↦ simulator.answer state q

/-- A simulated proof of `statement`, on the simulator's state. -/
def Simulator.simulate (simulator : Simulator) (statement : Statement) :
    StateT simulator.State Rpm.Coins (Option Proof) :=
  fun state ↦ simulator.prove state statement

/-! ## Zero knowledge, one proof -/

/-- A distinguisher: from a proof (none if the prover made none) a bit, with coins, `π` and `π⁻¹`. -/
abbrev Distinguisher : Type := Option Proof → Rpm.Comp Bool

/-- **The real world**: the honest proof with uniform coins, then the distinguisher, over the random permutation. -/
def realWorld (statement : Statement) (witness : Witness) (distinguisher : Distinguisher) : Rpm.Comp Bool := do
  distinguisher (← honestProof statement witness)

/-- **The ideal world**: the simulator's proof of the statement, then the distinguisher, its calls of `π`, `π⁻¹`
answered by the simulator, one state throughout. -/
def idealWorld (simulator : Simulator) (statement : Statement) (distinguisher : Distinguisher) : Rpm.Coins Bool :=
  (do (distinguisher (← simulator.simulate statement)).interp simulator.handle).run' simulator.start

/-- **The zero-knowledge bound** at `Q` calls of the distinguisher: `2^-119` a call (the field's, through `λ`'s and
the masks' bad events, `docs/membership.md` §6.4) charged on its calls and the prover's `2^33`, the Merkle hybrid's
quadratic term, and `2^-123`: `(Q + 2^33) / 2^119 + (Q + 2^33)² / 2^195 + 2^-123`; `2^-86` at `Q = 0`, `2^-55` at
`Q = 2^64`, the quadratic term ahead from `Q ≈ 2^76`, `≥ 1` from `Q ≈ 2^97.5`. -/
def zkBound (Q : Nat) : Rat :=
  ((Q : Rat) + proofCalls) / 2 ^ 119 + ((Q : Rat) + proofCalls) ^ 2 / 2 ^ 195 + 1 / 2 ^ 123

/-- **Zero knowledge, one proof**, for the simulator `simulator`: for every well-formed statement and witness in the
relation and every distinguisher of at most `Q` calls of `π`, `π⁻¹` on every path, the probabilities of `true` in
the real world, against the lazily sampled permutation, and in the ideal world differ by at most `zkBound Q`. The
statement and the witness are fixed before the permutation; the distinguisher's calls follow the proof. -/
def ZeroKnowledge (simulator : Simulator) : Prop :=
  ∀ (statement : Statement) (witness : Witness), Relation statement witness → WellFormed statement →
    ∀ (distinguisher : Distinguisher) (Q : Nat),
      (∀ proof, (distinguisher proof).QueryCostAtMost Rpm.permutationCallCost Q) →
      Rpm.Pr (Rpm.run (realWorld statement witness distinguisher)) (· = true) -
          Rpm.Pr (idealWorld simulator statement distinguisher) (· = true) ≤ zkBound Q ∧
        Rpm.Pr (idealWorld simulator statement distinguisher) (· = true) -
          Rpm.Pr (Rpm.run (realWorld statement witness distinguisher)) (· = true) ≤ zkBound Q

/-! ## Zero knowledge with a pre-proof phase -/

/-- **A choice after a first phase**: a statement, a witness, and how to decide from the proof. -/
structure ZkChoice where
  statement : Statement
  witness : Witness
  distinguish : Option Proof → Rpm.Comp Bool

/-- A distinguisher with a first phase: calls of `π`, `π⁻¹`, then its choice. -/
abbrev PreDistinguisher : Type := Rpm.Comp ZkChoice

/-- **At most `N` calls of `π`, `π⁻¹` on every path**, before and after the proof together. -/
def PreDistinguisher.CallsAtMost (distinguisher : PreDistinguisher) (N : Nat) : Prop :=
  distinguisher.QueryCostWithin Rpm.permutationCallCost N fun choice rest ↦
    ∀ proof, (choice.distinguish proof).QueryCostAtMost Rpm.permutationCallCost rest

open Classical in
/-- **The real world with a first phase**: the distinguisher's choice; if its pair is in the relation and its
statement well-formed, the honest proof and its bit; `false` otherwise. -/
noncomputable def realWorldPre (distinguisher : PreDistinguisher) : Rpm.Comp Bool := do
  let choice ← distinguisher
  if Relation choice.statement choice.witness ∧ WellFormed choice.statement then
    choice.distinguish (← honestProof choice.statement choice.witness)
  else pure false

open Classical in
/-- **The ideal world with a first phase**: the distinguisher's choice, its calls answered by the simulator; if its
pair is in the relation and its statement well-formed, the simulator's proof of the statement and its bit; `false`
otherwise. One state throughout. -/
noncomputable def idealWorldPre (simulator : Simulator) (distinguisher : PreDistinguisher) : Rpm.Coins Bool :=
  (do
    let choice ← distinguisher.interp simulator.handle
    if Relation choice.statement choice.witness ∧ WellFormed choice.statement then
      (choice.distinguish (← simulator.simulate choice.statement)).interp simulator.handle
    else pure false).run' simulator.start

/-- **The bound with a first phase** at `N` calls in all: `zkBound`'s with `2^-109` for its constant. -/
def zkPreBound (N : Nat) : Rat :=
  ((N : Rat) + proofCalls) / 2 ^ 119 + ((N : Rat) + proofCalls) ^ 2 / 2 ^ 195 + 1 / 2 ^ 109

/-- **Zero knowledge with a pre-proof phase**, for the simulator `simulator`: a distinguisher that first calls `π`,
`π⁻¹`, then chooses the statement and the witness from their answers (a pair outside the relation, or a statement not
well-formed, gives `false` in both worlds), receives the proof and calls again, `N` calls in all, sees the real and
the ideal world differ by at most `zkPreBound N`. -/
def ZeroKnowledgePre (simulator : Simulator) : Prop :=
  ∀ (distinguisher : PreDistinguisher) (N : Nat), distinguisher.CallsAtMost N →
    Rpm.Pr (Rpm.run (realWorldPre distinguisher)) (· = true) -
        Rpm.Pr (idealWorldPre simulator distinguisher) (· = true) ≤ zkPreBound N ∧
      Rpm.Pr (idealWorldPre simulator distinguisher) (· = true) -
        Rpm.Pr (Rpm.run (realWorldPre distinguisher)) (· = true) ≤ zkPreBound N

/-! ## Zero knowledge for several proofs -/

/-- **A query of a distinguisher of several proofs**: a query of the model, or a proof of a statement from a
witness. -/
inductive MultiQuery where
  | model (q : Rpm.Query)
  | prove (statement : Statement) (witness : Witness)

/-- The answer to a query of several proofs: a proof is answered by a proof, or none. -/
@[reducible] def MultiQuery.Answer : MultiQuery → Type
  | .model q => q.Answer
  | .prove _ _ => Option Proof

/-- The calls of `π`, `π⁻¹` a query makes. -/
def MultiQuery.callCost : MultiQuery → Nat
  | .model q => Rpm.permutationCallCost q
  | .prove _ _ => 0

/-- The proofs a query asks for. -/
def MultiQuery.proofCost : MultiQuery → Nat
  | .model _ => 0
  | .prove _ _ => 1

/-- A distinguisher of several proofs: it interleaves calls of the model with requests for proofs, then a bit. -/
abbrev MultiDistinguisher : Type := Rpm.Free MultiQuery MultiQuery.Answer Bool

open Classical in
/-- The real world's answers: a proof request in the relation, of a well-formed statement, answered by the honest
prover with fresh coins, `none` otherwise. -/
noncomputable def realAnswer : (q : MultiQuery) → Rpm.Comp q.Answer
  | .model q => Rpm.Free.ask q
  | .prove statement witness =>
    if Relation statement witness ∧ WellFormed statement then honestProof statement witness else pure none

open Classical in
/-- The ideal world's answers: every call by the simulator, a proof request in the relation, of a well-formed
statement, by the simulator's proof of the statement, `none` otherwise, all on one state. -/
noncomputable def idealAnswer (simulator : Simulator) : (q : MultiQuery) → StateT simulator.State Rpm.Coins q.Answer
  | .model q => simulator.handle q
  | .prove statement witness =>
    if Relation statement witness ∧ WellFormed statement then simulator.simulate statement else pure none

/-- **The bound for `k` proofs** at `Q` calls of the distinguisher: `k` times the pre-proof bound at
`N = 2 Q + k · 2^33` calls, with `2^-108` for its constant, and `(Q + k · 2^33)² / 2^508` for the game's calls,
the distinguisher's and the proofs': the simulator answers them by an indifferentiability simulator, which only
approximates the permutation. About `k (k + 1) · 2^-86` at `Q = 0` (`2^-85` for one proof), `k · 2^-54` at
`Q = 2^64`. -/
def zkMultiBound (k Q : Nat) : Rat :=
  let N : Rat := 2 * (Q : Rat) + (k : Rat) * proofCalls
  (k : Rat) * ((N + proofCalls) / 2 ^ 119 + (N + proofCalls) ^ 2 / 2 ^ 195 + 1 / 2 ^ 108) +
    ((Q : Rat) + (k : Rat) * proofCalls) ^ 2 / 2 ^ 508

/-- **Zero knowledge for several proofs**, for the simulator `simulator`: a distinguisher that interleaves at most `Q`
calls of `π`, `π⁻¹` with at most `k` requests for proofs of statements and witnesses of its choice (answered `none`
unless in the relation and well-formed) sees the real
world (the honest prover, fresh coins each time, over the random permutation) and the ideal world (the simulator
answering every call and proving the statements, one state throughout) differ by at most `zkMultiBound k Q`. -/
def ZeroKnowledgeMulti (simulator : Simulator) : Prop :=
  ∀ (distinguisher : MultiDistinguisher) (k Q : Nat),
    distinguisher.QueryCostAtMost MultiQuery.callCost Q → distinguisher.QueryCostAtMost MultiQuery.proofCost k →
    let real := Rpm.Pr (Rpm.run (distinguisher.interp realAnswer)) (· = true)
    let ideal := Rpm.Pr ((distinguisher.interp (idealAnswer simulator)).run' simulator.start) (· = true)
    real - ideal ≤ zkMultiBound k Q ∧ ideal - real ≤ zkMultiBound k Q

/-! ## Simulation-extractability -/

/-- **A statement simulation-extractability simulates**: well-formed, with a 32-byte `y` and `root`, as the Rust's
types hold it (`Spec.Membership.Statement.wellFormed`; `Relation` forces both lengths). -/
def Simulable (statement : Statement) : Prop :=
  WellFormed statement ∧ statement.y.length = 32 ∧ statement.root.length = 32

/-- **A query of a simulation-extractability adversary**: a query of the model, or a simulated proof of a
statement of its choice (no witness; answered `none` unless the statement is `Simulable`). -/
inductive SeQuery where
  | model (q : Rpm.Query)
  | simulate (statement : Statement)

/-- The answer to such a query. -/
@[reducible] def SeQuery.Answer : SeQuery → Type
  | .model q => q.Answer
  | .simulate _ => Option Proof

/-- The calls of `π`, `π⁻¹` a query makes. -/
def SeQuery.callCost : SeQuery → Nat
  | .model q => Rpm.permutationCallCost q
  | .simulate _ => 0

/-- The simulated proofs a query asks for. -/
def SeQuery.proofCost : SeQuery → Nat
  | .model _ => 0
  | .simulate _ => 1

/-- An adversary: given the index commitment, it interleaves calls of the model and requests for simulated proofs,
then outputs a frame and its openings. -/
abbrev SeAdversary : Type := Spec.LeanPcs.Commitment → Rpm.Free SeQuery SeQuery.Answer Frame.Attempt

/-- **The experiment's state**: the simulator's; its states before and after each simulated proof; every query of the
model asked outside the simulator (the setup's, the adversary's, the verifier's) with its answer, oldest first, but
those answered from what a simulated proof programmed; and whether one of the verifier's was answered so. -/
structure SeState (simulator : Simulator) where
  sim : simulator.State
  proofs : List (simulator.State × simulator.State)
  log : Rpm.Log
  touched : Bool

/-- **A query answered from what a simulated proof programmed**, in the experiment's state: a call of `π` or `π⁻¹`
that the simulator answers from one of its proofs' programming (`Simulator.fromProof`); never a coin. -/
def SeState.fromProofs {simulator : Simulator} (s : SeState simulator) : Rpm.Query → Bool
  | .coin _ => false
  | .permutation q => s.proofs.any fun p ↦ simulator.fromProof p.1 p.2 s.sim q

/-- A query of the model answered as in the ideal world (a coin, or the simulator's answer): recorded, or, if
answered from a simulated proof's programming, not recorded and the state marked touched. -/
def seModel (simulator : Simulator) (q : Rpm.Query) : StateT (SeState simulator) Rpm.Coins q.Answer :=
  fun s ↦ (fun r ↦ (r.1, if s.fromProofs q then { s with sim := r.2, touched := true }
    else { s with sim := r.2, log := s.log ++ [⟨q, r.1⟩] })) <$> simulator.handle q s.sim

open Classical in
/-- The adversary's queries: a query of the model by `seModel`; a request of a `Simulable` statement by the
simulator's proof, the states before and after it kept; a request of another statement answered `none`. -/
noncomputable def seAnswer (simulator : Simulator) : (q : SeQuery) → StateT (SeState simulator) Rpm.Coins q.Answer
  | .model q => seModel simulator q
  | .simulate statement => fun s ↦
    if Simulable statement then
      (fun r ↦ (r.1, { s with sim := r.2, proofs := s.proofs ++ [(s.sim, r.2)] })) <$> simulator.prove s.sim statement
    else pure (none, s)

/-- What the experiment outputs: the frame, the verdict, whether one of the verifier's calls was answered from a
simulated proof's programming, and the queries recorded before the frame is checked (`SeState.log`: the setup's and
the adversary's). -/
structure SeOutcome where
  attempt : Frame.Attempt
  accepted : Bool
  touched : Bool
  log : Rpm.Log

/-- **The simulation-extractability experiment**, every call answered by the simulator from its first state: the
setup, the adversary given the index commitment (its requests answered by the simulator's proofs), the recorded
queries taken (as knowledge soundness's extractor takes them, before the check), then its frame checked, whether a
call of the check is answered from a simulated proof's programming observed. -/
noncomputable def seExperiment (simulator : Simulator) (adversary : SeAdversary) : Rpm.Coins SeOutcome :=
  (do
    let (index, _) ← setup.interp (seModel simulator)
    match index with
    | none => return SeOutcome.mk default false false []
    | some index =>
      let attempt ← (adversary index).interp (seAnswer simulator)
      let log := (← get).log
      modify fun (s : SeState simulator) ↦ { s with touched := false }
      let accepted ← (accepts index attempt).interp (seModel simulator)
      let s ← get
      return SeOutcome.mk attempt accepted s.touched log).run' (SeState.mk simulator.start [] [] false)

/-- **The adversary wins**: its frame is accepted, no call of its check is answered from what a simulated proof
programmed, and the extractor finds no witness from the recorded queries. A simulated proof, or a frame built on one,
is checked through its proof's programming, so it does not win; no freshness is asked. -/
def BreaksSimExtractability (extractor : Extractor) (outcome : SeOutcome) : Prop :=
  outcome.accepted = true ∧ outcome.touched = false ∧ ¬ Extracts extractor outcome.attempt.data outcome.log

/-- **The simulation-extractability bound** at `Q` calls and `k` simulated proofs: knowledge soundness's with each
simulated proof charged as the prover's calls, and `(Q + k · 2^33 + 2^33)² / 2^508` for the game's calls answered by
the simulator, which only approximates the permutation. -/
def seBound (k Q : Nat) : Rat :=
  ksBound (Q + k * proofCalls) + ((Q : Rat) + (k : Rat) * proofCalls + proofCalls) ^ 2 / 2 ^ 508

/-- **Simulation-extractability**, for the extractor `extractor` and the simulator `simulator`: an adversary of at
most `Q` calls of `π`, `π⁻¹` and `k` requests for simulated proofs of statements of its choice (`Simulable`), every
call answered by the simulator, wins (`BreaksSimExtractability`: an accepted frame whose check reads nothing a
simulated proof programmed, from which the extractor finds no witness) with probability at most `seBound k Q`. -/
def SimExtractable (extractor : Extractor) (simulator : Simulator) : Prop :=
  ∀ (adversary : SeAdversary) (k Q : Nat),
    (∀ index, (adversary index).QueryCostAtMost SeQuery.callCost Q) →
    (∀ index, (adversary index).QueryCostAtMost SeQuery.proofCost k) →
    Rpm.Pr (seExperiment simulator adversary) (BreaksSimExtractability extractor) ≤ seBound k Q

end Security.Membership

end
