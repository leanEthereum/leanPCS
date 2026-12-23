module

public import Security.Frame
public import Spec.Membership.Oracle

/-!
# Membership v5d's security statements

In the random-permutation model (`Probability.lean`), for the deployed membership proof (`Spec.Membership`): its PIOP
contract run in a proof frame (`Security.Frame`), the index committed by leanPCS over the permutation (`setup`), every
Keccak-256 (the transcript, `h40`) and SHAKE256-320 (leanPCS's trees) call a call of the permutation.

* **Knowledge soundness** (`KnowledgeSoundness`): a straight-line extractor reads the statement, the frame and the
  calls the setup and the adversary made, and finds a witness whenever the frame is accepted; bound `ksBound Q`, about
  `Q · 2^-126`, 126 bits as `Q/ε`.
* **Completeness** (`Completeness`): the honest prover's frame is accepted; bound `completenessBound Q`.
* **Zero knowledge** in the programmable random-permutation model (`ProgState`, `handle`): one proof
  (`ZeroKnowledge`), with a phase of calls before the statement is chosen (`ZeroKnowledgePre`), for several proofs
  under one permutation (`ZeroKnowledgeMulti`); bound about `2^-86 + Q · 2^-119`.
* **Simulation-extractability** (`SimExtractable`): knowledge soundness while the adversary asks for simulated proofs
  of statements of its choice, the challenge frame verified without programmed edges.

The honest prover's coins are uniform words (`uniformDraw`): the deployed prover draws them from ChaCha12 under a
Keccak-256 key (`Spec.Chacha`), so the deployed prover's zero knowledge rests on ChaCha12's pseudorandomness too.
-/

@[expose] public section

namespace Security.Membership

open Spec LeanVM.Parameters LeanVM.Semantics
open Spec.Membership (Statement Witness Relation Proof)

/-! ## The deployed membership proof in the model -/

/-- **The setup**: the index committed by leanPCS over the random permutation, and the calls it made. -/
def setup : Rpm.Comp (Option LeanPcs.Commitment × Rpm.Log) :=
  Frame.honestCommitment Spec.Membership.indexShape Spec.Membership.indexWords

/-- **The PIOP contract in the model**, at the index commitment `index`: the verifier over the random permutation
(`Spec.Membership.verifyFrameWith`), returning `pcs_statement` of its three claims, computed over the permutation. -/
def piop (index : LeanPcs.Commitment) (input : Bytes) : Rpm.Comp (Option Bytes) := do
  match ← Spec.Membership.verifyFrameWith Rpm.queryPermutation index input with
  | none => pure none
  | some claims => some <$> Frame.idealPcsStatement claims

/-- **A membership frame accepted**: `Frame.frameAccepts` with membership's PIOP contract at `index`. -/
def accepts (index : LeanPcs.Commitment) (attempt : Frame.Attempt) : Rpm.Comp Bool :=
  Frame.frameAccepts (piop index) Frame.idealPcsStatement attempt.data attempt.openings

/-- **The statement a frame names**: `msg = y ‖ root`, the key the PIOP contract's address and its `piop_key`. -/
def statementOf (claim : Spec.Frame.ResolvedClaim) : Statement :=
  ⟨claim.msg.take 32, claim.msg.drop 32, claim.key⟩

/-- **The honest prover's coins**: `count` uniform words of `K` for every stream it draws. -/
def uniformDraw (_stream : UInt64) (count : Nat) : Rpm.Comp (List K) :=
  Rpm.liftCoins (LeanPcs.draws count LeanPcs.uniformWord)

/-- **The honest proof** of `statement` from `witness` over the random permutation, with uniform coins. -/
def honestProof (statement : Statement) (witness : Witness) : Rpm.Comp (Option Proof) :=
  Spec.Membership.proveWith Rpm.queryPermutation uniformDraw statement witness

/-- **The honest frame**: the proof's transcript after the statement's resolved claim and `pcs_statement` of its
claims, and its openings. -/
def honestFrame (statement : Statement) (proof : Proof) : Rpm.Comp Frame.Attempt := do
  let pcsStatement ← Frame.idealPcsStatement (proof.openings.map Prod.fst)
  return ⟨Spec.Frame.proofFrame statement.resolvedClaim pcsStatement proof.transcript, proof.openings⟩

/-! ## Knowledge soundness -/

/-- **A straight-line extractor**: a witness from the statement, the frame's data and the calls of the setup and the
adversary with their answers (`Rpm.Log`), oldest first. It neither calls the permutation nor runs the adversary
again. -/
abbrev Extractor : Type := Statement → Bytes → Rpm.Log → Witness

/-- **The extractor finds a witness** for a frame: the frame names a resolved claim, and the extracted witness is in
the relation with its statement. -/
def Extracts (extractor : Extractor) (data : Bytes) (log : Rpm.Log) : Prop :=
  ∃ claim, Spec.Frame.resolvedClaim data = some claim ∧
    Relation (statementOf claim) (extractor (statementOf claim) data log)

/-- An adversary: given the index commitment, a frame and its openings, with coins, `π` and `π⁻¹`. -/
abbrev Adversary : Type := LeanPcs.Commitment → Rpm.Comp Frame.Attempt

/-- What the experiment outputs: the frame, the calls of the setup and the adversary, the verdict. -/
structure Outcome where
  attempt : Frame.Attempt
  log : Rpm.Log
  accepted : Bool

/-- **The knowledge-soundness experiment**: the setup, the adversary given the index commitment (its calls recorded),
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
`W`'s and `T`'s lists, `docs/night/mgas.md` §2.1), charged on the adversary's calls and `2^33` more (the setup's and
the verifier's), the transcript's Keccak-256 collisions, and leanPCS's extraction of the three claims:
`(Q + 2^33) / 2^126 + (Q + 2^33)² / 2^255 + 3 · extractionBound (Q + 2^33)`. About `2^-62` at `Q = 2^64`: 126 bits as
`Q/ε`. -/
def ksBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 33) / 2 ^ 126 + ((Q : Rat) + 2 ^ 33) ^ 2 / 2 ^ 255 + 3 * LeanPcs.extractionBound (Q + 2 ^ 33)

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

/-- **In scope**: the witness is in the relation with the statement, and the statement's key names a PIOP contract
with no `piop_key`. -/
def CompletenessChoice.Valid (choice : CompletenessChoice) : Prop :=
  Relation choice.statement choice.witness ∧ Frame.EmptyKey choice.statement.piop

/-- A completeness adversary: given the index commitment, a choice, with coins, `π` and `π⁻¹`. -/
abbrev CompletenessAdversary : Type := LeanPcs.Commitment → Rpm.Comp CompletenessChoice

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

/-- **The completeness bound** at `Q` calls of the adversary: `2^-143` for the honest run's degenerate challenges (the
conic's third query among them), once and again for each call the adversary may grind its choice with, and leanPCS's
completeness for the three openings, the prover's `2^33` calls added to the adversary's:
`(Q + 1) / 2^143 + 3 · LeanPcs.completenessBound (Q + 2^33)`. -/
def completenessBound (Q : Nat) : Rat :=
  ((Q : Rat) + 1) / 2 ^ 143 + 3 * LeanPcs.completenessBound (Q + 2 ^ 33)

/-- **Completeness**: an adversary of at most `Q` calls of `π`, `π⁻¹` chooses a statement and a witness; the choice
is in scope and yet the honest frame is rejected, or none is made, with probability at most `completenessBound Q`. -/
def Completeness : Prop :=
  ∀ (adversary : CompletenessAdversary) (Q : Nat),
    (∀ index, (adversary index).QueryCostAtMost Rpm.permutationCallCost Q) →
    Rpm.Pr (Rpm.run (completenessExperiment adversary)) (fun outcome ↦ outcome.1.Valid ∧ outcome.2 = false) ≤
      completenessBound Q

/-! ## The programmable random-permutation model -/

/-- **The state of the programmable permutation**: the permutation's own edges (newest first), the programmed edges
behind them, every call answered by the own edges or freshly (not by a programmed edge) with its answer, oldest first,
and the number of calls a programmed edge answered. -/
structure ProgState where
  own : Rpm.Edges := []
  programmed : Rpm.Edges := []
  log : Rpm.Log := []
  programmedHits : Nat := 0

/-- **A call of the programmable permutation**: answered by an own edge; else by a programmed edge (counted in
`programmedHits`, not recorded); else by a uniform state outside the ranges (for `π⁻¹`, the domains) of both, recorded
as an own edge. With no programmed edge it is the lazily sampled permutation (`Rpm.lazyPermutation`). -/
noncomputable def progPermutation : Rpm.PermutationQuery → StateT ProgState Rpm.Coins KeccakState
  | .forward x => fun s ↦
    match s.own.lookup x with
    | some y => pure (y, { s with log := s.log ++ [⟨.permutation (.forward x), y⟩] })
    | none =>
      match s.programmed.lookup x with
      | some y => pure (y, { s with programmedHits := s.programmedHits + 1 })
      | none =>
        (fun y ↦ (y, { s with own := (x, y) :: s.own, log := s.log ++ [⟨.permutation (.forward x), y⟩] })) <$>
          Rpm.freshState ((s.own ++ s.programmed).map Prod.snd)
  | .inverse y => fun s ↦
    match (s.own.map Prod.swap).lookup y with
    | some x => pure (x, { s with log := s.log ++ [⟨.permutation (.inverse y), x⟩] })
    | none =>
      match (s.programmed.map Prod.swap).lookup y with
      | some x => pure (x, { s with programmedHits := s.programmedHits + 1 })
      | none =>
        (fun x ↦ (x, { s with own := (x, y) :: s.own, log := s.log ++ [⟨.permutation (.inverse y), x⟩] })) <$>
          Rpm.freshState ((s.own ++ s.programmed).map Prod.fst)

/-- The model's queries in the programmable model: a coin flipped, a call of the programmable permutation. -/
noncomputable def handle : (q : Rpm.Query) → StateT ProgState Rpm.Coins q.Answer
  | .coin n => StateT.lift (Rpm.coin n)
  | .permutation q => progPermutation q

/-- **A simulator's query**: a query of the model (answered in the programmable model), or edges to program behind
the permutation's own. -/
inductive SimQuery where
  | model (q : Rpm.Query)
  | program (edges : Rpm.Edges)

/-- The answer to a simulator's query. -/
@[reducible] def SimQuery.Answer : SimQuery → Type
  | .model q => q.Answer
  | .program _ => Unit

/-- A simulator's query's cost: a call of the permutation one, an edge programmed one, a coin nothing. -/
def SimQuery.cost : SimQuery → Nat
  | .model q => Rpm.permutationCallCost q
  | .program edges => edges.length

/-- A simulator's query answered in the programmable model. -/
noncomputable def simHandle : (q : SimQuery) → StateT ProgState Rpm.Coins q.Answer
  | .model q => handle q
  | .program edges => fun s ↦ pure ((), { s with programmed := edges ++ s.programmed })

/-- **A simulator**: from a statement alone, a proof (or none), with coins, calls of the programmable permutation and
edges programmed. It never sees a witness. -/
abbrev Simulator : Type := Statement → Rpm.Free SimQuery SimQuery.Answer (Option Proof)

/-- A simulator's budget a proof: `2^33` calls of the permutation and edges programmed. -/
def simulatorBudget : Nat := 2 ^ 33

/-- **The simulator keeps to its budget**: on every statement and every path, its calls and programmed edges number
at most `simulatorBudget`. -/
def Simulator.WithinBudget (simulator : Simulator) : Prop :=
  ∀ statement, (simulator statement).QueryCostAtMost SimQuery.cost simulatorBudget

/-- A simulated proof in the programmable model. -/
noncomputable def simulate (simulator : Simulator) (statement : Statement) :
    StateT ProgState Rpm.Coins (Option Proof) :=
  (simulator statement).interp simHandle

/-! ## Zero knowledge, one proof -/

/-- A distinguisher: from a proof (none if the prover made none) a bit, with coins, `π` and `π⁻¹`. -/
abbrev Distinguisher : Type := Option Proof → Rpm.Comp Bool

/-- **The real world**: the honest proof with uniform coins, then the distinguisher, over the random permutation. -/
def realWorld (statement : Statement) (witness : Witness) (distinguisher : Distinguisher) : Rpm.Comp Bool := do
  distinguisher (← honestProof statement witness)

/-- **The ideal world**: the simulator's proof, then the distinguisher, every call answered by the programmable
permutation, from no edge. -/
noncomputable def idealWorld (simulator : Simulator) (statement : Statement) (distinguisher : Distinguisher) :
    Rpm.Coins Bool :=
  (do (distinguisher (← simulate simulator statement)).interp handle).run' {}

/-- **The zero-knowledge bound** at `Q` calls of the distinguisher: `2^-119` a call (the field's, through `λ`'s and
the masks' bad events, `docs/night/mmask.md` §3) charged on its calls and the prover's `2^33`, the Merkle hybrid's
quadratic term, and `2^-123`: `(Q + 2^33) / 2^119 + (Q + 2^33)² / 2^195 + 2^-123`; about `2^-86` at `Q = 0`. -/
def zkBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 33) / 2 ^ 119 + ((Q : Rat) + 2 ^ 33) ^ 2 / 2 ^ 195 + 1 / 2 ^ 123

/-- **Zero knowledge, one proof**, for the simulator `simulator`: it keeps to its budget, and for every statement and
witness in the relation and every distinguisher of at most `Q` calls of `π`, `π⁻¹`, the probabilities of `true` in
the real and the ideal world differ by at most `zkBound Q`. The statement and the witness are fixed before the
permutation; the distinguisher's calls follow the proof. -/
def ZeroKnowledge (simulator : Simulator) : Prop :=
  simulator.WithinBudget ∧
    ∀ (statement : Statement) (witness : Witness), Relation statement witness →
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
/-- **The real world with a first phase**: the distinguisher's choice; if its pair is in the relation, the honest
proof and its bit; `false` otherwise. -/
noncomputable def realWorldPre (distinguisher : PreDistinguisher) : Rpm.Comp Bool := do
  let choice ← distinguisher
  if Relation choice.statement choice.witness then
    choice.distinguish (← honestProof choice.statement choice.witness)
  else pure false

open Classical in
/-- **The ideal world with a first phase**: the distinguisher's choice, its calls answered by the programmable
permutation; if its pair is in the relation, the simulator's proof of the statement and its bit; `false` otherwise. -/
noncomputable def idealWorldPre (simulator : Simulator) (distinguisher : PreDistinguisher) : Rpm.Coins Bool :=
  (do
    let choice ← distinguisher.interp handle
    if Relation choice.statement choice.witness then
      (choice.distinguish (← simulate simulator choice.statement)).interp handle
    else pure false).run' {}

/-- **The bound with a first phase** at `N` calls in all: `zkBound`'s with `2^-109` for its constant. -/
def zkPreBound (N : Nat) : Rat :=
  ((N : Rat) + 2 ^ 33) / 2 ^ 119 + ((N : Rat) + 2 ^ 33) ^ 2 / 2 ^ 195 + 1 / 2 ^ 109

/-- **Zero knowledge with a pre-proof phase**: the simulator keeps to its budget, and a distinguisher that first
calls `π`, `π⁻¹`, then chooses the statement and the witness from their answers, receives the proof and calls again,
`N` calls in all, sees the real and the ideal world differ by at most `zkPreBound N`. -/
def ZeroKnowledgePre (simulator : Simulator) : Prop :=
  simulator.WithinBudget ∧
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
/-- The real world's answers: a proof request in the relation answered by the honest prover with fresh coins,
`none` outside it. -/
noncomputable def realAnswer : (q : MultiQuery) → Rpm.Comp q.Answer
  | .model q => Rpm.Free.ask q
  | .prove statement witness =>
    if Relation statement witness then honestProof statement witness else pure none

open Classical in
/-- The ideal world's answers: every call by the programmable permutation, a proof request in the relation by the
simulator on the statement, all from one state. -/
noncomputable def idealAnswer (simulator : Simulator) : (q : MultiQuery) → StateT ProgState Rpm.Coins q.Answer
  | .model q => handle q
  | .prove statement witness =>
    if Relation statement witness then simulate simulator statement else pure none

/-- **The bound for `k` proofs** at `Q` calls of the distinguisher: `k` times the pre-proof bound at
`N = 2 Q + k · 2^33` calls, with `2^-108` for its constant. -/
def zkMultiBound (k Q : Nat) : Rat :=
  let N : Rat := 2 * (Q : Rat) + (k : Rat) * 2 ^ 33
  (k : Rat) * ((N + 2 ^ 33) / 2 ^ 119 + (N + 2 ^ 33) ^ 2 / 2 ^ 195 + 1 / 2 ^ 108)

/-- **Zero knowledge for several proofs under one permutation**: the simulator keeps to its budget, and a
distinguisher that interleaves at most `Q` calls of `π`, `π⁻¹` with at most `k` requests for proofs of statements and
witnesses of its choice sees the real world (the honest prover, fresh coins each time) and the ideal world (the
simulator on the statements, one programmable permutation throughout) differ by at most `zkMultiBound k Q`. -/
def ZeroKnowledgeMulti (simulator : Simulator) : Prop :=
  simulator.WithinBudget ∧
    ∀ (distinguisher : MultiDistinguisher) (k Q : Nat),
      distinguisher.QueryCostAtMost MultiQuery.callCost Q → distinguisher.QueryCostAtMost MultiQuery.proofCost k →
      let real := Rpm.Pr (Rpm.run (distinguisher.interp realAnswer)) (· = true)
      let ideal := Rpm.Pr ((distinguisher.interp (idealAnswer simulator)).run' {}) (· = true)
      real - ideal ≤ zkMultiBound k Q ∧ ideal - real ≤ zkMultiBound k Q

/-! ## Simulation-extractability -/

/-- **A query of a simulation-extractability adversary**: a query of the model, or a simulated proof of a
statement of its choice (any statement, no witness). -/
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
abbrev SeAdversary : Type := LeanPcs.Commitment → Rpm.Free SeQuery SeQuery.Answer Frame.Attempt

/-- The adversary's queries in the programmable model, the simulator answering its requests. -/
noncomputable def seAnswer (simulator : Simulator) : (q : SeQuery) → StateT ProgState Rpm.Coins q.Answer
  | .model q => handle q
  | .simulate statement => simulate simulator statement

/-- What the experiment outputs: the frame, the verdict, whether a programmed edge answered one of the verifier's
calls, and every call no programmed edge answered (the setup's, the adversary's, the simulator's, the verifier's),
oldest first. -/
structure SeOutcome where
  attempt : Frame.Attempt
  accepted : Bool
  verifierProgrammed : Bool
  log : Rpm.Log

/-- **The simulation-extractability experiment**, in the programmable model from no edge: the setup, the adversary
given the index commitment (its requests answered by the simulator), then its frame checked. -/
noncomputable def seExperiment (simulator : Simulator) (adversary : SeAdversary) : Rpm.Coins SeOutcome :=
  (do
    let (index, _) ← setup.interp handle
    match index with
    | none => return SeOutcome.mk default false false []
    | some index =>
      let attempt ← (adversary index).interp (seAnswer simulator)
      let before ← ProgState.programmedHits <$> get
      let accepted ← (accepts index attempt).interp handle
      let after ← get
      return SeOutcome.mk attempt accepted (after.programmedHits != before) after.log).run' {}

/-- **The adversary wins**: its frame is accepted, no programmed edge answered a call of the verifier, and the
extractor finds no witness from the calls no programmed edge answered. -/
def BreaksSimExtractability (extractor : Extractor) (outcome : SeOutcome) : Prop :=
  outcome.accepted = true ∧ outcome.verifierProgrammed = false ∧
    ¬ Extracts extractor outcome.attempt.data outcome.log

/-- **The simulation-extractability bound** at `Q` calls and `k` simulated proofs: knowledge soundness's at the
calls the experiment makes outside the verifier, `ksBound (Q + k · simulatorBudget)`. -/
def seBound (k Q : Nat) : Rat := ksBound (Q + k * simulatorBudget)

/-- **Simulation-extractability**, the challenge frame verified without programmed edges: the simulator keeps to its
budget, and an adversary of at most `Q` calls of `π`, `π⁻¹` and `k` requests for simulated proofs of statements of its
choice wins (`BreaksSimExtractability`) with probability at most `seBound k Q`. No freshness is asked of its frame. -/
def SimExtractable (extractor : Extractor) (simulator : Simulator) : Prop :=
  simulator.WithinBudget ∧
    ∀ (adversary : SeAdversary) (k Q : Nat),
      (∀ index, (adversary index).QueryCostAtMost SeQuery.callCost Q) →
      (∀ index, (adversary index).QueryCostAtMost SeQuery.proofCost k) →
      Rpm.Pr (seExperiment simulator adversary) (BreaksSimExtractability extractor) ≤ seBound k Q

end Security.Membership

end
