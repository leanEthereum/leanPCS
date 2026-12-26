module

public import Membership.Soundness.Trace
public import Membership.F1.Cantor
public import Membership.Statement
public import LeanPcs.Common.FieldLaws

/-!
# Knowledge soundness: the extractor, the events, what the PCS layer must bound

On the traced experiment (`Trace.lean`), an accepted frame has a **view** (`TraceOutcome.view`): the index commitment,
the PIOP's input and the frame's statement, what the check read, and the commitments and claims the PIOP computed at
the challenges read. The extractor (`extractor`) reads `W`'s commitment off the frame, extracts its words from the
calls of the setup and the adversary with leanPCS's straight-line extractor, and decodes a witness from them.

Three events bound everything (`Needs`, what the PCS layer `PcsUse` proves):

* `FrameMismatch`: the frame is accepted with openings of other claims than the PIOP's (`h40` collides);
* `PcsBreak`: it is accepted with the PIOP's claims, and they do not hold of the words extracted at `W`, `T` (and of
  the index's committed words);
* `ChainHit bad₁ bad₂ bad₃t bad₃r`: it is accepted and a challenge falls in its bad set, the bad sets read the words
  extracted at the commitments the transcript absorbed before the challenge (`α` after `W`, `s` after `T`, `t` and `r`
  after the revealed values), of at most `badAlpha`, `badS`, `badT` and `badR` elements.
-/

@[expose] public section

open Security

namespace Membership.Soundness

open Spec Spec.Membership Spec.Field
open Security.Membership (Outcome proofCalls)
open Membership.Claims (Holds)

/-! ## Shapes -/

/-- `W`'s shape: `2^26` words at leanPCS's rate. -/
def shapeW : Spec.LeanPcs.Shape := ⟨logRows + 4, Spec.Frame.logInvRate⟩

/-- `T`'s shape: `2^28` words. -/
def shapeT : Spec.LeanPcs.Shape := ⟨logRows + 6, Spec.Frame.logInvRate⟩

/-! ## The view of a traced outcome -/

/-- **What the verifier saw** of a traced outcome. -/
structure View where
  index : Spec.LeanPcs.Commitment
  input : Bytes
  statement : Bytes
  reads : FrameReads
  commitments : Commitments
  claims : Claims

/-- The view, where every part of it exists. -/
def TraceOutcome.view (o : TraceOutcome) : Option View :=
  match o.index, Spec.Frame.piopInput o.attempt.data, Spec.Frame.statement o.attempt.data, o.reads with
  | some index, some input, some statement, some reads =>
    (claimsOfInput index input reads.chals).map fun p ↦ ⟨index, input, statement, reads, p.1, p.2⟩
  | _, _, _, _ => none

/-- The PIOP's claims' bytes, in a view. -/
def View.claimBytes (v : View) : List Bytes := v.claims.pcsClaims v.index v.commitments

/-- The PIOP's statement and stream, in a view. -/
def View.parsed (v : View) : Statement × List E := parseInput v.input

/-- **An accepted traced outcome has a view**, with the PIOP's input and statement the frame's and the challenges'
claims the PIOP's. -/
theorem view_of_accepted {o : TraceOutcome} (h : o.accepted = true) :
    ∃ v, o.view = some v ∧ o.index = some v.index ∧ Spec.Frame.piopInput o.attempt.data = some v.input ∧
      Spec.Frame.statement o.attempt.data = some v.statement ∧ o.reads = some v.reads ∧
      claimsOfInput v.index v.input v.reads.chals = some (v.commitments, v.claims) ∧
      v.reads.returned = v.statement := by
  unfold TraceOutcome.accepted at h
  rcases hi : o.index with _ | index
  · rw [hi] at h; exact absurd h Bool.false_ne_true
  rw [hi] at h
  rcases hr : o.reads with _ | reads
  · rw [hr] at h; exact absurd h (by simp [verdict])
  rw [hr] at h
  unfold verdict at h
  rcases hin : Spec.Frame.piopInput o.attempt.data with _ | input
  · rw [hin] at h; exact absurd h Bool.false_ne_true
  rcases hst : Spec.Frame.statement o.attempt.data with _ | statement
  · rw [hin, hst] at h; exact absurd h Bool.false_ne_true
  rw [hin, hst] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hsome, hret⟩, -⟩ := h
  rcases hc : claimsOfInput index input reads.chals with _ | ⟨cm, cl⟩
  · simp [claimBytesOf, hc] at hsome
  refine ⟨⟨index, input, statement, reads, cm, cl⟩, ?_, rfl, rfl, rfl, rfl, hc, hret⟩
  simp [TraceOutcome.view, hi, hin, hst, hr, hc]

/-- **The openings' claims and their statement**: an accepted traced outcome's frame statement is the
`pcs_statement` of its openings' claims, and its openings number one to sixteen. -/
theorem checked_of_accepted {o : TraceOutcome} (h : o.accepted = true) {v : View} (hv : o.view = some v) :
    ∃ verdicts computed, v.reads.checked = some (verdicts, computed) ∧ computed = v.statement ∧
      1 ≤ (o.attempt.openings.map Prod.fst).length ∧ verdicts.all id = true := by
  obtain ⟨v', hv', hi, hin, hst, hr, -, -⟩ := view_of_accepted h
  rw [hv] at hv'
  cases hv'
  unfold TraceOutcome.accepted at h
  rw [hi, hr] at h
  unfold verdict at h
  rw [hin, hst] at h
  rcases hch : v.reads.checked with _ | ⟨verdicts, computed⟩
  · simp [hch] at h
  · simp only [hch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨verdicts, computed, rfl, by tauto, by tauto, by tauto⟩

/-! ## The extractor -/

/-- **`W`'s commitment a frame names**: its root's two scalars and its out-of-domain answer, the PIOP's input's first
three scalars. -/
def witnessCommitment (data : Bytes) : Option Spec.LeanPcs.Commitment :=
  match Spec.Frame.piopInput data with
  | some input =>
    match (parseInput input).2 with
    | w0 :: w1 :: wOod :: _ => (halvesRoot (w0, w1)).map fun root ↦ ⟨Spec.LeanPcs.digestOfBytes root, wOod⟩
    | _ => none
  | none => none

/-- **The membership extractor**: `W`'s words, extracted by `pcsExt` at the commitment the frame names from the
calls of the setup and the adversary, decoded by `decode`. -/
noncomputable def extractor (pcsExt : Security.LeanPcs.CommitmentExtractor) (decode : Vector K (2 ^ shapeW.n) → Witness)
    :
    Security.Membership.Extractor :=
  fun _ data log ↦
    match witnessCommitment data with
    | some cW =>
      match pcsExt shapeW cW log with
      | some W => decode W
      | none => default
    | none => default

/-! ## The events -/

variable (pcsExt : Security.LeanPcs.CommitmentExtractor)

/-- **The frame's openings are of other claims than the PIOP's.** -/
def FrameMismatch (o : TraceOutcome) : Prop :=
  o.accepted = true ∧ ∃ v, o.view = some v ∧ o.attempt.openings.map Prod.fst ≠ v.claimBytes

/-- **The PIOP's claims hold** of the words extracted at `W` and `T` from `log`, and of the index's committed words. -/
def ClaimsHold (log : Rpm.Log) (v : View) : Prop :=
  ∃ W T, pcsExt shapeW v.commitments.witness log = some W ∧ pcsExt shapeT v.commitments.table log = some T ∧
    Holds W v.claims.witness ∧ Holds (indexWords ()) v.claims.wiring ∧ Holds T v.claims.copy

/-- **leanPCS breaks**: the frame is accepted with the PIOP's claims, which do not hold of the extracted words. -/
def PcsBreak (o : TraceOutcome) : Prop :=
  o.accepted = true ∧ ∃ v, o.view = some v ∧ o.attempt.openings.map Prod.fst = v.claimBytes ∧
    ¬ ClaimsHold pcsExt o.log v

/-- `W`'s words. -/
abbrev WWords : Type := Vector K (2 ^ (logRows + 4))

/-- `T`'s words. -/
abbrev TWords : Type := Vector K (2 ^ (logRows + 6))

/-- **A challenge falls in its bad set**: the frame is accepted, the words extracted at `W` and `T` are `W` and `T`,
and `α` is in `bad₁` of the statement and `W`, or `s` in `bad₂` of those, `α` and `T`, or `t` in `bad₃t` of those, `s`
and the stream, or `r` in `bad₃r` of the same. -/
def ChainHit (bad₁ : Statement → WWords → E → Prop) (bad₂ : Statement → WWords → E → TWords → E → Prop)
    (bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop) (o : TraceOutcome) : Prop :=
  o.accepted = true ∧ ∃ v W T, o.view = some v ∧ pcsExt shapeW v.commitments.witness o.log = some W ∧
    pcsExt shapeT v.commitments.table o.log = some T ∧
    (bad₁ v.parsed.1 W v.reads.chals.1 ∨ bad₂ v.parsed.1 W v.reads.chals.1 T v.reads.chals.2.1 ∨
      bad₃t v.parsed.1 W v.reads.chals.1 T v.reads.chals.2.1 v.parsed.2 v.reads.chals.2.2.1 ∨
      bad₃r v.parsed.1 W v.reads.chals.1 T v.reads.chals.2.1 v.parsed.2 v.reads.chals.2.2.2)

/-! ## What the PCS layer must prove -/

/-- The adversary's budget: at most `Q` calls of `π`, `π⁻¹` on every path, whatever the index commitment. -/
def Budget (adversary : Security.Membership.Adversary) (Q : Nat) : Prop :=
  ∀ index, (adversary index).QueryCostAtMost Rpm.permutationCallCost Q

open Classical in
/-- **What the PCS layer must bound** on the traced experiment, for leanPCS's extractor `pcsExt`
(`Security.Membership`'s terms, at `gameCalls Q` calls):

* `frame`: an `h40` (SHAKE256-320) collision of the openings' claims and the PIOP's (`PcsUse.FrameRpm`): `frameTerm`
  and two fifths of `modelTerm`;
* `pcs`: leanPCS's extraction of the three claims, the index's extracted words its committed ones
  (`PcsUse.Frame`, `PcsUse.Complete`): `openingsTerm + indexTerm`;
* `chain`: the challenges miss the deployed bad sets, chosen from the words extracted at the roots absorbed before them
  (`PcsUse.Fs`, `PcsUse.Budget`, `PcsUse.Stable`): `chainTerm + stateTerm` and three fifths of `modelTerm`.

Their bounds add up to at most `Security.Membership.ksBound`. -/
structure Needs : Prop where
  frame : ∀ adversary Q, Budget adversary Q →
    Rpm.Pr (Rpm.run (experimentT adversary)) FrameMismatch ≤
      Security.Membership.frameTerm Q +
        (((Security.Membership.gameCalls Q : ℕ) : ℚ) * ((2 * Security.Membership.gameCalls Q : ℕ) : ℚ) / 2 ^ 512 +
          2 * (((Security.Membership.gameCalls Q : ℕ) : ℚ) ^ 2 / 2 ^ 508))
  pcs : ∀ adversary Q, Budget adversary Q → Q < 2 ^ 250 →
    Rpm.Pr (Rpm.run (experimentT adversary)) (PcsBreak pcsExt) ≤
      Security.Membership.openingsTerm Q + Security.Membership.indexTerm Q
  chain : ∀ (bad₁ : Statement → WWords → E → Prop) (bad₂ : Statement → WWords → E → TWords → E → Prop)
      (bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop),
      (∀ st W, (Finset.univ.filter (bad₁ st W)).card ≤ Security.Membership.badAlpha) →
      (∀ st W α T, (Finset.univ.filter (bad₂ st W α T)).card ≤ Security.Membership.badS) →
      (∀ st W α T s stream, (Finset.univ.filter (bad₃t st W α T s stream)).card ≤ Security.Membership.badT) →
      (∀ st W α T s stream, (Finset.univ.filter (bad₃r st W α T s stream)).card ≤ Security.Membership.badR) →
      ∀ adversary Q, Budget adversary Q →
        Rpm.Pr (Rpm.run (experimentT adversary)) (ChainHit pcsExt bad₁ bad₂ bad₃t bad₃r) ≤
          Security.Membership.chainTerm Q + Security.Membership.stateTerm Q +
            ((((Security.Membership.gameCalls Q : ℕ) : ℚ) * ((2 * Security.Membership.gameCalls Q : ℕ) : ℚ) /
              2 ^ 512 + ((Security.Membership.gameCalls Q : ℕ) : ℚ) ^ 2 / 2 ^ 508) +
              2 * (((Security.Membership.gameCalls Q : ℕ) : ℚ) ^ 2 / 2 ^ 508))

end Membership.Soundness

end
