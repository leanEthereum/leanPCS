-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from
-- `Proofs/membership/Membership/Soundness/Runs.lean`, for v5p at `2^23` rows and any circuit.
module

public import Plain.Soundness.Chals
public import Membership.Soundness.Runs
public import PcsUse.TranscriptChain
public import PcsUse.Rate

/-!
# What the frame check computes is in the transcript

Recorded, the capped experiment's log is the setup's and the adversary's (the traced outcome's log, which the
extractor reads), then the verifier's (`always_experimentC`). In the verifier's part of the transcript are, as sponge
runs over the model's `π` (`PcsUse.Sponge`): the challenges' four chain hashes (`ChalRuns`: three
`PcsUse.TranscriptChain.ChainRun`s and the wide step's `WideRun`, whose whole rate `PcsUse.Rate` reads), the PIOP's
`pcs_statement` and the openings' (`PcsUse.StatementRun`) — what the frame check read (`ReadsRuns`).
-/

@[expose] public section

open Security

namespace Plain.Soundness

open PcsUse.Chain (always_true)

open Spec Spec.Membership Spec.Field LeanPcs.Protocol Spec.Plain
open Membership.Soundness (BodyRuns always_recorded_chalsBody)
open Security.Frame (recorded)
open PcsUse (Always mem_commitQueries_append_left mem_commitQueries_append_right)

/-! ## Chain runs (membership's `BodyRuns`, `always_recorded_chalsBody`) -/

/-- **The challenges a PIOP input gives, as runs of the transcript.** -/
def ChalRuns (T : LeanPcs.PermutationTranscript) (index : Spec.LeanPcs.Commitment) (input : Bytes) (c : Chals) : Prop :=
  ∃ st w0 w1 wOod t0 t1 tOod x c' sum nU nV wRoot tRoot,
    parseInput input = (st, [w0, w1, wOod, t0, t1, tOod, x, c', sum, nU, nV]) ∧
    halvesRoot (w0, w1) = some wRoot ∧ halvesRoot (t0, t1) = some tRoot ∧
    BodyRuns T (plainLabel index st) (wRoot ++ elementBytes wOod) (tRoot ++ elementBytes tOod)
      ([x, c', sum, nU, nV].flatMap elementBytes) c

/-- The challenges' runs in a transcript are runs in any transcript holding it. -/
theorem ChalRuns.mono {T T' : LeanPcs.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {index : Spec.LeanPcs.Commitment}
    {input : Bytes} {c : Chals} (hr : ChalRuns T index input c) : ChalRuns T' index input c :=
  let ⟨st, w0, w1, wOod, t0, t1, tOod, x, c', sum, nU, nV, wRoot, tRoot, hp, hw, ht, hb⟩ := hr
  ⟨st, w0, w1, wOod, t0, t1, tOod, x, c', sum, nU, nV, wRoot, tRoot, hp, hw, ht, hb.mono h⟩

/-- **The challenges computed in a game are runs of its transcript.** -/
theorem always_recorded_chalsWith (index : Spec.LeanPcs.Commitment) (input : Bytes) :
    Always (recorded (chalsWith Rpm.queryPermutation index input)) fun p ↦
      ∀ c, p.1 = some c → ChalRuns (LeanPcs.commitQueries p.2) index input c := by
  rcases chalsWith_cases Rpm.queryPermutation index input with h | ⟨st, w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV,
    wRoot, tRoot, hp, -, hw, ht, h⟩
  · rw [h, PcsUse.recorded_pure]
    rintro c hc
    cases hc
  · rw [h]
    exact (always_recorded_chalsBody _ _ _ _).mono fun p hp' c' hc ↦
      ⟨st, w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV, wRoot, tRoot, hp, hw, ht, hp' c' hc⟩

/-! ## What the frame check read -/

/-- **What the frame check read, as runs of the transcript `Tv`**: the challenges, the PIOP's `pcs_statement` of its
claims, and that of the openings' claims. -/
def ReadsRuns (Tv : LeanPcs.PermutationTranscript) (index : Spec.LeanPcs.Commitment) (attempt : Security.Frame.Attempt)
    (reads : FrameReads) : Prop :=
  ∃ input, Spec.Frame.piopInput attempt.data = some input ∧ ChalRuns Tv index input reads.chals ∧
    (∀ claims, claimBytesOf index input reads.chals = some claims → PcsUse.StatementRun Tv claims reads.returned) ∧
    (∀ vs computed, reads.checked = some (vs, computed) →
      PcsUse.StatementRun Tv (attempt.openings.map Prod.fst) computed)

/-- **The frame check computed in a game reads runs of its transcript.** -/
theorem always_recorded_acceptsT (index : Spec.LeanPcs.Commitment) (attempt : Security.Frame.Attempt) :
    Always (recorded (acceptsT index attempt)) fun p ↦
      ∀ reads, p.1 = some reads → ReadsRuns (LeanPcs.commitQueries p.2) index attempt reads := by
  unfold acceptsT
  split
  · rename_i input statement hin hst
    refine PcsUse.always_recorded_bind (always_recorded_chalsWith index input) fun p hp ↦ ?_
    obtain ⟨o, L⟩ := p
    rcases o with _ | chals
    · show Always (recorded (pure none : Rpm.Comp (Option FrameReads))) _
      rw [PcsUse.recorded_pure]
      rintro reads hr
      cases hr
    have hc := hp chals rfl
    dsimp only
    split
    · rw [PcsUse.recorded_pure]
      rintro reads hr
      cases hr
    · rename_i claims hcl
      unfold Security.Frame.idealPcsStatement
      refine PcsUse.always_recorded_bind (PcsUse.always_recorded_pcsStatementWith claims) fun p2 hp2 ↦ ?_
      split
      · refine PcsUse.always_recorded_bind (always_true _) fun p3 _ ↦ ?_
        refine PcsUse.always_recorded_bind (PcsUse.always_recorded_pcsStatementWith _) fun p4 hp4 ↦ ?_
        rw [PcsUse.recorded_pure]
        rintro reads hr
        cases hr
        refine ⟨input, hin, hc.mono fun _ ↦ mem_commitQueries_append_left, fun claims' h' ↦ ?_, fun vs computed h' ↦ ?_⟩
        · rw [hcl] at h'
          cases h'
          exact hp2.mono fun e he ↦ mem_commitQueries_append_right (mem_commitQueries_append_left he)
        · cases h'
          exact hp4.mono fun e he ↦ by simp [PcsUse.commitQueries_append, he]
      · rw [PcsUse.recorded_pure]
        rintro reads hr
        cases hr
        refine ⟨input, hin, hc.mono fun _ ↦ mem_commitQueries_append_left, fun claims' h' ↦ ?_,
            fun vs computed h' ↦ by cases h'⟩
        rw [hcl] at h'
        cases h'
        exact hp2.mono fun e he ↦ mem_commitQueries_append_right (mem_commitQueries_append_left he)
  · rw [PcsUse.recorded_pure]
    rintro reads hr
    cases hr

/-- **The frame check's runs, for every traced outcome**: where the setup committed and the check read, it read runs
of the transcript `Tv`. -/
def VerifierRuns (Tv : LeanPcs.PermutationTranscript) (o : TraceOutcome) : Prop :=
  ∀ index reads, o.index = some index → o.reads = some reads → ReadsRuns Tv index o.attempt reads

/-- **The capped experiment, recorded**: its log is the traced outcome's log, then the verifier's, whose
transcript holds what the frame check read. -/
theorem always_experimentC (sigma : Array Nat) (adversary : Security.Membership.Adversary) :
    Always (recorded (experimentC sigma adversary)) fun p ↦
      ∃ Lv, p.2 = p.1.log ++ Lv ∧ VerifierRuns (LeanPcs.commitQueries Lv) p.1 := by
  unfold experimentC
  rw [PcsUse.recorded_bind, PcsUse.recorded_seq, bind_map_left]
  refine PcsUse.always_bind (always_true _) fun z _ ↦ PcsUse.always_map ?_
  unfold checkWith
  split
  · rw [PcsUse.recorded_pure]
    exact ⟨[], by simp, fun _ _ h ↦ by cases h⟩
  · rename_i index _
    rw [PcsUse.recorded_map]
    refine PcsUse.always_map ?_
    unfold acceptsC
    split
    · refine (always_recorded_acceptsT index z.2.1).mono fun p hp ↦ ⟨p.2, rfl, fun i r hi hr ↦ ?_⟩
      cases hi
      exact hp r hr
    · rw [PcsUse.recorded_pure]
      exact ⟨[], rfl, fun _ _ _ h ↦ by cases h⟩

end Plain.Soundness

end
