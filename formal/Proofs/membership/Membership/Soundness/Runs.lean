module

public import Membership.Soundness.Chals

/-!
# What the frame check computes is in the transcript

Recorded, the capped experiment's log is the setup's and the adversary's (the traced outcome's log, which the
extractor reads), then the verifier's (`always_experimentC`). In the verifier's part of the transcript are, as sponge
runs over the model's `π` (`PcsUse.Sponge`): the challenges' five Keccak-256 calls (`ChalRuns`, `KRun`), the PIOP's
`pcs_statement` and the openings' (`PcsUse.StatementRun`) — what the frame check read (`ReadsRuns`).
-/

@[expose] public section

namespace Membership.Soundness

open Spec Spec.Membership LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open Security.Frame (recorded)
open PcsUse (Always)
open LeanVM (PermutationTranscript)
open LeanPcs (Digest320)

/-! ## Keccak-256 runs -/

/-- **A Keccak-256 run of the transcript**: the sponge run of `x` with the suffix byte, its 320-bit answer `d`. -/
def KRun (T : PermutationTranscript) (x : Bytes) (d : Digest320) : Prop :=
  ∃ t, PcsUse.RunIn (PcsUse.FwdIn T) LeanPcs.pcsKit.iv (LeanPcs.pcsKit.pad.pad (x ++ [LeanPcs.keccakTag])) t ∧
    d = LeanPcs.pcsKit.digest.symm t.1.1

theorem KRun.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {x : Bytes} {d : Digest320}
    (hr : KRun T x d) : KRun T' x d :=
  let ⟨t, ht, he⟩ := hr
  ⟨t, ht.mono fun _ hp ↦ PcsUse.FwdIn.mono h hp, he⟩

/-- The chain state of an answer: its Keccak-256 digest's 32 bytes. -/
def stateOf (d : Digest320) : Bytes := KeccakHash.digestBytes (LeanPcs.truncate256 d)

/-- The challenge of an answer: its state's last 24 bytes. -/
def chalOf (d : Digest320) : E := chalOfDigest (LeanPcs.truncate256 d)

/-- **The five calls as runs of the transcript**, their answers and the challenges they give. -/
def BodyRuns (T : PermutationTranscript) (lab : Bytes) (ws ts xs : List E) (c : Chals) : Prop :=
  ∃ d0 dα ds dt dr, KRun T lab d0 ∧ KRun T (stateOf d0 ++ pend ws) dα ∧ KRun T (stateOf dα ++ pend ts) ds ∧
    KRun T (stateOf ds ++ pend xs) dt ∧ KRun T (stateOf dt) dr ∧ c = (chalOf dα, chalOf ds, chalOf dt, chalOf dr)

theorem BodyRuns.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {lab : Bytes} {ws ts xs : List E}
    {c : Chals} (hr : BodyRuns T lab ws ts xs c) : BodyRuns T' lab ws ts xs c :=
  let ⟨d0, dα, ds, dt, dr, h0, hα, hs, ht, hr', hc⟩ := hr
  ⟨d0, dα, ds, dt, dr, h0.mono h, hα.mono h, hs.mono h, ht.mono h, hr'.mono h, hc⟩

/-- **The challenges a PIOP input gives, as runs of the transcript.** -/
def ChalRuns (T : PermutationTranscript) (index : LeanPcs.Commitment) (input : Bytes) (c : Chals) : Prop :=
  ∃ st w0 w1 wOod t0 t1 tOod x c' sum nU nV,
    parseInput input = (st, [w0, w1, wOod, t0, t1, tOod, x, c', sum, nU, nV]) ∧
    BodyRuns T (label index st) [w0, w1, wOod] [t0, t1, tOod] [x, c', sum, nU, nV] c

theorem ChalRuns.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {index : LeanPcs.Commitment}
    {input : Bytes} {c : Chals} (hr : ChalRuns T index input c) : ChalRuns T' index input c :=
  let ⟨st, w0, w1, wOod, t0, t1, tOod, x, c', sum, nU, nV, hp, hb⟩ := hr
  ⟨st, w0, w1, wOod, t0, t1, tOod, x, c', sum, nU, nV, hp, hb.mono h⟩

theorem mem_left {L R : Rpm.Log} {e} (he : e ∈ LeanPcs.commitQueries L) : e ∈ LeanPcs.commitQueries (L ++ R) :=
  PcsUse.mem_commitQueries_append_left he

theorem mem_right {L R : Rpm.Log} {e} (he : e ∈ LeanPcs.commitQueries R) : e ∈ LeanPcs.commitQueries (L ++ R) :=
  PcsUse.mem_commitQueries_append_right he

/-- A Keccak-256 call computed in a game is a run of its transcript. -/
theorem always_recorded_keccak (x : Bytes) :
    Always (recorded (KeccakHash.keccak256With Rpm.queryPermutation x)) fun p ↦
      ∃ d, KRun (LeanPcs.commitQueries p.2) x d ∧ p.1 = LeanPcs.truncate256 d :=
  (PcsUse.always_recorded_keccak256With x).mono fun _ ⟨t, ht, he⟩ ↦ ⟨_, ⟨t, ht, rfl⟩, he⟩

/-- **The five calls computed in a game are runs of its transcript.** -/
theorem always_recorded_chalsBody (lab : Bytes) (ws ts xs : List E) :
    Always (recorded (chalsBody Rpm.queryPermutation lab ws ts xs)) fun p ↦
      ∀ c, p.1 = some c → BodyRuns (LeanPcs.commitQueries p.2) lab ws ts xs c := by
  unfold chalsBody
  refine PcsUse.always_recorded_bind (always_recorded_keccak _) fun p0 ⟨d0, h0, e0⟩ ↦ ?_
  refine PcsUse.always_recorded_bind (always_recorded_keccak _) fun p1 ⟨dα, hα, eα⟩ ↦ ?_
  refine PcsUse.always_recorded_bind (always_recorded_keccak _) fun p2 ⟨ds, hs, es⟩ ↦ ?_
  refine PcsUse.always_recorded_bind (always_recorded_keccak _) fun p3 ⟨dt, ht, et⟩ ↦ ?_
  refine PcsUse.always_recorded_bind (always_recorded_keccak _) fun p4 ⟨dr, hr, er⟩ ↦ ?_
  rw [PcsUse.recorded_pure]
  rintro c hc
  cases hc
  refine ⟨d0, dα, ds, dt, dr, h0.mono fun _ he ↦ mem_left he, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e0] at hα
    exact hα.mono fun e he ↦ mem_right (mem_left he)
  · rw [eα] at hs
    exact hs.mono fun e he ↦ mem_right (mem_right (mem_left he))
  · rw [es] at ht
    exact ht.mono fun e he ↦ mem_right (mem_right (mem_right (mem_left he)))
  · rw [et] at hr
    exact hr.mono fun e he ↦ mem_right (mem_right (mem_right (mem_right (mem_left he))))
  · rw [eα, es, et, er]
    rfl

/-- **The challenges computed in a game are runs of its transcript.** -/
theorem always_recorded_chalsWith (index : LeanPcs.Commitment) (input : Bytes) :
    Always (recorded (chalsWith Rpm.queryPermutation index input)) fun p ↦
      ∀ c, p.1 = some c → ChalRuns (LeanPcs.commitQueries p.2) index input c := by
  rcases chalsWith_cases Rpm.queryPermutation index input with h | ⟨st, w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV,
    hp, -, h⟩
  · rw [h, PcsUse.recorded_pure]
    rintro c hc
    cases hc
  · rw [h]
    exact (always_recorded_chalsBody _ _ _ _).mono fun p hp' c' hc ↦
      ⟨st, w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV, hp, hp' c' hc⟩

/-! ## What the frame check read -/

/-- **What the frame check read, as runs of the transcript `Tv`**: the challenges, the PIOP's `pcs_statement` of its
claims, and that of the openings' claims. -/
def ReadsRuns (Tv : PermutationTranscript) (index : LeanPcs.Commitment) (attempt : Security.Frame.Attempt)
    (reads : FrameReads) : Prop :=
  ∃ input, Spec.Frame.piopInput attempt.data = some input ∧ ChalRuns Tv index input reads.chals ∧
    (∀ claims, claimBytesOf index input reads.chals = some claims → PcsUse.StatementRun Tv claims reads.returned) ∧
    (∀ vs computed, reads.checked = some (vs, computed) →
      PcsUse.StatementRun Tv (attempt.openings.map Prod.fst) computed)

/-- **The frame check computed in a game reads runs of its transcript.** -/
theorem always_recorded_acceptsT (index : LeanPcs.Commitment) (attempt : Security.Frame.Attempt) :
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
        refine ⟨input, hin, hc.mono fun _ he ↦ mem_left he, fun claims' h' ↦ ?_, fun vs computed h' ↦ ?_⟩
        · rw [hcl] at h'
          cases h'
          exact hp2.mono fun e he ↦ mem_right (mem_left he)
        · cases h'
          exact hp4.mono fun e he ↦ mem_right (mem_right (mem_right (mem_left he)))
      · rw [PcsUse.recorded_pure]
        rintro reads hr
        cases hr
        refine ⟨input, hin, hc.mono fun _ he ↦ mem_left he, fun claims' h' ↦ ?_, fun vs computed h' ↦ by cases h'⟩
        rw [hcl] at h'
        cases h'
        exact hp2.mono fun e he ↦ mem_right (mem_left he)
  · rw [PcsUse.recorded_pure]
    rintro reads hr
    cases hr

/-- **The frame check's runs, for every traced outcome**: where the setup committed and the check read, it read runs
of the transcript `Tv`. -/
def VerifierRuns (Tv : PermutationTranscript) (o : TraceOutcome) : Prop :=
  ∀ index reads, o.index = some index → o.reads = some reads → ReadsRuns Tv index o.attempt reads

/-- **The capped experiment, recorded**: its log is the traced outcome's log, then the verifier's, whose
transcript holds what the frame check read. -/
theorem always_experimentC (adversary : Security.Membership.Adversary) :
    Always (recorded (experimentC adversary)) fun p ↦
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

end Membership.Soundness

/-- info: 'Membership.Soundness.always_recorded_chalsWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.always_recorded_chalsWith

/-- info: 'Membership.Soundness.always_recorded_acceptsT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.always_recorded_acceptsT

/-- info: 'Membership.Soundness.always_experimentC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.always_experimentC

end
