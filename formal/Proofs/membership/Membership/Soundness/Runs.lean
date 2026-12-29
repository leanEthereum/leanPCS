module

public import Membership.Soundness.Chals
public import PcsUse.TranscriptChain
public import PcsUse.Rate
public import Base.Evm.Words
public import LeanPcs.Zk.Lanes320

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

namespace Membership.Soundness

open PcsUse.TranscriptChain (ChainRun stateOf chalOf always_recorded_chainStateWith)
open PcsUse.Chain (always_true)
open PcsUse.Rate (RateAns rateOf chalAtRate)

open Spec Spec.Membership Spec.Field LeanPcs.Protocol
open Security.Frame (recorded)
open PcsUse (Always mem_commitQueries_append_left mem_commitQueries_append_right)
open LeanPcs (PermutationTranscript)
open Spec.LeanPcs (Digest320)

/-! ## Chain runs -/

/-- **A wide step as a run of the transcript**: the sponge run of `x` with the chain's suffix byte, `a` its end's rate
block. -/
def WideRun (T : LeanPcs.PermutationTranscript) (x : Bytes) (a : RateAns) : Prop :=
  ∃ t, PcsUse.RunIn (PcsUse.FwdIn T) LeanPcs.pcsKit.iv (LeanPcs.pcsKit.pad.pad (x ++ [LeanPcs.chainTag])) t ∧ a = t.1

theorem WideRun.mono {T T' : LeanPcs.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {x : Bytes} {a : RateAns}
    (hr : WideRun T x a) : WideRun T' x a :=
  let ⟨t, ht, he⟩ := hr
  ⟨t, ht.mono fun _ hp ↦ PcsUse.FwdIn.mono h hp, he⟩

/-- **A wide step is a chain run** of its rate block's digest. -/
theorem WideRun.chainRun {T : LeanPcs.PermutationTranscript} {x : Bytes} {a : RateAns} (hr : WideRun T x a) :
    ChainRun T x a.digest :=
  let ⟨t, ht, he⟩ := hr
  ⟨t, ht, by rw [he]; rfl⟩

/-- The state a rate block leaves is its digest's. -/
theorem stateOf_digest (a : RateAns) : stateOf a.digest = (rateOf a).take 40 := by
  rw [show (rateOf a).take 40 = PcsUse.Rate.stateOfA a from rfl, PcsUse.Rate.stateOfA_eq]
  exact LeanPcs.Zk.digestBytes_symm a.1

/-- **A wide step's first challenge is its digest's** (`chalOf`). -/
theorem chalAtRate_zero (a : RateAns) : chalAtRate a 0 = chalOf a.digest := by
  rw [PcsUse.TranscriptChain.chalOf, stateOf_digest, PcsUse.Rate.chalAtRate, Spec.Chain.challengeAt,
    List.drop_take]
  exact Base.Evm.scalarOfBytes_eq_elementOfBytes (by simp [PcsUse.Rate.length_rateOf, Spec.Chain.stateBytes])

/-- **The four hashes as runs of the transcript**, their answers and the challenges they give: `α`, `s` the last 24
bytes of the second and third states, `t`, `r` the wide step's challenges `0` and `1`. -/
def BodyRuns (T : LeanPcs.PermutationTranscript) (lab wB tB xs : Bytes) (c : Chals) : Prop :=
  ∃ d0 dα ds a, ChainRun T lab d0 ∧ ChainRun T (stateOf d0 ++ wB) dα ∧ ChainRun T (stateOf dα ++ tB) ds ∧
    WideRun T (stateOf ds ++ xs) a ∧ c = (chalOf dα, chalOf ds, chalAtRate a 0, chalAtRate a 1)

theorem BodyRuns.mono {T T' : LeanPcs.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {lab wB tB xs : Bytes}
    {c : Chals} (hr : BodyRuns T lab wB tB xs c) : BodyRuns T' lab wB tB xs c :=
  let ⟨d0, dα, ds, a, h0, hα, hs, hw, hc⟩ := hr
  ⟨d0, dα, ds, a, h0.mono h, hα.mono h, hs.mono h, hw.mono h, hc⟩

/-- **The challenges a PIOP input gives, as runs of the transcript.** -/
def ChalRuns (T : LeanPcs.PermutationTranscript) (index : Spec.LeanPcs.Commitment) (input : Bytes) (c : Chals) : Prop :=
  ∃ st w0 w1 wOod t0 t1 tOod x c' sum nU nV wRoot tRoot,
    parseInput input = (st, [w0, w1, wOod, t0, t1, tOod, x, c', sum, nU, nV]) ∧
    halvesRoot (w0, w1) = some wRoot ∧ halvesRoot (t0, t1) = some tRoot ∧
    BodyRuns T (label index st) (wRoot ++ elementBytes wOod) (tRoot ++ elementBytes tOod)
      ([x, c', sum, nU, nV].flatMap elementBytes) c

theorem ChalRuns.mono {T T' : LeanPcs.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {index : Spec.LeanPcs.Commitment}
    {input : Bytes} {c : Chals} (hr : ChalRuns T index input c) : ChalRuns T' index input c :=
  let ⟨st, w0, w1, wOod, t0, t1, tOod, x, c', sum, nU, nV, wRoot, tRoot, hp, hw, ht, hb⟩ := hr
  ⟨st, w0, w1, wOod, t0, t1, tOod, x, c', sum, nU, nV, wRoot, tRoot, hp, hw, ht, hb.mono h⟩

/-- **A wide step computed in a game is a run of its transcript**, its bytes the run's rate block's. -/
theorem always_recorded_wide (x : Bytes) :
    Always (recorded (Spec.Chain.chainRateWith Rpm.queryPermutation x)) fun p ↦
      ∃ a, WideRun (LeanPcs.commitQueries p.2) x a ∧ p.1 = rateOf a :=
  (PcsUse.Rate.always_recorded_chainRateWith x).mono fun _ ⟨t, ht, he⟩ ↦ ⟨t.1, ⟨t, ht, rfl⟩, he⟩

/-- The challenges of the wide step's bytes. -/
theorem wide_chals (a : RateAns) :
    (elementOfBytes (((rateOf a).take Spec.Chain.stateBytes).drop 16),
      elementOfBytes (((rateOf a).drop 40).take 24)) = (chalAtRate a 0, chalAtRate a 1) := by
  have hl := PcsUse.Rate.length_rateOf a
  refine Prod.ext ?_ ?_
  · show _ = Spec.Chain.scalarOfBytes _
    rw [List.drop_take, Base.Evm.scalarOfBytes_eq_elementOfBytes (by simp [hl, Spec.Chain.stateBytes])]
    rfl
  · show _ = Spec.Chain.scalarOfBytes _
    rw [Base.Evm.scalarOfBytes_eq_elementOfBytes (by simp [hl, Spec.Chain.stateBytes])]
    rfl

/-- **The four hashes computed in a game are runs of its transcript.** -/
theorem always_recorded_chalsBody (lab wB tB xs : Bytes) :
    Always (recorded (chalsBody Rpm.queryPermutation lab wB tB xs)) fun p ↦
      ∀ c, p.1 = some c → BodyRuns (LeanPcs.commitQueries p.2) lab wB tB xs c := by
  unfold chalsBody
  refine PcsUse.always_recorded_bind (always_recorded_chainStateWith _) fun p0 ⟨d0, h0, e0⟩ ↦ ?_
  refine PcsUse.always_recorded_bind (always_recorded_chainStateWith _) fun p1 ⟨dα, hα, eα⟩ ↦ ?_
  refine PcsUse.always_recorded_bind (always_recorded_chainStateWith _) fun p2 ⟨ds, hs, es⟩ ↦ ?_
  refine PcsUse.always_recorded_bind (always_recorded_wide _) fun p3 ⟨a, hw, ew⟩ ↦ ?_
  rw [PcsUse.recorded_pure]
  rintro c hc
  cases hc
  rw [e0] at hα
  rw [eα] at hs
  rw [es] at hw
  refine ⟨d0, dα, ds, a, h0.mono fun _ he ↦ mem_commitQueries_append_left he, ?_, ?_, ?_, ?_⟩
  · exact hα.mono fun e he ↦ mem_commitQueries_append_right (mem_commitQueries_append_left he)
  · exact hs.mono fun e he ↦ by simp [PcsUse.commitQueries_append, he]
  · exact hw.mono fun e he ↦ by simp [PcsUse.commitQueries_append, he]
  · rw [eα, es, ew, ← wide_chals]
    rfl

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

end
