module

public import Chain.Complete.Needs.ChainCore
public import LeanPcs.Zk.Lanes320
public import LeanPcs.Sponge320
public import PcsUse.Rate.Run
public import Chain.Complete.Needs.Stream

/-!
# π2's honest chain, recorded

The chain's calls of the honest run as runs of its record (`PcsUse.TranscriptChain.ChainRun`, and with its whole rate
`RChain`): the chain's state itself (`always_recorded_schain`) or rate (`always_recorded_rchain`); the prover's draw of
`α, γ` from one rate (`midWQ`, `always_recorded_midWQ`) and of `t` with the stream it leaves (`tailQ`,
`always_recorded_tailQ`); a chain of rates over segments (`KChain`, `always_recorded_chainK`), which π2's verifier is at
either fold (`Pi2.Sound.verifyWith_eq`, `always_recorded_verifyWith`).
-/

@[expose] public section

open Security

namespace Chain.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState)
open PcsUse (Always)
open Security.Frame (recorded)
open LeanVM (PermutationTranscript)
open Spec.LeanPcs (Digest320)
open PcsUse.TranscriptChain (ChainRun stateOf length_stateOf)
open Pi2.Sound (runC runC_bind runC_pure runC_sample)
open Pi2.Complete.Alg (comBytes)
open PcsUse (mem_commitQueries_append_left mem_commitQueries_append_right)

/-! ## The chain's state -/

open Common LeanPcs Spec.LeanPcs in
/-- **A digest's bytes** are its digest part's. -/
theorem digestBytes_symm (v : Common.DigestBytes320) : digestBytes (pcsKit.digest.symm v) = v.toList :=
  LeanPcs.Zk.digestBytes_symm v

/-- **The chain's state computed in a game is a run of its record**, the answer's state. -/
theorem always_recorded_schain (x : Bytes) :
    Always (recorded (Spec.Chain.chainStateWith Rpm.queryPermutation x)) fun p ↦
      ∃ d, ChainRun (LeanPcs.commitQueries p.2) x d ∧ p.1 = stateOf d :=
  (PcsUse.Rate.always_recorded_chainStateWith x).mono fun _ ⟨t, ht, he⟩ ↦
    ⟨_, ⟨t, ht, rfl⟩, by rw [he, PcsUse.Rate.stateOfA_eq, stateOf, digestBytes_symm]⟩

/-- **A chain run with its rate**: the sponge run of `x` with the chain's suffix byte, `r` its final state's rate. -/
def RChain (T : LeanVM.PermutationTranscript) (x r : Bytes) : Prop :=
  ∃ t, PcsUse.RunIn (PcsUse.FwdIn T) LeanPcs.pcsKit.iv (LeanPcs.pcsKit.pad.pad (x ++ [LeanPcs.chainTag])) t ∧
    r = PcsUse.Rate.rateOf t.1

theorem RChain.mono {T T' : LeanVM.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {x r : Bytes} (hr : RChain T x r) :
    RChain T' x r :=
  let ⟨t, ht, he⟩ := hr
  ⟨t, ht.mono fun _ hp ↦ PcsUse.FwdIn.mono h hp, he⟩

/-- **A rate run is a chain run of its state**: the rate's first `40` bytes are the answer's state. -/
theorem RChain.chainRun {T : LeanVM.PermutationTranscript} {x r : Bytes} (h : RChain T x r) :
    ∃ d, ChainRun T x d ∧ r.take Spec.Chain.stateBytes = stateOf d := by
  obtain ⟨t, ht, rfl⟩ := h
  refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩
  change PcsUse.Rate.stateOfA t.1 = _
  rw [PcsUse.Rate.stateOfA_eq, stateOf, digestBytes_symm]

/-- **A message's rate is unique** in a capacity-clean transcript. -/
theorem RChain.uniq {T : LeanVM.PermutationTranscript} (hc : ¬ PcsUse.CapBad T) {x r r' : Bytes} (h : RChain T x r)
    (h' : RChain T x r') : r = r' := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨t', ht', rfl⟩ := h'
  have e := (PcsUse.Rate.rateAnswersOf_of_run hc ht).symm.trans (PcsUse.Rate.rateAnswersOf_of_run hc ht')
  rw [Option.some.inj e]

/-- **The chain's rate computed in a game is a run of its record.** -/
theorem always_recorded_rchain (x : Bytes) :
    Always (recorded (Spec.Chain.chainRateWith Rpm.queryPermutation x)) fun p ↦
      RChain (LeanPcs.commitQueries p.2) x p.1 :=
  PcsUse.Rate.always_recorded_chainRateWith x

/-! ## The prover's draws -/

section Draws

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

theorem slice_mid4 (A1 A2 F S : Bytes) :
    slice (A1 ++ A2 ++ F ++ S) (A1.length + A2.length) (A1.length + A2.length + F.length + S.length) = F ++ S := by
  have e : A1 ++ A2 ++ F ++ S = (A1 ++ A2) ++ (F ++ S) := by simp
  rw [e]
  unfold slice
  rw [List.drop_left' (by simp), show A1.length + A2.length + F.length + S.length - (A1.length + A2.length) =
    (F ++ S).length by simp; omega, List.take_length]

/-- **`α, γ` drawn**: the state hashed with the reads and `W`'s commitment, both read off the rate. -/
theorem runC_midWQ (seed reads : Bytes) (wc : Spec.LeanPcs.Commitment) :
    runC (midWQ π wc) (chan0 seed reads) = (do
      let r1 ← Spec.Chain.chainRateWith π (seed ++ (reads ++ comBytes wc))
      pure (some ((Pi2.Sound.chalOf r1, Spec.Chain.challengeAt r1 1),
        ({ data := reads ++ comBytes wc, cursor := (reads ++ comBytes wc).length,
           absorbed := (reads ++ comBytes wc).length, state := r1.take Spec.Chain.stateBytes } : Chan))) :
      m (Option ((E × E) × Chan))) := by
  unfold midWQ
  rw [runC_bind, Pi2.Complete.Alg.runC_send, pure_bind]
  simp only [Pi2.Sound.runC_samplePair, map_eq_bind_pure_comp, chan0, Chan.init, List.nil_append, Nat.zero_add]
  have e : slice (reads ++ comBytes wc) 0 (reads.length + (comBytes wc).length) = reads ++ comBytes wc :=
    Pi2.Complete.Alg.slice_all _ _ (by simp)
  rw [e]
  simp only [List.length_append, Function.comp_def]

/-- **`t` drawn and the fold values sent**: the state hashed with `Q`'s commitment; the stream then holds the fold
values and `σ(t)` (`Pi2.Complete.Alg.tailBytes`). -/
theorem runC_tailQ (inst : Instance) (hf : inst.spec.fold = .values) (w : Array K) (claim reads : Bytes)
    (alpha gamma : E) (qc : Spec.LeanPcs.Commitment) (c : Chan) (hc : c.absorbed = c.cursor)
    (hd : c.cursor = c.data.length) :
    (Option.map fun p : Unit × Chan ↦ p.2.data) <$> runC (tailQ π inst w claim reads alpha gamma qc) c = (do
      let st3 ← Spec.Chain.chainStateWith π (c.state ++ comBytes qc)
      let _ ← Spec.Chain.chainStateWith π (st3 ++ Pi2.Complete.Alg.tailBytes
        (Pi2.Complete.Alg.foldInputsOf inst.circuit w (Spec.Chain.challengeOf st3)))
      pure (some (c.data ++ comBytes qc ++ Pi2.Complete.Alg.tailBytes
        (Pi2.Complete.Alg.foldInputsOf inst.circuit w (Spec.Chain.challengeOf st3)))) : m (Option Bytes)) := by
  unfold tailQ
  rw [hf]
  simp only [foldStage, valuesStage, runC_bind, Pi2.Complete.Alg.runC_send, Pi2.Complete.Alg.runC_forIn_send,
    runC_sample, runC_pure, pure_bind, bind_assoc, map_eq_bind_pure_comp, Function.comp_apply]
  rw [hc, hd, Pi2.Complete.Alg.slice_append_right]
  refine bind_congr fun st3 ↦ ?_
  simp only [slice_mid4, Option.map_some]
  simp only [Pi2.Complete.Alg.tailBytes, List.append_assoc]
  rfl

end Draws

/-! ## Recorded -/

/-- **A chain's runs**: each rate the run of the state before (the start, then the rate's first `40` bytes) with its
segment. -/
def KChain (T : LeanVM.PermutationTranscript) : Bytes → List Bytes → List Bytes → Prop
  | _, [], sts => sts = []
  | st, seg :: segs, sts =>
    ∃ r rest, RChain T (st ++ seg) r ∧ sts = r :: rest ∧ KChain T (r.take Spec.Chain.stateBytes) segs rest

theorem KChain.mono {T T' : LeanVM.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') :
    ∀ {st : Bytes} {segs sts : List Bytes}, KChain T st segs sts → KChain T' st segs sts
  | _, [], _, hc => hc
  | _, _ :: _, _, ⟨r, rest, hr, he, hc⟩ => ⟨r, rest, hr.mono h, he, KChain.mono h hc⟩

/-- **A chain computed in a game is its record's runs.** -/
theorem always_recorded_chainK :
    ∀ (segs : List Bytes) (st : Bytes),
      Always (recorded (Pi2.Sound.chainWith Rpm.queryPermutation st segs)) fun p ↦
        KChain (LeanPcs.commitQueries p.2) st segs p.1
  | [], st => by
    show Always (recorded (pure [] : Rpm.Comp (List Bytes))) _
    rw [PcsUse.recorded_pure]
    rfl
  | seg :: segs, st => by
    simp only [Pi2.Sound.chainWith]
    refine PcsUse.always_recorded_bind (always_recorded_rchain _) fun p hp ↦ ?_
    refine PcsUse.always_recorded_bind (always_recorded_chainK segs (p.1.take Spec.Chain.stateBytes)) fun q hq ↦ ?_
    rw [PcsUse.recorded_pure]
    refine ⟨p.1, q.1, hp.mono fun e he' ↦ ?_, rfl, ?_⟩
    · simp only [List.append_nil]
      exact mem_commitQueries_append_left he'
    · exact hq.mono fun e he' ↦ by simp only [List.append_nil]; exact mem_commitQueries_append_right he'

/-- **`α, γ` drawn, recorded**: one rate. -/
theorem always_recorded_midWQ (seed reads : Bytes) (wc : Spec.LeanPcs.Commitment) :
    Always (recorded (runC (midWQ Rpm.queryPermutation wc) (chan0 seed reads))) fun p ↦
      ∃ r1, RChain (LeanPcs.commitQueries p.2) (seed ++ (reads ++ comBytes wc)) r1 ∧
        p.1 = some ((Pi2.Sound.chalOf r1, Spec.Chain.challengeAt r1 1),
          ({ data := reads ++ comBytes wc, cursor := (reads ++ comBytes wc).length,
             absorbed := (reads ++ comBytes wc).length, state := r1.take Spec.Chain.stateBytes } : Chan)) := by
  rw [runC_midWQ]
  refine PcsUse.always_recorded_bind (always_recorded_rchain _) fun p hp ↦ ?_
  rw [PcsUse.recorded_pure]
  exact ⟨p.1, hp.mono fun e he ↦ mem_commitQueries_append_left he, rfl⟩

/-- **`t` drawn and the fold sent, recorded**: the stream the channel then holds. -/
theorem always_recorded_tailQ (inst : Instance) (hf : inst.spec.fold = .values) (w : Array K) (claim reads : Bytes)
    (alpha gamma : E) (qc : Spec.LeanPcs.Commitment) (c : Chan) (hc : c.absorbed = c.cursor)
    (hd : c.cursor = c.data.length) :
    Always (recorded (runC (tailQ Rpm.queryPermutation inst w claim reads alpha gamma qc) c)) fun p ↦
      ∀ r, p.1 = some r → ∃ d3, ChainRun (LeanPcs.commitQueries p.2) (c.state ++ comBytes qc) d3 ∧
        r.2.data = c.data ++ comBytes qc ++ Pi2.Complete.Alg.tailBytes
          (Pi2.Complete.Alg.foldInputsOf inst.circuit w (Spec.Chain.challengeOf (stateOf d3))) := by
  have h : Always (recorded ((Option.map fun p : Unit × Chan ↦ p.2.data) <$>
      runC (tailQ Rpm.queryPermutation inst w claim reads alpha gamma qc) c)) fun p ↦
      ∃ d3, ChainRun (LeanPcs.commitQueries p.2) (c.state ++ comBytes qc) d3 ∧
        p.1 = some (c.data ++ comBytes qc ++ Pi2.Complete.Alg.tailBytes
          (Pi2.Complete.Alg.foldInputsOf inst.circuit w (Spec.Chain.challengeOf (stateOf d3)))) := by
    rw [runC_tailQ _ inst hf w claim reads alpha gamma qc c hc hd]
    refine PcsUse.always_recorded_bind (always_recorded_schain _) fun p ⟨d3, h3, e3⟩ ↦ ?_
    refine PcsUse.always_recorded_bind (always_recorded_schain _) fun q _ ↦ ?_
    rw [PcsUse.recorded_pure]
    exact ⟨d3, h3.mono fun e he ↦ mem_commitQueries_append_left he, by rw [e3]⟩
  rw [PcsUse.recorded_map] at h
  refine (PcsUse.always_of_map h).mono fun p ⟨d3, h3, e3⟩ r hr ↦ ⟨d3, h3, ?_⟩
  rw [hr, Option.map_some] at e3
  exact Option.some.inj e3

/-- **π2's verifier, recorded**, either fold: its label's run, its chain's runs over the stream's segments, the
reduction off the chain's rates. -/
theorem always_recorded_verifyWith {F : Fold} (inst : Instance) (hr : inst.spec.reads = [.hash, .hash, .hash])
    (hf : inst.spec.fold = F) (hl : inst.spec.logRow = Pi2.Sound.foldLogRow F) (claim stream publicInput : Bytes)
    (hp : publicInputOf claim = some publicInput) :
    Always (recorded (inst.verifyWith Rpm.queryPermutation claim stream)) fun p ↦
      ∃ d0 sts, ChainRun (LeanPcs.commitQueries p.2) (F.name ++ inst.iv ++ claim) d0 ∧
        KChain (LeanPcs.commitQueries p.2) (stateOf d0) (Pi2.Sound.segs stream 0 0 (Pi2.Sound.blocksOf F)) sts ∧
        p.1 = Pi2.Sound.verifyCore F inst.spec (statementWords publicInput) stream sts := by
  rw [Pi2.Sound.verifyWith_eq Rpm.queryPermutation inst F hr hf hl, hp]
  refine PcsUse.always_recorded_bind (always_recorded_schain _) fun p ⟨d0, h0, e0⟩ ↦ ?_
  rw [PcsUse.recorded_map]
  refine PcsUse.always_map ((always_recorded_chainK _ p.1).mono fun q hq ↦ ⟨d0, q.1, ?_, ?_, rfl⟩)
  · exact h0.mono fun e he ↦ mem_commitQueries_append_left he
  · rw [← e0]
    exact hq.mono fun e he ↦ mem_commitQueries_append_right he

end Chain.Complete

end
