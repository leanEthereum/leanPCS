module

public import Recursion.Complete.Needs.ChainCore
public import Pi1.Complete.Bad.Bus.First.Bytes

/-!
# π2's honest chain, recorded

The chain's calls of the honest run as runs of its record (`PcsUse.TranscriptChain.ChainRun`): the chain's state
itself (`always_recorded_schain`); the prover's draws of `α, γ` (`midWQ`, `always_recorded_midWQ`) and of `t` with the
stream it leaves (`tailQ`, `always_recorded_tailQ`); a chain over segments (`KChain`, `always_recorded_chainK`), which
π2's verifier is at either fold (`Pi2.Sound.verifyWith_eq`, `always_recorded_verifyWith`).
-/

@[expose] public section

open Security

namespace Recursion.Complete

open Spec Spec.Pi2 Spec.Field Spec.Keccak
open PcsUse (Always)
open Security.Frame (recorded)
open LeanPcs (PermutationTranscript)
open Spec.LeanPcs (Digest320)
open PcsUse.TranscriptChain (ChainRun stateOf length_stateOf)
open Pi2.Sound (runC runC_bind runC_pure runC_sample)
open Pi2.Complete.Alg (comBytes)
open PcsUse (mem_commitQueries_append_left mem_commitQueries_append_right)

/-! ## The chain's state -/

/-- **The chain's state computed in a game is a run of its record**, the answer's state. -/
theorem always_recorded_schain (x : Bytes) :
    Always (recorded (Spec.Pi1.chainStateWith Rpm.queryPermutation x)) fun p ↦
      ∃ d, ChainRun (LeanPcs.commitQueries p.2) x d ∧ p.1 = stateOf d :=
  (Pi1.Sound.Rate.always_recorded_chainStateWith x).mono fun _ ⟨t, ht, he⟩ ↦
    ⟨_, ⟨t, ht, rfl⟩, by rw [he, Pi1.Sound.Rate.stateOfA_eq, stateOf, Pi1.Complete.Bad.digestBytes_symm]⟩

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

/-- **`α, γ` drawn**: the state hashed with the reads and `W`'s commitment, then the new state alone. -/
theorem runC_midWQ (seed reads : Bytes) (wc : Spec.LeanPcs.Commitment) :
    runC (midWQ π wc) (chan0 seed reads) = (do
      let st1 ← Spec.Pi1.chainStateWith π (seed ++ (reads ++ comBytes wc))
      let st2 ← Spec.Pi1.chainStateWith π (st1 ++ [])
      pure (some ((Pi1.challengeOf st1, Pi1.challengeOf st2),
        ({ data := reads ++ comBytes wc, cursor := (reads ++ comBytes wc).length,
           absorbed := (reads ++ comBytes wc).length, state := st2 } : Chan))) : m (Option ((E × E) × Chan))) := by
  unfold midWQ
  rw [runC_bind, Pi2.Complete.Alg.runC_send, pure_bind]
  simp only [runC_bind, runC_sample, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, runC_pure,
    chan0, Chan.init, List.nil_append, Nat.zero_add]
  have e : slice (reads ++ comBytes wc) 0 (reads.length + (comBytes wc).length) = reads ++ comBytes wc :=
    Pi2.Complete.Alg.slice_all _ _ (by simp)
  rw [e]
  simp [slice]

/-- **`t` drawn and the fold values sent**: the state hashed with `Q`'s commitment; the stream then holds the fold
values and `σ(t)` (`Pi2.Complete.Alg.tailBytes`). -/
theorem runC_tailQ (inst : Instance) (hf : inst.spec.fold = .values) (w : Array K) (claim reads : Bytes)
    (alpha gamma : E) (qc : Spec.LeanPcs.Commitment) (c : Chan) (hc : c.absorbed = c.cursor)
    (hd : c.cursor = c.data.length) :
    (Option.map fun p : Unit × Chan ↦ p.2.data) <$> runC (tailQ π inst w claim reads alpha gamma qc) c = (do
      let st3 ← Spec.Pi1.chainStateWith π (c.state ++ comBytes qc)
      let _ ← Spec.Pi1.chainStateWith π (st3 ++ Pi2.Complete.Alg.tailBytes
        (Pi2.Complete.Alg.foldInputsOf inst.circuit w (Pi1.challengeOf st3)))
      pure (some (c.data ++ comBytes qc ++ Pi2.Complete.Alg.tailBytes
        (Pi2.Complete.Alg.foldInputsOf inst.circuit w (Pi1.challengeOf st3)))) : m (Option Bytes)) := by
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

/-- **A chain's runs**: each state the answer to the one before with its segment. -/
def KChain (T : LeanPcs.PermutationTranscript) : Bytes → List Bytes → List Bytes → Prop
  | _, [], sts => sts = []
  | st, seg :: segs, sts =>
    ∃ d rest, ChainRun T (st ++ seg) d ∧ sts = stateOf d :: rest ∧ KChain T (stateOf d) segs rest

theorem KChain.mono {T T' : LeanPcs.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') :
    ∀ {st : Bytes} {segs sts : List Bytes}, KChain T st segs sts → KChain T' st segs sts
  | _, [], _, hc => hc
  | _, _ :: _, _, ⟨d, rest, hr, he, hc⟩ => ⟨d, rest, hr.mono h, he, KChain.mono h hc⟩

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
    refine PcsUse.always_recorded_bind (always_recorded_schain _) fun p hp ↦ ?_
    refine PcsUse.always_recorded_bind (always_recorded_chainK segs p.1) fun q hq ↦ ?_
    rw [PcsUse.recorded_pure]
    obtain ⟨d, hd, he⟩ := hp
    refine ⟨d, q.1, hd.mono fun e he' ↦ ?_, by rw [he], ?_⟩
    · simp only [List.append_nil]
      exact mem_commitQueries_append_left he'
    · rw [← he]
      exact hq.mono fun e he' ↦ by simp only [List.append_nil]; exact mem_commitQueries_append_right he'

/-- **`α, γ` drawn, recorded.** -/
theorem always_recorded_midWQ (seed reads : Bytes) (wc : Spec.LeanPcs.Commitment) :
    Always (recorded (runC (midWQ Rpm.queryPermutation wc) (chan0 seed reads))) fun p ↦
      ∃ d1 d2, ChainRun (LeanPcs.commitQueries p.2) (seed ++ (reads ++ comBytes wc)) d1 ∧
        ChainRun (LeanPcs.commitQueries p.2) (stateOf d1 ++ []) d2 ∧
        p.1 = some ((Pi1.challengeOf (stateOf d1), Pi1.challengeOf (stateOf d2)),
          ({ data := reads ++ comBytes wc, cursor := (reads ++ comBytes wc).length,
             absorbed := (reads ++ comBytes wc).length, state := stateOf d2 } : Chan)) := by
  rw [runC_midWQ]
  refine PcsUse.always_recorded_bind (always_recorded_schain _) fun p ⟨d1, h1, e1⟩ ↦ ?_
  refine PcsUse.always_recorded_bind (always_recorded_schain _) fun q ⟨d2, h2, e2⟩ ↦ ?_
  rw [PcsUse.recorded_pure]
  refine ⟨d1, d2, h1.mono fun e he ↦ mem_commitQueries_append_left he, ?_, ?_⟩
  · rw [e1] at h2
    exact h2.mono fun e he ↦ by simp only [List.append_nil]; exact mem_commitQueries_append_right he
  · rw [e1, e2]

/-- **`t` drawn and the fold sent, recorded**: the stream the channel then holds. -/
theorem always_recorded_tailQ (inst : Instance) (hf : inst.spec.fold = .values) (w : Array K) (claim reads : Bytes)
    (alpha gamma : E) (qc : Spec.LeanPcs.Commitment) (c : Chan) (hc : c.absorbed = c.cursor)
    (hd : c.cursor = c.data.length) :
    Always (recorded (runC (tailQ Rpm.queryPermutation inst w claim reads alpha gamma qc) c)) fun p ↦
      ∀ r, p.1 = some r → ∃ d3, ChainRun (LeanPcs.commitQueries p.2) (c.state ++ comBytes qc) d3 ∧
        r.2.data = c.data ++ comBytes qc ++ Pi2.Complete.Alg.tailBytes
          (Pi2.Complete.Alg.foldInputsOf inst.circuit w (Pi1.challengeOf (stateOf d3))) := by
  have h : Always (recorded ((Option.map fun p : Unit × Chan ↦ p.2.data) <$>
      runC (tailQ Rpm.queryPermutation inst w claim reads alpha gamma qc) c)) fun p ↦
      ∃ d3, ChainRun (LeanPcs.commitQueries p.2) (c.state ++ comBytes qc) d3 ∧
        p.1 = some (c.data ++ comBytes qc ++ Pi2.Complete.Alg.tailBytes
          (Pi2.Complete.Alg.foldInputsOf inst.circuit w (Pi1.challengeOf (stateOf d3)))) := by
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
reduction off the chain's states. -/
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

end Recursion.Complete

end
