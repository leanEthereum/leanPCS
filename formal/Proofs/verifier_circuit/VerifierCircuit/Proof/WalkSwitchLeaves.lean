module

public import VerifierCircuit.Proof.WalkSwitch
public import Spec.VerifierCircuit.Universal.Transcript
import LeanVM.Protocol.OpenPruned
import Batteries.Control.Lemmas

/-! # The scalar read with padding

`Transcript.nextScalarOr` runs as `nextScalar` where the transcript reads proof bytes (`nextScalarOr_of_reads`).
Inside an inactive switched step it pushes three free words with the padding to the front words and observes them.
The stock program reads the three front words as `readScalar` at each transcript (`nextScalarOr_stock`), the read
records as `nextScalar` does (`nextScalarOr_stage`) and keeps the units (`KeepsUnits.nextScalarOr`), so it is a checked
walk over the active front words (`nextScalarOr_at`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile (takeScalar_toBytes_append)

/-- The read inside an inactive switched step. -/
def padRead (padding : E) : Walk Val := do
  let ws ← (words padding).mapM fun limb => do
    let w ← Word.free limb
    modify fun t => { t with front := t.front.push w }
    return w
  pure (Val.fromLimbs ws)

/-- The scalar read with padding reads proof words or pads, then observes the value. -/
theorem nextScalarOr_split (padding : E) : Transcript.nextScalarOr padding = do
    let t ← get
    let v ← (if t.reads then Transcript.next else padRead padding)
    Transcript.observe v
    return v := by
  unfold Transcript.nextScalarOr padRead
  congr 1
  funext t
  split <;> simp only [bind_assoc, pure_bind]

private theorem nextScalarOr_run (padding : E) (t : Transcript) :
    (Transcript.nextScalarOr padding).run t = (do
      let v ← (if t.reads then Transcript.next else padRead padding)
      Transcript.observe v
      return v).run t := by
  rw [nextScalarOr_split]
  rfl

private theorem pad_run (padding : E) (t : Transcript) (s : Builder) :
    ((padRead padding).run t).run s = (((words padding).mapM Word.free).run s).map fun (ws, b) =>
      ((Val.fromLimbs ws, { t with front := t.front ++ ws.toArray }), b) := by
  simp [padRead, words, mapM_three, Word.free, StateT.run_bind, ← Array.append_singleton, Array.append_assoc]

/-- Where the transcript reads proof bytes, the scalar read with padding runs as `nextScalar`. -/
theorem nextScalarOr_of_reads (padding : E) {t : Transcript} (h : t.reads = true) :
    (Transcript.nextScalarOr padding).run t = Transcript.nextScalar.run t := by
  rw [nextScalarOr_run, h]
  rfl

/-- The scalar read with padding keeps the units and the reads flag. -/
theorem KeepsUnits.nextScalarOr (padding : E) : KeepsUnits (Transcript.nextScalarOr padding) := by
  have keepsGet : KeepsUnits (get : Walk Transcript) :=
    ⟨fun run => by cases run; exact ⟨rfl, rfl, List.prefix_refl _⟩⟩
  have keepsPad : KeepsUnits (padRead padding) := by
    refine ⟨fun {s b t u a} run => ?_⟩
    rw [pad_run] at run
    obtain ⟨⟨ws, c⟩, -, e⟩ := Option.map_eq_some_iff.mp run
    cases e
    exact ⟨rfl, rfl, by simp⟩
  rw [nextScalarOr_split]
  refine keepsGet.bind fun t => (?_ : KeepsUnits (if t.reads then _ else _)).bind fun v =>
    (KeepsUnits.observe v).bind fun _ => KeepsUnits.pure v
  split
  · exact KeepsUnits.next
  · exact keepsPad

/-- Three new front words that read as a scalar, then its observation, read as `readScalar`. -/
private theorem observed_stock (w : Spec.VerifierCircuit.Word → UInt64) (base : BaseWords w) {first : Walk Val}
    {t : Transcript}
    (h : Reads w (first.run t) (fun (v, u) => ∃ xs, u.front.toList = t.front.toList ++ xs ∧ u.sponge = t.sponge ∧
      frontBytes w xs = (eval w v).toBytes)) :
    Reads w ((do let v ← first; Transcript.observe v; return v).run t)
      (fun (a, u) => FrontRun w t u VerifierProgram.readScalar (eval w a)) := by
  rw [StateT.run_bind]
  apply h.bind (Q := fun vu aq => aq.1 = vu.1 ∧ aq.2.front = vu.2.front ∧ vu.2.sponge.ground = none ∧
    readSponge w aq.2.sponge = Id.run (absorb (m := Id) keccakF1600 (readSponge w vu.2.sponge) (eval w vu.1) dsObserve))
  · rintro ⟨v, u⟩
    rw [StateT.run_bind]
    apply (observe_read w base.zero base.oneExt v u).bind (fun p => Reads.pure w _ (P := (· = (v, p.2))) rfl)
    rintro ⟨_, q⟩ _ h rfl
    exact ⟨rfl, h⟩
  · rintro ⟨v, u⟩ ⟨a, q⟩ ⟨xs, hxs, hs, hb⟩ ⟨rfl, hq, hg, ha⟩
    refine ⟨xs, [eval w a], (congrArg Array.toList hq).trans hxs, fun rest roots log => ?_⟩
    rw [hs] at hg ha
    simp only [stockRun, stockState, VerifierProgram.readScalar, run, hb, takeScalar_toBytes_append]
    have ground : (readSponge w t.sponge).ground = none := by simp [readSponge, hg]
    simp only [ground, bind]
    rw [ha]
    rfl

private theorem pad_prefix (w : Spec.VerifierCircuit.Word → UInt64) (padding : E) (t : Transcript) :
    Reads w ((padRead padding).run t) (fun (v, u) => ∃ xs, u.front.toList = t.front.toList ++ xs ∧
      u.sponge = t.sponge ∧ frontBytes w xs = (eval w v).toBytes) := by
  refine ⟨fun {s x q} run hq => ?_⟩
  rw [pad_run] at run
  obtain ⟨⟨ws, c⟩, frees, e⟩ := Option.map_eq_some_iff.mp run
  cases e
  refine ⟨((frees_emits w _ frees).mp hq).1, ws.toList, by rw [Array.toList_append]; rfl, rfl, ?_⟩
  obtain ⟨a, b, c, e⟩ := List.length_eq_three.mp ws.length_toList
  obtain rfl : ws = #v[a, b, c] := Vector.toList_inj.mp e
  simp [frontBytes, eval, Val.fromLimbs, readExt, E.toBytes, E.limb, K.toBytes]

/-- The stock program reads the scalar read with padding as `readScalar`, at each transcript. -/
theorem nextScalarOr_stock (w : Word → UInt64) (h : BaseWords w) (padding : E) :
    WalkReads w (Transcript.nextScalarOr padding) VerifierProgram.readScalar (eval w) := by
  intro t
  rw [nextScalarOr_run]
  refine observed_stock w h ?_
  split
  · exact next_prefix w t
  · exact pad_prefix w padding t

/-- A read with a bounded value that keeps the sponge, then its observation, records as `nextScalar`. -/
private theorem observed_stage {s : Builder} {t : Transcript} {first : Walk Val} (ht : Ready t s)
    (h : Replay s (first.run t) (fun (v, u) b => ValBound v b ∧ u.sponge = t.sponge)) :
    Stage s t (do let v ← first; Transcript.observe v; return v) ValBound := by
  unfold Stage
  rw [StateT.run_bind]
  apply h.bind
  rintro ⟨v, u⟩ b hb e ⟨hv, hp⟩
  simp only [Transcript.observe, StateT.run_bind, StateT.run_get, StateT.run_monadLift, StateT.run_set,
    StateT.run_pure, pure_bind, bind_assoc]
  apply (absorb_replay hb (by rw [hp]; exact ht.1.lift e) hv 1 (by rw [hp]; exact ht.2)).bind
  intro p q hq eq h
  exact Replay.pure hq ⟨h, hv.lift eq⟩

/-- The scalar read with padding records as `nextScalar`. -/
theorem nextScalarOr_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (padding : E) :
    Stage s t (Transcript.nextScalarOr padding) ValBound := by
  unfold Stage
  rw [nextScalarOr_run]
  refine observed_stage ht ?_
  split
  · exact (next_replay hs t).imp fun _ _ _ _ h => ⟨h.1, h.2.1⟩
  · obtain ⟨ws, c, run, hc, sc, named, -⟩ := frees_replay (words padding) hs
    exact ⟨_, c, by rw [pad_run, run]; rfl, hc, sc, fun x e => by cases e; exact named, rfl⟩

end VerifierCircuit.Proof
