module

public import VerifierCircuit.Proof.FinishWhirUClassesQueriesWindows
import VerifierCircuit.Proof.FinishUPortsSizes
import VerifierCircuit.Proof.ComposePinsUQuiet
import Batteries.Control.Lemmas

/-! # Copy classes of the WHIR query slots of a range

A selection by a one-hot among data values with no offset is a data value with no offset (`computed_select`). The query
slots of a level keep the classes of the input words and a ready queue, and each slot is a data value with no offset,
for any hints, where the level has one tree height or several of at least two bits (`queriesU_classes`). This is the
twin of `computed_queries`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Level)
attribute [local instance] growthInvariant

private theorem addTo_firsts (entry value : Val) : ∀ d : List (Val × Val),
    BuildReturns (OneHot.addTo d entry value) (fun d' => ∀ p ∈ d', p.1 = value ∨ p.1 ∈ d.map Prod.fst)
  | [] => by unfold OneHot.addTo; exact .pure (by simp)
  | (v, sum) :: rest => by
    unfold OneHot.addTo
    split
    · rename_i e
      exact BuildReturns.skip _ fun _ => .pure fun p m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact .inl e
        · exact .inr (List.mem_map_of_mem (f := Prod.fst) (.tail _ m))
    · exact (addTo_firsts entry value rest).bind fun d' h => .pure fun p m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact .inr (by simp)
        · exact (h p m).imp_right fun m' => List.mem_cons_of_mem _ m'

/-- A fold whose steps keep data values with no offset gives a data value with no offset. -/
theorem computed_foldlM {α : Type} (f : Val → α → Build Val) {s : Builder} :
    ∀ (xs : List α) {b t : Builder} {init v : Val}, ForestReady b → RecordingGrowth s b →
    DataValue b init ∧ init.offset = 0 →
    (∀ x ∈ xs, ∀ {a c e u}, ForestReady c → RecordingGrowth s c → DataValue c a ∧ a.offset = 0 →
      (f a x).run c = some (u, e) → RecordingGrowth c e ∧ DataValue e u ∧ u.offset = 0) →
    (xs.foldlM f init).run b = some (v, t) → DataValue t v ∧ v.offset = 0
  | [], _, _, _, _, _, _, hi, _, run => by cases run; exact hi
  | x :: xs, b, t, init, v, hb, gb, hi, step, run => by
    rw [List.foldlM_cons, StateT.run_bind] at run
    obtain ⟨⟨a, c⟩, first, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨g, ha⟩ := step x (by simp) hb gb hi first
    exact computed_foldlM f xs (g.forest hb) (growthInvariant.trans gb g) ha (fun y m => step y (.tail _ m)) rest

private theorem selectRun {o : OneHot} {values : List Val} {s : Builder} (hs : ForestReady s)
    (hv : ∀ a ∈ values, DataValue s a ∧ a.offset = 0) :
    InputRun s (o.select values) (fun v b => DataValue b v ∧ v.offset = 0) := by
  unfold OneHot.select
  refine (InputRun.quiet hs (keepPorts_guard _) (Pins.Quietly.guard _) (P := fun _ b => RecordingGrowth s b)
    fun r => (keepPorts_guard _).eq r).bind fun _ b _ g => ?_
  have hb := g.forest hs
  cases values with
  | nil => exact ⟨fun r => by simp [StateT.run_failure, Option.failure_eq_none] at r⟩
  | cons first rest =>
    dsimp only
    split
    · exact .pure ⟨(hv first (by simp)).1.grow hs g, (hv first (by simp)).2⟩
    have firsts : BuildReturns ((o.entries.zip (first :: rest)).foldlM (fun d x => OneHot.addTo d x.1 x.2) [])
        (fun d => ∀ p ∈ d, p.1 ∈ first :: rest) := BuildReturns.fold (by simp) fun x mx d hd =>
      (addTo_firsts x.1 x.2 d).imp fun d' h p m => (h p m).elim (fun e => e ▸ (List.of_mem_zip mx).2) fun m' => by
        obtain ⟨q, mq, e⟩ := List.mem_map.mp m'; exact e ▸ hd q mq
    refine (InputRun.quiet hb (keepPorts_fold (m := Build) _ _ fun _ _ => OneHot.addTo_ports _ _ _)
      (Pins.Quietly.fold _ _ fun _ _ => Pins.OneHot.addTo_quiet _ _ _) fun r => firsts.run r).bind
      fun d c gc hd => ?_
    have hc := gc.forest hb
    refine InputRun.quiet hc (keepPorts_fold (m := Build) _ _ fun _ _ => ?_)
      (Pins.Quietly.fold _ _ fun _ _ => Pins.Quietly.bind (Pins.Val.mul_quiet _ _) fun _ => Pins.Val.add_quiet _ _)
      fun r => computed_foldlM _ _ hc (growthInvariant.refl c) ⟨ComputedVal.none rfl, rfl⟩ ?_ r
    · exact PortActions.bind (KeepsPorts.mul _ _) fun _ => KeepsPorts.add _ _
    rintro ⟨value, sum⟩ m a e e' u he ge ⟨ha, za⟩ r
    obtain ⟨hval, zval⟩ := hv value (hd _ (List.mem_filter.mp m).1)
    have all := growthInvariant.trans g (growthInvariant.trans gc ge)
    rw [StateT.run_bind] at r
    obtain ⟨⟨p, c'⟩, product, r⟩ := Option.bind_eq_some_iff.mp r
    have g₃ := (KeepsPorts.mul sum value).eq product
    have g₄ := (KeepsPorts.add a p).eq r
    have hp := computed_mul_right zval (hval.grow hs all) product
    exact ⟨growthInvariant.trans g₃ g₄, computed_add (ha.grow he g₃) hp r,
      (add_zero_offsets _ _ za ((mul_offset_zero _ _ (.inr zval)).run product)).run r⟩

/-- A selection by a one-hot among data values with no offset is a data value with no offset. -/
theorem computed_select {o : OneHot} {values : List Val} {s t : Builder} {v : Val} (hs : ForestReady s)
    (hv : ∀ a ∈ values, DataValue s a ∧ a.offset = 0) (run : (o.select values).run s = some (v, t)) :
    DataValue t v ∧ v.offset = 0 :=
  ((selectRun hs hv).run run).2.2

private theorem slotsOf_classes (level : Level) {windows : List (List Val)} {s : Builder} (hs : ForestReady s)
    (hw : ∀ w ∈ windows, ∀ v ∈ w, DataValue s v ∧ v.offset = 0) :
    InputRun s (slotsOf level windows) (fun qs b => ∀ q ∈ qs, DataValue b q ∧ q.offset = 0) := by
  have slot (j : Nat) {b : Builder} (hb : ForestReady b) (g : RecordingGrowth s b) :
      InputRun b (level.height.select (windows.map fun w => w.getD j (.constant 0)))
        (fun v c => DataValue c v ∧ v.offset = 0) :=
    InputRun.quiet hb (OneHot.select_ports _ _) (Pins.OneHot.select_quiet _ _) fun r => computed_select hb
      (fun a m => by
        obtain ⟨w, mw, rfl⟩ := List.mem_map.mp m
        rw [List.getD_eq_getElem?_getD]
        cases e : w[j]? with
        | none => exact ⟨ComputedVal.none rfl, rfl⟩
        | some x => exact ⟨(hw w mw x (List.mem_of_getElem? e)).1.grow hs g, (hw w mw x (List.mem_of_getElem? e)).2⟩) r
  unfold slotsOf
  refine (slot 0 hs (growthInvariant.refl s)).bind fun f b g ⟨hf, zf⟩ => ?_
  have hb := g.forest hs
  refine (InputRun.mapM _ _ (fun v c => DataValue c v ∧ v.offset = 0) hb (fun h hc gc => ⟨h.1.grow hc gc, h.2⟩)
    fun x _ c hc gc => ?_).bind fun rest e ge hr => .pure fun q m => ?_
  · obtain ⟨active, j⟩ := x
    refine (slot j hc (growthInvariant.trans g gc)).bind fun y d gd ⟨hy, zy⟩ => ?_
    exact InputRun.quiet (gd.forest hc) (mux_ports _ _ _) (Pins.mux_quiet _ _ _) fun r =>
      computed_mux (gd.forest hc) hy zy ((hf.grow hb gc).grow hc gd) zf r
  · rcases List.mem_cons.mp m with rfl | m
    · exact ⟨hf.grow hb ge, zf⟩
    · exact hr q m

private theorem sampleWindows_classes (first : Val) (level : Level) {s : Builder} {tr : Transcript}
    (hs : ForestReady s) (queue : QueueReady tr.sponge) (clear : tr.sponge.ground = none) (hf : DataValue s first)
    (depth : level.counts.length ≤ 1 ∨ 2 ≤ level.height.low) :
    InputWalk s tr (sampleWindows first level) (fun ws u b => RecordingGrowth s b ∧ QueueReady u.sponge ∧
      u.sponge.ground = none ∧ ∀ w ∈ ws, ∀ v ∈ w, DataValue b v ∧ v.offset = 0) := by
  have heights : (heightsOf level).length ≤ 1 ∨ ∀ h ∈ heightsOf level, 2 ≤ h.1 := by
    rcases depth with short | low
    · exact .inl (by simp only [heightsOf, List.length_zip, List.length_range', min_self]; exact short)
    · refine .inr fun h m => ?_
      obtain ⟨i, -, e⟩ := List.mem_range'.mp (List.of_mem_zip m).1
      omega
  unfold sampleWindows
  refine InputWalk.loop _ _ _ _ hs ⟨growthInvariant.refl s, queue, clear, by simp⟩ ?_
  rintro ⟨sel, i⟩ - windows u b hb ⟨g, q, c, hw⟩
  refine InputWalk.imp (P := fun out v t => ∃ ws, out = .yield ws ∧ RecordingGrowth s t ∧ QueueReady v.sponge ∧
    v.sponge.ground = none ∧ ∀ w ∈ ws, ∀ v ∈ w, DataValue t v ∧ v.offset = 0) ?_
    fun _ _ _ _ ⟨ws, e, h⟩ => by subst e; exact h
  have rest (sample : Val) {u' : Transcript} {b' : Builder} (hb' : ForestReady b') (g' : RecordingGrowth s b')
      (hd : DataValue b' sample) (q' : QueueReady u'.sponge) (c' : u'.sponge.ground = none)
      (hw' : ∀ w ∈ windows, ∀ v ∈ w, DataValue b' v ∧ v.offset = 0) :
      InputWalk b' u' (do return ForInStep.yield (← liftM (addWindows (heightsOf level) i sample windows)))
        (fun out v t => ∃ ws, out = .yield ws ∧ RecordingGrowth s t ∧ QueueReady v.sponge ∧
          v.sponge.ground = none ∧ ∀ w ∈ ws, ∀ v ∈ w, DataValue t v ∧ v.offset = 0) :=
    (InputWalk.ofRun (addWindows_classes _ i hb' hd hw' heights)).bind fun ws v t gt ⟨e, h⟩ => by
      subst e; exact InputWalk.pure ⟨ws, rfl, growthInvariant.trans g' gt, q', c', h⟩
  dsimp only
  split
  · rw [pure_bind]; exact rest first hb g (hf.grow hs g) q c hw
  · refine (switchedSample_classes sel hb q c).bind fun sample u' b' g' ⟨hd, _, q', c'⟩ => ?_
    exact rest sample (g'.forest hb) (growthInvariant.trans g g') hd q' c'
      fun w m v mv => ⟨(hw w m v mv).1.grow hb g', (hw w m v mv).2⟩

/-- The query slots of a level keep the classes of the input words and a ready queue with no retained challenge, and
each slot is a data value with no offset, for any hints. The first sample is a data value, and the level has one tree
height or several of at least two bits. -/
theorem queriesU_classes (first : Val) (level : Level) {s : Builder} {tr : Transcript} (hs : ForestReady s)
    (queue : QueueReady tr.sponge) (clear : tr.sponge.ground = none) (hf : DataValue s first)
    (depth : level.counts.length ≤ 1 ∨ 2 ≤ level.height.low) :
    InputWalk s tr (Universal.Whir.queries first level)
      (fun qs u b => QueueReady u.sponge ∧ u.sponge.ground = none ∧ ∀ q ∈ qs, DataValue b q ∧ q.offset = 0) := by
  rw [queriesU_eq]
  refine (sampleWindows_classes first level hs queue clear hf depth).bind fun ws u b g ⟨_, q, c, hw⟩ => ?_
  exact (InputWalk.ofRun (slotsOf_classes level (g.forest hs) hw)).imp fun _ _ _ _ ⟨e, h⟩ => by
    subst e; exact ⟨q, c, h⟩

end VerifierCircuit.Proof
