module

public import VerifierCircuit.Proof.WalkSwitchForward
public import VerifierCircuit.Proof.KeccakUSponge

/-! # Switched steps with a check from an accepting stock run

A step with a check, such as the children of a GKR step, adds a copy, so it does not extend its start state and
`switched_forwardU` does not apply. Where the hint of the selector is zero, such a step runs from the empty proof with
hints that satisfy its checks (`HonestRun`). `switched_forwardHonest` takes this run in place of the recording with no
new copy. `readIf_select` is the selection of the sponge and the output after the step.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile

/-- A run of `f` from `t` whose hints satisfy each constraint, that keeps the earlier values and ends with `P`. -/
def HonestRun {α : Type} (s : Builder) (t : Transcript) (f : Walk α) (P : α × Transcript → Builder → Prop) : Prop :=
  ∃ r b, (f.run t).run s = some (r, b) ∧ Allocated b ∧ Honest b ∧ s.values.size ≤ b.values.size ∧
    (∀ w, Agrees w b → Agrees w s) ∧ P r b

theorem HonestRun.bind {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {P : α × Transcript → Builder → Prop} {Q : β × Transcript → Builder → Prop} (hf : HonestRun s t f P)
    (hg : ∀ a u b, Allocated b → Honest b → s.values.size ≤ b.values.size → (∀ w, Agrees w b → Agrees w s) →
      P (a, u) b → HonestRun b u (g a) Q) : HonestRun s t (f >>= g) Q := by
  obtain ⟨⟨a, u⟩, b, first, hb, honest, size, agrees, hp⟩ := hf
  obtain ⟨r, c, last, hc, honest', size', agrees', hq⟩ := hg a u b hb honest size agrees hp
  refine ⟨r, c, ?_, hc, honest', size.trans size', fun w hw => agrees w (agrees' w hw), hq⟩
  change ((f.run t).run s).bind _ = _
  rw [first]
  exact last

theorem HonestRun.pure {α : Type} {s : Builder} {t : Transcript} (hs : Allocated s) (honest : Honest s) (a : α)
    {P : α × Transcript → Builder → Prop} (h : P (a, t) s) : HonestRun s t (Pure.pure a) P :=
  ⟨(a, t), s, rfl, hs, honest, le_rfl, fun _ hw => hw, h⟩

theorem HonestRun.imp {α : Type} {s : Builder} {t : Transcript} {f : Walk α} {P Q : α × Transcript → Builder → Prop}
    (h : HonestRun s t f P) (imp : ∀ r b, P r b → Q r b) : HonestRun s t f Q :=
  let ⟨r, b, re, hb, honest, size, agrees, hp⟩ := h
  ⟨r, b, re, hb, honest, size, agrees, imp r b hp⟩

/-- A fact of each run joins the end facts. -/
theorem HonestRun.withRun {α : Type} {s : Builder} {t : Transcript} {f : Walk α} {P : α × Transcript → Builder → Prop}
    {Q : α × Transcript → Prop} (h : HonestRun s t f P) (q : ∀ r b, (f.run t).run s = some (r, b) → Q r) :
    HonestRun s t f (fun r b => P r b ∧ Q r) :=
  let ⟨r, b, re, hb, honest, size, agrees, hp⟩ := h
  ⟨r, b, re, hb, honest, size, agrees, hp, q r b re⟩

/-- A step with no new copy runs honestly from honest hints. -/
theorem HonestRun.ofReplay {α : Type} {s : Builder} {t : Transcript} {f : Walk α}
    {P : α × Transcript → Builder → Prop} (honest : Honest s) (h : Replay s (f.run t) P) : HonestRun s t f P := by
  obtain ⟨r, b, run, hb, e, hp⟩ := h
  exact ⟨r, b, run, hb, e.honest honest, e.size, fun _ hw => e.agrees hw, hp⟩

/-- A lifted recorder step with no new copy runs honestly, and its output reads at each assignment that agrees with
the hints. -/
theorem HonestRun.lift {α : Type} {s : Builder} {t : Transcript} {f : Build α} {B : α → Builder → Prop}
    {P : (Word → UInt64) → α → Prop} (honest : Honest s) (ht : Ready t s) (h : Replay s f B)
    (read : ∀ w, BaseWords w → Agrees w s → Reads w f (P w)) :
    HonestRun s t (liftM f) (fun r b => r.2 = t ∧ Ready t b ∧ B r.1 b ∧ ∀ w, Agrees w b → P w r.1) := by
  obtain ⟨a, b, run, hb, e, ha⟩ := h
  have honest' := e.honest honest
  refine ⟨(a, t), b, by simp [run], hb, honest', e.size, fun _ hw => e.agrees hw, rfl, ht.lift e, ha,
    fun w hw => ?_⟩
  have base : BaseWords w := ⟨(hw 1 hb.base).trans hb.one, (hw 0 (by have := hb.base; omega)).trans hb.zero⟩
  exact ((read w base (e.agrees hw)).read run (honest' w hw).1).2

/-- A check of two values that agree under the hints runs honestly. -/
theorem HonestRun.assertEq {s : Builder} {t : Transcript} (hs : Allocated s) (honest : Honest s) (ht : Ready t s)
    {a b : Val} (ha : ValBound a s) (hb : ValBound b s) (eq : eval (hints s) a = eval (hints s) b) :
    HonestRun s t (liftM (a.assertEq b)) (fun r c => r.2 = t ∧ Ready t c) := by
  obtain ⟨d, re, law⟩ := assertEq_replay hs ha hb eq
  refine ⟨((), t), d, by simp [re], law.allocated, fun w hw => ?_, law.size, fun _ hw => law.checks.agrees hw, rfl,
    Ready.grow ht law.size⟩
  have old := law.checks.agrees hw
  have prior := honest w old
  have raw := law.raw_write w hw prior.1
  have base : Base w := base_reads law.allocated hw
  exact ⟨raw, (law.copies w base.fields.1 raw).mpr
    ⟨prior.2, (eval_agrees ha old).trans (eq.trans (eval_agrees hb old).symm)⟩⟩

/-- A run of `readIf` that keeps the pending tags of the sponge selects the sponge and the output. They read as the
step where the selector reads one, and as `keep` and the sponge before the step where it reads zero. -/
theorem readIf_select {α β : Type} [Mux α] {Bound : α → Builder → Prop} {read : (Word → UInt64) → α → β}
    (checked : MuxChecked α Bound read) (replay : MuxReplay α Bound) {s c : Builder} {t v : Transcript} {sel : Val}
    {keep x : α} {step : Walk α} (c1 : sel ≠ .constant 1) (c0 : sel ≠ .constant 0)
    (run : ((Transcript.readIf sel step).run t).run s = some ((x, v), c)) (hc : Allocated c) (honest : Honest c)
    (size : s.values.size ≤ c.values.size) (ht : Ready t s) (hv : Ready v c) (hsel : ValBound sel s)
    (hkeep : Bound keep s) (hx : Bound x c) (tags : v.sponge.pending = t.sponge.pending) :
    ∃ z sp e, ((Transcript.switched sel keep step).run t).run s = some ((z, { v with sponge := sp }), e) ∧
      Allocated e ∧ Extends c e ∧ Ready { v with sponge := sp } e ∧ Bound z e ∧
      (t.sponge.pending = [] → sp.pending = []) ∧ ∀ w, Agrees w e →
        (eval w sel = 1 → read w z = read w x ∧ readSponge w sp = readSponge w v.sponge) ∧
        (eval w sel = 0 → read w z = read w keep ∧ readSponge w sp = readSponge w t.sponge) := by
  have hselc := valBound_grow hsel size
  have old : Ready t c := Ready.grow ht size
  obtain ⟨sp, d, sr, hd, cd, hsp⟩ := sponge_replay hc hselc hv old (by rw [tags])
  obtain ⟨z, e, zr, he, de, hz⟩ := replay hd (valBound_grow hselc cd.size) (checked.grow hx cd.size)
    (checked.grow hkeep (size.trans cd.size))
  have honest_d := cd.honest honest
  have honest_e := de.honest honest_d
  refine ⟨z, sp, e, ?_, he, cd.trans de, MuxChecked.sponge.grow hsp de.size, hz, (Mux.sponge_run sr).2.1,
    fun w hw => ?_⟩
  · rw [switched_run_eq c1 c0]
    simp [StateT.run_bind, run, sr, zr]
  have base (b : Builder) (hb : Allocated b) (hw : Agrees w b) : BaseWords w :=
    ⟨(hw 1 hb.base).trans hb.one, (hw 0 (by have := hb.base; omega)).trans hb.zero⟩
  have out := ((checked.checked hd (valBound_grow hselc cd.size) (checked.grow hx cd.size)
    (checked.grow hkeep (size.trans cd.size))).check zr).2.2.2 w (base e he hw) (honest_e w hw)
  have sponge := ((MuxChecked.sponge.checked hc hselc hv old).check sr).2.2.2 w (base d hd (de.agrees hw))
    (honest_d w (de.agrees hw))
  exact ⟨fun one => ⟨out.2.1 one, sponge.2.1 one⟩, fun zero => ⟨out.2.2 zero, sponge.2.2 zero⟩⟩

/-- A switched step from a clear sponge replays its step where the hint of the selector is one. Where the hint is
zero, the stock program gives the value `y₀` of `keep`, the step runs honestly from the empty proof, and the walk
continues with the stock state, the cursor and the sponge before the step. The step may add checks. -/
theorem switched_forwardHonest {α β : Type} [Mux α] {Bound : α → Builder → Prop} {read : (Word → UInt64) → α → β}
    (checked : MuxChecked α Bound read) (replay : MuxReplay α Bound) {s : Builder} {t : Transcript} {sel : Val}
    {keep : α} {y₀ : β} {step : Walk α} {p : VerifierProgram β} (empty : t.sponge.pending = [])
    (hsel : ValBound sel s) (hkeep : Bound keep s) (named : NamedValue s read keep y₀)
    (bool : eval (hints s) sel = 0 ∨ eval (hints s) sel = 1) (clear : SpongeRuns step Clear Clear)
    (on : eval (hints s) sel = 1 → ForwardU s t step p Bound (fun w x y => read w x = y))
    (off : eval (hints s) sel = 0 → Allocated s → Ready t s → Honest s →
      HonestRun s { t with cursor := { proof := [] }, reads := false } step (fun r b => Ready r.2 b ∧ Bound r.1 b))
    (grows : Appends step) :
    ForwardU s t (Transcript.switched sel keep step) (if eval (hints s) sel = 1 then p else pure y₀) Bound
      (fun w a y => read w a = y) := by
  by_cases c1 : sel = .constant 1
  · subst c1
    rw [switched_one, eval_constant, ite_eq_left rfl]
    exact on (eval_constant _ 1)
  by_cases c0 : sel = .constant 0
  · subst c0
    rw [switched_zero, eval_constant, ite_eq_right zero_ne_one]
    exact ForwardU.pure keep y₀ hkeep named
  have reads (w : Word → UInt64) (hw : Agrees w s) : eval w sel = eval (hints s) sel := eval_agrees hsel hw
  rcases bool with zero | one
  · rw [ite_eq_right (by rw [zero]; exact zero_ne_one)]
    constructor
    intro q q' y sync run
    cases run
    obtain ⟨⟨x, v⟩, c, re, hc, honest, size, agrees, hv, hx⟩ := off zero sync.allocated sync.ready sync.honest
    obtain ⟨cells, units, hfront, hunits, inside⟩ := grows.run re
    have rr : ((Transcript.readIf sel step).run t).run s = some ((x, { v with
        cursor := t.cursor, reads := t.reads, units := v.units.push (t.front.size, v.front.size, sel) }), c) := by
      rw [readIf_run]
      simp only [show sel.assigned (s.values[·]!) = 0 from zero, zero_ne_one, ↓reduceIte, re, Option.map_some]
    obtain ⟨z, sp, e, run, he, ce, hu, hz, -, law⟩ := readIf_select checked replay c1 c0 rr hc honest size sync.ready hv
      hsel hkeep hx ((clear.run re ⟨empty, sync.ready.2⟩).1.trans empty.symm)
    have sel_zero (w : Word → UInt64) (hw : Agrees w e) : eval w sel = 0 := by
      rw [reads w (agrees w (ce.agrees hw)), zero]
    refine ⟨z, _, e, run, ⟨size.trans ce.size, fun w hw => agrees w (ce.agrees hw), rfl, cells,
      units ++ [(t.front.size, v.front.size, sel)], hfront, by simp [hunits], push_inside sel inside, fun w hw => ?_⟩,
      ⟨he, hu, ce.honest honest, sync.proof, sync.live, fun w hw => ?_⟩, hz,
      fun w hw => ((law w hw).2 (sel_zero w hw)).1.trans (named w (agrees w (ce.agrees hw)))⟩
    · rw [front_size_append hfront, activeWords_off w units _ cells sel (by rw [sel_zero w hw]; exact zero_ne_one)]
      rfl
    · rw [((law w hw).2 (sel_zero w hw)).2]
      exact sync.sponge w (agrees w (ce.agrees hw))
  · rw [ite_eq_left one]
    constructor
    intro q q' y sync run
    obtain ⟨a, u, b, re, pre, sync', ha, hr⟩ := (on one).replay sync run
    have rr : ((Transcript.readIf sel step).run t).run s =
        some ((a, { u with units := u.units.push (t.front.size, u.front.size, sel) }), b) := by
      rw [readIf_run]
      simp only [show sel.assigned (s.values[·]!) = 1 from one, ↓reduceIte, re]
      rfl
    obtain ⟨z, sp, e, run, he, be, hu, hz, -, law⟩ := readIf_select checked replay c1 c0 rr sync'.allocated
      sync'.honest pre.size sync.ready sync'.ready hsel hkeep ha
      ((clear.run re ⟨empty, sync.ready.2⟩).1.trans empty.symm)
    have sel_one (w : Word → UInt64) (hw : Agrees w e) : eval w sel = 1 := by
      rw [reads w (pre.agrees w (be.agrees hw)), one]
    obtain ⟨cells, units, hfront, hunits, inside, bytes⟩ := pre.bytes
    refine ⟨z, _, e, run, ⟨pre.size.trans be.size, fun w hw => pre.agrees w (be.agrees hw), pre.reads, cells,
      units ++ [(t.front.size, u.front.size, sel)], hfront, by simp [hunits], push_inside sel inside, fun w hw => ?_⟩,
      ⟨he, hu, be.honest sync'.honest, sync'.proof, sync'.live, fun w hw => ?_⟩, hz,
      fun w hw => ((law w hw).1 (sel_one w hw)).1.trans (hr w (be.agrees hw))⟩
    · rw [activeWords_one w units _ (sel_one w hw)]
      exact bytes w (be.agrees hw)
    · rw [((law w hw).1 (sel_one w hw)).2]
      exact sync'.sponge w (be.agrees hw)

/-- A stock program that maps the result of `p` is replayed by the replay of `p`. -/
theorem ForwardU.unmap {α β γ : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {g : β → γ} {B : α → Builder → Prop} {R : (Word → UInt64) → α → γ → Prop} (h : ForwardU s t f (g <$> p) B R) :
    ForwardU s t f p B (fun w a y => R w a (g y)) := by
  constructor
  intro q q' y sync run
  have mapped : stockRun (g <$> p) q = some (g y, q') := by
    change stockRun (p >>= fun x => Pure.pure (g x)) q = _
    rw [stockRun_bind, run]
    rfl
  exact h.replay sync mapped

end VerifierCircuit.Proof
