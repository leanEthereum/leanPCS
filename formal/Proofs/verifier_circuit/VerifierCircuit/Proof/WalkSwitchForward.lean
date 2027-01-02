module

public import VerifierCircuit.Proof.WalkSwitchLeaves
public import VerifierCircuit.Proof.WalkForwardSumcheck

/-! # Switched steps from an accepting stock run

`ForwardU` is `Forward` over the active front words. A present `Forward` lemma carries over to a walk with no
switched step (`Forward.toU`). Where the hint of its selector is one, a switched step replays its step. Where the hint
is zero, its stock program does nothing, its step records from the empty proof, and its words are no proof words
(`switched_forwardU`). The scalar read with padding replays `readScalar` where the transcript reads proof bytes
(`nextScalarOr_forward`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- `ForwardPrefix` over the active front words. The reads flag stays. -/
structure ForwardPrefixU (s : Builder) (t : Transcript) (b : Builder) (u : Transcript) : Prop where
  size : s.values.size ≤ b.values.size
  agrees : ∀ w, Agrees w b → Agrees w s
  reads : u.reads = t.reads
  bytes : ∃ cells units, u.front.toList = t.front.toList ++ cells ∧ u.units.toList = t.units.toList ++ units ∧
    (∀ x ∈ units, t.front.size ≤ x.1 ∧ x.2.1 ≤ u.front.size) ∧
    ∀ w, Agrees w b → t.cursor.proof = frontBytes w (activeWords w units t.front.size cells) ++ u.cursor.proof

/-- Two prefixes in a row are one prefix. -/
theorem ForwardPrefixU.trans {s b d : Builder} {t u v : Transcript} (a : ForwardPrefixU s t b u)
    (c : ForwardPrefixU b u d v) : ForwardPrefixU s t d v := by
  obtain ⟨xs, us, hu, hus, rus, bu⟩ := a.bytes
  obtain ⟨ys, vs, hv, hvs, rvs, bv⟩ := c.bytes
  have su := front_size_append hu
  have sv := front_size_append hv
  refine ⟨a.size.trans c.size, fun w hw => a.agrees w (c.agrees w hw), c.reads.trans a.reads, xs ++ ys, us ++ vs,
    by simp [hv, hu], by simp [hvs, hus], fun x hx => ?_, fun w hw => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact ⟨(rus x hx).1, (rus x hx).2.trans (by omega)⟩
    · exact ⟨(by omega : t.front.size ≤ u.front.size).trans (rvs x hx).1, (rvs x hx).2⟩
  rw [activeWords_append w (fun x hx => su ▸ (rus x hx).2) (fun x hx => su ▸ (rvs x hx).1), ← su,
    bu w (c.agrees w hw), bv w hw]
  simp [frontBytes]

/-- A builder that extends the start, at the same transcript, is a prefix with no front word. -/
theorem ForwardPrefixU.same {s b : Builder} (e : Extends s b) (t : Transcript) : ForwardPrefixU s t b t :=
  ⟨e.size, fun _ h => e.agrees h, rfl, [], [], by simp, by simp, by simp,
    fun _ _ => by simp [activeWords_nil, frontBytes]⟩

/-- `Forward` over the active front words. -/
structure ForwardU {α β : Type} (s : Builder) (t : Transcript) (f : Walk α) (p : VerifierProgram β)
    (B : α → Builder → Prop) (R : (Word → UInt64) → α → β → Prop) : Prop where
  replay : ∀ {q q' y}, Synchronized s t q → stockRun p q = some (y, q') →
    ∃ a u b, (f.run t).run s = some ((a, u), b) ∧ ForwardPrefixU s t b u ∧ Synchronized b u q' ∧ B a b ∧
      ∀ w, Agrees w b → R w a y

/-- A present `Forward` lemma of a walk with no switched step holds over the active front words. -/
theorem Forward.toU {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {p : VerifierProgram β}
    {B : α → Builder → Prop} {R : (Word → UInt64) → α → β → Prop} (h : Forward s t f p B R) (keeps : KeepsUnits f) :
    ForwardU s t f p B R := by
  constructor
  intro q q' y sync run
  obtain ⟨a, u, b, re, pre, sync', ha, hr⟩ := h.replay sync run
  obtain ⟨units, reads, -⟩ := keeps.run re
  obtain ⟨xs, hx, bx⟩ := pre.bytes
  exact ⟨a, u, b, re, ⟨pre.size, pre.agrees, reads, xs, [], hx, by simp [units], by simp,
    fun w hw => (activeWords_nil w _ xs).symm ▸ bx w hw⟩, sync', ha, hr⟩

/-- `ForwardU.bind` where the continuation also has the run of the first walk. -/
theorem ForwardU.bindRun {α β γ δ : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {p : VerifierProgram γ} {k : γ → VerifierProgram δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {R : (Word → UInt64) → α → γ → Prop} {S : (Word → UInt64) → β → δ → Prop} (hf : ForwardU s t f p B R)
    (hg : ∀ a u b z, (f.run t).run s = some ((a, u), b) → ForwardPrefixU s t b u → B a b →
      (∀ w, Agrees w b → R w a z) → ForwardU b u (g a) (k z) C S) :
    ForwardU s t (f >>= g) (p >>= k) C S := by
  constructor
  intro q q' y sync run
  rw [stockRun_bind] at run
  obtain ⟨⟨z, mid⟩, left, right⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨a, u, b, first, pref, sync', ha, names⟩ := hf.replay sync left
  obtain ⟨v, tr, d, last, ext, sync'', hv, good⟩ := (hg a u b z first pref ha names).replay sync' right
  refine ⟨v, tr, d, ?_, pref.trans ext, sync'', hv, good⟩
  change ((f.run t).run s).bind _ = _
  rw [first]
  exact last

/-- A walk and its continuation replay a stock program and its continuation. -/
theorem ForwardU.bind {α β γ δ : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {p : VerifierProgram γ} {k : γ → VerifierProgram δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {R : (Word → UInt64) → α → γ → Prop} {S : (Word → UInt64) → β → δ → Prop} (hf : ForwardU s t f p B R)
    (hg : ∀ a u b z, ForwardPrefixU s t b u → B a b → (∀ w, Agrees w b → R w a z) → ForwardU b u (g a) (k z) C S) :
    ForwardU s t (f >>= g) (p >>= k) C S := hf.bindRun fun a u b z _ => hg a u b z

/-- A pure walk replays a pure stock program. -/
theorem ForwardU.pure {α β : Type} {s : Builder} {t : Transcript} (a : α) (y : β) {B : α → Builder → Prop}
    {R : (Word → UInt64) → α → β → Prop} (ha : B a s) (h : ∀ w, Agrees w s → R w a y) :
    ForwardU s t (pure a) (Pure.pure y) B R := (Forward.pure a y ha h).toU (KeepsUnits.pure a)

/-- A lifted recorder step replays a pure stock program. -/
theorem ForwardU.lift {α β : Type} {s : Builder} {t : Transcript} (f : Build α) (y : β) {B : α → Builder → Prop}
    {R : (Word → UInt64) → α → β → Prop} (recd : Allocated s → Replay s f B)
    (read : ∀ w, BaseWords w → Agrees w s → Reads w f (fun a => R w a y)) :
    ForwardU s t (liftM f) (Pure.pure y) B R := (Forward.lift f y recd read).toU (KeepsUnits.lift f)

/-- A lifted recorder step whose output reads as `z`, then a continuation that has this value. -/
theorem ForwardU.recordValue {α β γ δ : Type} {s : Builder} {t : Transcript} {f : Build α} {g : α → Walk β}
    {z : γ} {p : VerifierProgram δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {value : (Word → UInt64) → α → γ} {R : (Word → UInt64) → β → δ → Prop}
    (hf : ForwardU s t (liftM f) (Pure.pure z) B (fun w a y => value w a = y))
    (hg : ∀ a u b, ForwardPrefixU s t b u → B a b → NamedValue b value a z → ForwardU b u (g a) p C R) :
    ForwardU s t (liftM f >>= g) p C R := by
  constructor
  intro q q' y sync run
  obtain ⟨a, u, b, step, pre, mid, bound, names⟩ := hf.replay (q' := q) sync rfl
  obtain ⟨v, tr, d, rest, pref, out, bv, val⟩ := (hg a u b pre bound names).replay mid run
  refine ⟨v, tr, d, ?_, pre.trans pref, out, bv, val⟩
  change ((((liftM f : Walk α).run t).run s).bind _) = _
  rw [step]
  exact rest

/-- A lifted recorder step whose output reads as `z` keeps the transcript, then a continuation that has the value. -/
theorem ForwardU.recordKeep {α β γ δ : Type} {s : Builder} {t : Transcript} {f : Build α} {g : α → Walk β}
    {z : γ} {p : VerifierProgram δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {value : (Word → UInt64) → α → γ} {R : (Word → UInt64) → β → δ → Prop}
    (hf : ForwardU s t (liftM f) (Pure.pure z) B (fun w a y => value w a = y))
    (hg : ∀ a b, ForwardPrefixU s t b t → B a b → NamedValue b value a z → ForwardU b t (g a) p C R) :
    ForwardU s t (liftM f >>= g) p C R := by
  constructor
  intro q q' y sync run
  obtain ⟨a, u, b, step, pre, mid, bound, names⟩ := hf.replay (q' := q) sync rfl
  obtain rfl : t = u := by
    obtain ⟨_, -, same⟩ := Option.bind_eq_some_iff.mp step
    cases same
    rfl
  obtain ⟨v, tr, d, rest, pref, out, bv, val⟩ := (hg a b pre bound names).replay mid run
  refine ⟨v, tr, d, ?_, pre.trans pref, out, bv, val⟩
  change ((((liftM f : Walk α).run t).run s).bind _) = _
  rw [step]
  exact rest

/-- The facts of a checked run hold at each assignment that agrees with an honest end state. -/
theorem Checked.agrees {α : Type} {s b : Builder} {f : Build α} {B : α → Builder → Prop}
    {P : (Word → UInt64) → α → Prop} {a : α} (h : Checked s f B P) (run : f.run s = some (a, b))
    (hb : Allocated b) (honest : Honest b) {w : Word → UInt64} (hw : Agrees w b) : P w a :=
  ((h.check run).2.2.2 w ⟨(base_reads hb hw).2, (base_reads hb hw).1⟩ (honest w hw)).2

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
  refine ⟨z, sp, e, ?_, he, cd.trans de, MuxChecked.sponge.grow hsp de.size, hz, (Mux.sponge_run sr).2.1,
    fun w hw => ?_⟩
  · rw [switched_run_eq c1 c0]
    simp [StateT.run_bind, run, sr, zr]
  have out := Checked.agrees (checked.checked hd (valBound_grow hselc cd.size) (checked.grow hx cd.size)
    (checked.grow hkeep (size.trans cd.size))) zr he (de.honest honest_d) hw
  have sponge := Checked.agrees (MuxChecked.sponge.checked hc hselc hv old) sr hd honest_d (de.agrees hw)
  exact ⟨fun one => ⟨out.1 one, sponge.1 one⟩, fun zero => ⟨out.2 zero, sponge.2 zero⟩⟩

/-- The unit of a switched step lies over the new front words, as each unit of the step does. -/
theorem push_inside {t v : Transcript} {units : List (Nat × Nat × Val)} (sel : Val)
    (inside : ∀ x ∈ units, t.front.size ≤ x.1 ∧ x.2.1 ≤ v.front.size) :
    ∀ x ∈ units ++ [(t.front.size, v.front.size, sel)], t.front.size ≤ x.1 ∧ x.2.1 ≤ v.front.size := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact inside x hx
  · obtain rfl := List.mem_singleton.mp hx
    exact ⟨le_rfl, le_rfl⟩

/-- A switched step from a sponge with no pending value replays its step where the hint of the selector is one and
the step keeps the pending tags. Where the hint is zero, the stock program gives the value `y₀` of `keep`, the step
runs from the empty proof with honest hints and keeps the pending tags, and the walk continues with the stock state,
the cursor and the sponge before the step. -/
theorem switched_forwardRuns {α β : Type} [Mux α] {Bound : α → Builder → Prop} {read : (Word → UInt64) → α → β}
    (checked : MuxChecked α Bound read) (replay : MuxReplay α Bound) {s : Builder} {t : Transcript} {sel : Val}
    {keep : α} {y₀ : β} {step : Walk α} {p : VerifierProgram β} (hsel : ValBound sel s) (hkeep : Bound keep s)
    (named : NamedValue s read keep y₀) (bool : eval (hints s) sel = 0 ∨ eval (hints s) sel = 1)
    (on : eval (hints s) sel = 1 → ForwardU s t step p Bound (fun w x y => read w x = y))
    (tags : eval (hints s) sel = 1 → Allocated s → Ready t s →
      ∀ r b, (step.run t).run s = some (r, b) → r.2.sponge.pending = t.sponge.pending)
    (off : eval (hints s) sel = 0 → Allocated s → Ready t s → Honest s →
      ∃ r c, (step.run { t with cursor := { proof := [] }, reads := false }).run s = some (r, c) ∧ Allocated c ∧
        Honest c ∧ s.values.size ≤ c.values.size ∧ (∀ w, Agrees w c → Agrees w s) ∧ Ready r.2 c ∧ Bound r.1 c ∧
        r.2.sponge.pending = t.sponge.pending)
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
    obtain ⟨⟨x, v⟩, c, re, hc, honest, size, agrees, hv, hx, same⟩ :=
      off zero sync.allocated sync.ready sync.honest
    obtain ⟨cells, units, hfront, hunits, inside⟩ := grows.run re
    have rr : ((Transcript.readIf sel step).run t).run s = some ((x, { v with
        cursor := t.cursor, reads := t.reads, units := v.units.push (t.front.size, v.front.size, sel) }), c) := by
      rw [readIf_run]
      simp only [show sel.assigned (s.values[·]!) = 0 from zero, zero_ne_one, ↓reduceIte, re, Option.map_some]
    obtain ⟨z, sp, e, run, he, ce, hu, hz, -, law⟩ :=
      readIf_select checked replay c1 c0 rr hc honest size sync.ready hv hsel hkeep hx same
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
      sync'.honest pre.size sync.ready sync'.ready hsel hkeep ha (tags one sync.allocated sync.ready _ _ re)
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

/-- A switched step from a sponge with no pending value replays its step where the hint of the selector is one. Where
the hint is zero, the stock program gives the value `y₀` of `keep`, the step records from the empty proof, and the
walk continues with the stock state, the cursor and the sponge before the step. -/
theorem switched_forwardU {α β : Type} [Mux α] {Bound : α → Builder → Prop} {read : (Word → UInt64) → α → β}
    (checked : MuxChecked α Bound read) (replay : MuxReplay α Bound) {s : Builder} {t : Transcript} {sel : Val}
    {keep : α} {y₀ : β} {step : Walk α} {p : VerifierProgram β} (empty : t.sponge.pending = [])
    (hsel : ValBound sel s) (hkeep : Bound keep s) (named : NamedValue s read keep y₀)
    (bool : eval (hints s) sel = 0 ∨ eval (hints s) sel = 1)
    (on : eval (hints s) sel = 1 → ForwardU s t step p Bound (fun w x y => read w x = y))
    (stage : Allocated s → Ready t s → EmptyStage s t step Bound ∧
      EmptyStage s { t with cursor := { proof := [] }, reads := false } step Bound)
    (grows : Appends step) :
    ForwardU s t (Transcript.switched sel keep step) (if eval (hints s) sel = 1 then p else pure y₀) Bound
      (fun w a y => read w a = y) := by
  refine switched_forwardRuns checked replay hsel hkeep named bool on (fun _ hs ht r b re => ?_)
    (fun _ hs ht honest => ?_) grows
  · obtain ⟨r', b', re', -, -, -, -, drained⟩ := (stage hs ht).1
    obtain ⟨rfl, rfl⟩ : r = r' ∧ b = b' := by simpa [re] using re'
    exact drained.trans empty.symm
  · obtain ⟨r, c, re, hc, sc, hv, hx, drained⟩ := (stage hs ht).2
    exact ⟨r, c, re, hc, sc.honest honest, sc.size, fun _ hw => sc.agrees hw, hv, hx, drained.trans empty.symm⟩

/-- Where the transcript reads proof bytes, the scalar read with padding replays `readScalar`. -/
theorem nextScalarOr_forward (s : Builder) {t : Transcript} (h : t.reads = true) (padding : E) :
    ForwardU s t (Transcript.nextScalarOr padding) VerifierProgram.readScalar ValBound
      (fun w a y => eval w a = y) := by
  constructor
  intro q q' y sync run
  rw [nextScalarOr_of_reads padding h]
  exact ((nextScalar_forward s t).toU KeepsUnits.nextScalar).replay sync run

end VerifierCircuit.Proof
