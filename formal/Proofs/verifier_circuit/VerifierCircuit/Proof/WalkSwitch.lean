module

public import VerifierCircuit.Proof.WalkRunU
public import VerifierCircuit.Proof.SwitchChecked

/-! # Switched steps of the walk for each satisfying assignment, and their recordings

`CheckedAtU` is `CheckedAt` over the active front words. A present lemma of `CheckedWalk` carries over to a walk with
no switched step (`CheckedWalk.atU`, and `CheckedAt.toU` in `WalkSwitchAt`). A switched step reads as its step where its
selector reads one, and as `keep` with no proof word where it reads zero (`switched_at`). It records where its step
records from both cursors and keeps the pending tags (`switched_stage`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile

/-- `CheckedAt` over the active front words. -/
structure CheckedAtU {α β : Type} (w : Word → UInt64) (s : Builder) (t : Transcript) (f : Walk α)
    (p : VerifierProgram β) (v : α → β) (bound : α → Builder → Prop) (pre : Prop) (post : α → Prop) : Prop where
  check : ∀ {a u b}, (f.run t).run s = some ((a, u), b) →
    Allocated b ∧ s.values.size ≤ b.values.size ∧ Ready u b ∧ bound a b ∧
    (Holds w b → Holds w s ∧ (pre → post a ∧ FrontRunU w t u p (v a)))

theorem CheckedAtU.bind {α β γ δ : Type} {s : Builder} {t : Transcript} {w : Word → UInt64}
    {f : Walk α} {g : α → Walk β} {p : VerifierProgram γ} {k : γ → VerifierProgram δ}
    {v : α → γ} {out : β → δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {pre : Prop} {mid : α → Prop} {post : β → Prop} (hf : CheckedAtU w s t f p v B pre mid)
    (hg : ∀ a u b, Allocated b → s.values.size ≤ b.values.size → Ready u b → B a b →
      CheckedAtU w b u (g a) (k (v a)) out C (pre ∧ mid a) post) :
    CheckedAtU w s t (f >>= g) (p >>= k) out C pre post := by
  constructor
  intro y z d he
  change ((f.run t).run s).bind _ = _ at he
  obtain ⟨⟨⟨a, u⟩, b⟩, ha, hy⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨hb, sb, hu, hB, law₁⟩ := hf.check ha
  obtain ⟨hd, bd, hz, hC, law₂⟩ := (hg a u b hb sb hu hB).check hy
  refine ⟨hd, sb.trans bd, hz, hC, fun sat => ?_⟩
  obtain ⟨sat', last⟩ := law₂ sat
  obtain ⟨back, first⟩ := law₁ sat'
  refine ⟨back, fun pre' => ?_⟩
  obtain ⟨middle, left⟩ := first pre'
  obtain ⟨p', right⟩ := last ⟨pre', middle⟩
  exact ⟨p', left.bind right⟩

theorem CheckedAtU.plainBind {α β γ δ : Type} {s : Builder} {t : Transcript} {w : Word → UInt64}
    {f : Walk α} {g : α → Walk β} {p : VerifierProgram γ} {k : γ → VerifierProgram δ}
    {v : α → γ} {out : β → δ} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {pre : Prop} {post : β → Prop} (hf : CheckedAtU w s t f p v B pre (fun _ => True))
    (hg : ∀ a u b, Allocated b → s.values.size ≤ b.values.size → Ready u b → B a b →
      CheckedAtU w b u (g a) (k (v a)) out C pre post) :
    CheckedAtU w s t (f >>= g) (p >>= k) out C pre post := by
  apply hf.bind
  intro a u b hb sb hu ha
  simpa only [and_true] using hg a u b hb sb hu ha

theorem CheckedAtU.letValue {α β γ δ : Type} {s : Builder} {t : Transcript} {w : Word → UInt64}
    {f : Walk α} {g : α → Walk β} {v : α → γ} {out : β → δ} {x : γ} {pre : Prop} {post : β → Prop}
    {B : α → Builder → Prop} {C : β → Builder → Prop} (k : γ → VerifierProgram δ)
    (hf : CheckedAtU w s t f (pure x) v B pre (fun _ => True))
    (hg : ∀ a u b, Allocated b → s.values.size ≤ b.values.size → Ready u b → B a b →
        CheckedAtU w b u (g a) (k (v a)) out C pre post) :
    CheckedAtU w s t (f >>= g) (k x) out C pre post := hf.plainBind hg

theorem CheckedAtU.pure {α β : Type} {w : Word → UInt64} {s : Builder} {t : Transcript} (hs : Allocated s)
    (ht : Ready t s) {a : α} {v : α → β} {b : β} {B : α → Builder → Prop} {pre : Prop} {post : α → Prop}
    (bound : B a s) (h : pre → post a ∧ v a = b) : CheckedAtU w s t (Pure.pure a) (Pure.pure b) v B pre post := by
  constructor
  intro x u d run
  cases run
  exact ⟨hs, le_rfl, ht, bound, fun holds => ⟨holds, fun ok => ⟨(h ok).1, (h ok).2 ▸ FrontRunU.pure w t _⟩⟩⟩

/-- A checked walk holds under a stronger precondition. -/
theorem CheckedAtU.weaken {α β : Type} {w : Word → UInt64} {s : Builder} {t : Transcript} {f : Walk α}
    {p : VerifierProgram β} {v : α → β} {B : α → Builder → Prop} {pre pre' : Prop} {post : α → Prop}
    (h : CheckedAtU w s t f p v B pre post) (imp : pre' → pre) : CheckedAtU w s t f p v B pre' post :=
  ⟨fun run => let ⟨hb, sb, hu, ha, law⟩ := h.check run
    ⟨hb, sb, hu, ha, fun sat => (law sat).imp_right fun go ok => go (imp ok)⟩⟩

/-- A present checked walk with no switched step at one assignment. -/
theorem CheckedWalk.atU {α β : Type} {s : Builder} {t : Transcript} {f : Walk α}
    {p : (Word → UInt64) → VerifierProgram β} {v : (Word → UInt64) → α → β} {B : α → Builder → Prop}
    (hf : CheckedWalk s t f p v B) (keeps : KeepsUnits f) (w : Word → UInt64) (h : BaseWords w) (pre : Prop) :
    CheckedAtU w s t f (p w) (v w) B pre (fun _ => True) := by
  constructor
  intro a u b run
  obtain ⟨hb, sb, hu, ha, law⟩ := hf.check run
  exact ⟨hb, sb, hu, ha, fun holds => (law w h holds).imp_right fun front _ =>
    ⟨trivial, front.toU (keeps.run run).1⟩⟩

/-- A front run reads the same from a transcript with another cursor and reads flag. -/
theorem FrontRunU.reset {β : Type} {w : Word → UInt64} {t u : Transcript} {p : VerifierProgram β} {b : β}
    (c : Cursor) (r : Bool) (h : FrontRunU w { t with cursor := c, reads := r } u p b) : FrontRunU w t u p b := h

/-- A unit whose selector reads one keeps a front run, at an end transcript with the same front words and a sponge
that reads the same. -/
theorem FrontRunU.unit_one {β : Type} {w : Word → UInt64} {t v u : Transcript} {p : VerifierProgram β} {b : β}
    {sel : Val} (h : FrontRunU w t v p b) (one : eval w sel = 1) (front : u.front = v.front)
    (units : u.units = v.units.push (t.front.size, v.front.size, sel))
    (sponge : readSponge w u.sponge = readSponge w v.sponge) : FrontRunU w t u p b := by
  obtain ⟨cells, us, scalars, hv, hus, rus, run⟩ := h
  refine ⟨cells, us ++ [(t.front.size, v.front.size, sel)], scalars, front ▸ hv,
    by simp [units, hus], fun x hx => ?_, fun rest roots log => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact front ▸ rus x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact ⟨le_rfl, by rw [front]⟩
  · rw [activeWords_one w us _ one]
    have same : stockState w u rest roots {log with scalars := log.scalars ++ scalars} =
        stockState w v rest roots {log with scalars := log.scalars ++ scalars} := by
      simp only [stockState, sponge]
    rw [same]
    exact run rest roots log

/-- A unit over all new front words whose selector does not read one leaves no proof word, at an end transcript whose
sponge reads as the start's. -/
theorem FrontRunU.unit_off {β γ : Type} {w : Word → UInt64} {t v u : Transcript} {p : VerifierProgram β} {b : β}
    {sel : Val} (c : γ) (h : FrontRunU w t v p b) (off : eval w sel ≠ 1) (front : u.front = v.front)
    (units : u.units = v.units.push (t.front.size, v.front.size, sel))
    (sponge : readSponge w u.sponge = readSponge w t.sponge) : FrontRunU w t u (Pure.pure c) c := by
  obtain ⟨cells, us, -, hv, hus, rus, -⟩ := h
  have size := front_size_append hv
  refine ⟨cells, us ++ [(t.front.size, v.front.size, sel)], [], front ▸ hv,
    by simp [units, hus], fun x hx => ?_, fun rest roots log => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact front ▸ rus x hx
    · obtain rfl := List.mem_singleton.mp hx
      exact ⟨le_rfl, by rw [front]⟩
  · rw [size, activeWords_off w us _ cells sel off]
    simp only [frontBytes, List.flatMap_nil, List.nil_append, List.append_nil, stockState, sponge]
    rfl

/-- A run of `readIf` is a run of its step from the transcript or from the transcript with the empty proof and reads
off. The end transcript has the front words and the sponge of the step, and one more unit. -/
theorem readIf_cases {α : Type} {sel : Val} {step : Walk α} {t v : Transcript} {s c : Builder} {y : α}
    (run : ((Transcript.readIf sel step).run t).run s = some ((y, v), c)) :
    ∃ t' v', (t' = t ∨ t' = { t with cursor := { proof := [] }, reads := false }) ∧
      (step.run t').run s = some ((y, v'), c) ∧ v.sponge = v'.sponge ∧ v.front = v'.front ∧
      v.units = v'.units.push (t.front.size, v'.front.size, sel) := by
  rw [readIf_run] at run
  obtain ⟨⟨⟨y', v''⟩, c'⟩, hr, e⟩ := Option.map_eq_some_iff.mp run
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
  split at hr
  · exact ⟨t, v'', .inl rfl, hr, rfl, rfl, rfl⟩
  · obtain ⟨⟨⟨z, x⟩, d⟩, hz, e⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    exact ⟨_, x, .inr rfl, hz, rfl, rfl, rfl⟩

/-- `readIf` appends the front words and units of its step and its own unit over them. -/
theorem Appends.readIf {α : Type} (sel : Val) {step : Walk α} (h : Appends step) :
    Appends (Transcript.readIf sel step) := by
  constructor
  intro s b t u a run
  obtain ⟨t', v', which, stepRun, -, front, units⟩ := readIf_cases run
  have same : t'.front = t.front ∧ t'.units = t.units := by rcases which with rfl | rfl <;> exact ⟨rfl, rfl⟩
  obtain ⟨cells, us, hv, hus, rus⟩ := h.run stepRun
  refine ⟨cells, us ++ [(t.front.size, v'.front.size, sel)], by rw [front, hv, same.1], ?_, fun x hx => ?_⟩
  · rw [units, Array.toList_push, hus, same.2, List.append_assoc]
  · rcases List.mem_append.mp hx with hx | hx
    · exact ⟨same.1 ▸ (rus x hx).1, front ▸ (rus x hx).2⟩
    · obtain rfl := List.mem_singleton.mp hx
      exact ⟨le_rfl, by rw [front]⟩

/-- A switched step appends the front words and units of its `readIf`. -/
theorem Appends.switched {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α} (h : Appends step) :
    Appends (Transcript.switched sel keep step) := by
  by_cases c1 : sel = .constant 1
  · subst c1
    rwa [switched_one]
  by_cases c0 : sel = .constant 0
  · subst c0
    rw [switched_zero]
    exact Appends.pure keep
  constructor
  intro s b t u a run
  obtain ⟨y, v, c, sp, d, hr, -, -, rfl⟩ := switched_run c1 c0 run
  obtain ⟨cells, us, hv, hus, rus⟩ := (h.readIf sel).run hr
  exact ⟨cells, us, hv, hus, rus⟩

/-- A switched step reads as its step where the selector reads one, and as `keep` with no proof word and the sponge
before it where the selector reads zero. -/
theorem switched_at {α β : Type} [Mux α] {Bound : α → Builder → Prop} {read : (Word → UInt64) → α → β}
    (mux : MuxChecked α Bound read) {w : Word → UInt64} (base : BaseWords w) {s : Builder} {t : Transcript}
    {sel : Val} {keep : α} {step : Walk α} {p : VerifierProgram β} {pre : Prop} {post : β → Prop}
    (hs : Allocated s) (ht : Ready t s) (hsel : ValBound sel s) (hkeep : Bound keep s)
    (on : CheckedAtU w s t step p (read w) Bound pre (fun x => post (read w x)))
    (off : CheckedAtU w s { t with cursor := { proof := [] }, reads := false } step p (read w) Bound pre
      (fun x => post (read w x))) :
    CheckedAtU w s t (Transcript.switched sel keep step) (if eval w sel = 1 then p else pure (read w keep))
      (read w) Bound (pre ∧ (eval w sel = 0 ∨ eval w sel = 1)) (fun a => eval w sel = 1 → post (read w a)) := by
  by_cases c1 : sel = .constant 1
  · subst c1
    rw [switched_one]
    refine ⟨fun run => ?_⟩
    obtain ⟨hb, sb, hu, ha, law⟩ := on.check run
    refine ⟨hb, sb, hu, ha, fun holds => (law holds).imp_right fun go ok => ?_⟩
    obtain ⟨hp, fr⟩ := go ok.1
    simp only [eval_constant, ↓reduceIte]
    exact ⟨fun _ => hp, fr⟩
  by_cases c0 : sel = .constant 0
  · subst c0
    rw [switched_zero]
    refine ⟨fun run => ?_⟩
    cases run
    refine ⟨hs, le_rfl, ht, hkeep, fun holds => ⟨holds, fun _ => ?_⟩⟩
    simp only [eval_constant, zero_ne_one, ↓reduceIte, false_implies, true_and]
    exact FrontRunU.pure w t _
  refine ⟨fun {a u b} run => ?_⟩
  obtain ⟨y, v, c, sp, d, hr, hsp, hy, rfl⟩ := switched_run c1 c0 run
  obtain ⟨t', v', which, stepRun, sponge, front, units⟩ := readIf_cases hr
  have facts : Allocated c ∧ s.values.size ≤ c.values.size ∧ Ready v' c ∧ Bound y c ∧
      (Holds w c → Holds w s ∧ (pre → post (read w y) ∧ FrontRunU w t v' p (read w y))) := by
    rcases which with rfl | rfl
    · exact on.check stepRun
    · obtain ⟨hc, sc, hv, hy, law⟩ := off.check stepRun
      exact ⟨hc, sc, hv, hy, fun holds => (law holds).imp_right fun go ok =>
        (go ok).imp_right (FrontRunU.reset _ _)⟩
  obtain ⟨hc, sc, hv, hyc, law⟩ := facts
  have hselc := valBound_grow hsel sc
  obtain ⟨hd, cd, hspd, lawSponge⟩ := (MuxChecked.sponge.checked hc hselc (sponge ▸ hv)
    (Ready.grow ht sc)).check hsp
  obtain ⟨hb, db, hab, lawOut⟩ := (mux.checked hd (valBound_grow hselc cd) (mux.grow hyc cd)
    (mux.grow hkeep (sc.trans cd))).check hy
  refine ⟨hb, sc.trans (cd.trans db), MuxChecked.sponge.grow hspd db, hab, fun holds => ?_⟩
  obtain ⟨holdsD, outOne, outZero⟩ := lawOut w base holds
  obtain ⟨holdsC, spOne, spZero⟩ := lawSponge w base holdsD
  obtain ⟨holdsS, go⟩ := law holdsC
  refine ⟨holdsS, fun ⟨ok, bool⟩ => ?_⟩
  obtain ⟨hp, fr⟩ := go ok
  rcases bool with zero | one
  · have ne : eval w sel ≠ 1 := by rw [zero]; exact zero_ne_one
    simp only [ne, ↓reduceIte, false_implies, true_and, outZero zero]
    exact FrontRunU.unit_off (u := { v with sponge := sp }) (read w keep) fr ne front units (spZero zero)
  · simp only [one, ↓reduceIte, outOne one, forall_const]
    exact ⟨hp, FrontRunU.unit_one (u := { v with sponge := sp }) fr one front units
      ((spOne one).trans (by rw [sponge]))⟩

/-- A step that records from `t`, bounds its output by `B` and ends with no pending value in the sponge. -/
def EmptyStage {α : Type} (s : Builder) (t : Transcript) (f : Walk α) (B : α → Builder → Prop) : Prop :=
  Replay s (f.run t) (fun r b => Ready r.2 b ∧ B r.1 b ∧ r.2.sponge.pending = [])

theorem EmptyStage.stage {α : Type} {s : Builder} {t : Transcript} {f : Walk α} {B : α → Builder → Prop}
    (h : EmptyStage s t f B) : Stage s t f B :=
  h.imp fun _ _ _ _ h => ⟨h.1, h.2.1⟩

/-- A switched step from a sponge with no pending value records where its step records from the transcript and from
the transcript with the empty proof and ends with no pending value. The selection of the sponge needs the same pending
tags on both branches. -/
theorem switched_stage {α : Type} [Mux α] {Bound : α → Builder → Prop} (replay : MuxReplay α Bound)
    (grow : ∀ {x : α} {s t : Builder}, Bound x s → s.values.size ≤ t.values.size → Bound x t)
    {s : Builder} {t : Transcript} {sel : Val} {keep : α} {step : Walk α}
    (hs : Allocated s) (ht : Ready t s) (empty : t.sponge.pending = []) (hsel : ValBound sel s) (hkeep : Bound keep s)
    (on : EmptyStage s t step Bound)
    (off : EmptyStage s { t with cursor := { proof := [] }, reads := false } step Bound) :
    EmptyStage s t (Transcript.switched sel keep step) Bound := by
  by_cases c1 : sel = .constant 1
  · subst c1
    rwa [switched_one]
  by_cases c0 : sel = .constant 0
  · subst c0
    rw [switched_zero]
    exact Replay.pure hs ⟨ht, hkeep, empty⟩
  have first : ∃ r c, ((Transcript.readIf sel step).run t).run s = some (r, c) ∧ Allocated c ∧ Extends s c ∧
      Ready r.2 c ∧ Bound r.1 c ∧ r.2.sponge.pending = [] := by
    by_cases hint : sel.assigned (s.values[·]!) = 1
    · obtain ⟨⟨y, v⟩, c, run, hc, sc, hv, hy, drained⟩ := on
      refine ⟨(y, { v with units := v.units.push (t.front.size, v.front.size, sel) }), c, ?_, hc, sc, hv, hy, drained⟩
      rw [readIf_run, ite_eq_left hint, run]
      rfl
    · obtain ⟨⟨y, v⟩, c, run, hc, sc, hv, hy, drained⟩ := off
      let v₁ : Transcript :=
        { v with cursor := t.cursor, reads := t.reads, units := v.units.push (t.front.size, v.front.size, sel) }
      refine ⟨(y, v₁), c, ?_, hc, sc, hv, hy, drained⟩
      rw [readIf_run, ite_eq_right hint, run]
      rfl
  obtain ⟨⟨y, v⟩, c, run, hc, sc, hv, hy, drained⟩ := first
  unfold EmptyStage
  rw [switched_run_eq c1 c0]
  refine Replay.bind (P := fun r b => Ready r.2 b ∧ Bound r.1 b ∧ r.2.sponge.pending = [])
    ⟨(y, v), c, run, hc, sc, hv, hy, drained⟩ fun r c' hc' sc' ⟨hr, hry, noneR⟩ => ?_
  obtain ⟨sp, d, spRun, hd, cd, hsp⟩ :=
    sponge_replay hc' (valBound_grow hsel sc'.size) hr (Ready.grow ht sc'.size) (by rw [noneR, empty])
  refine Replay.bind (P := fun sp b => (SpongeBound sp b ∧ sp.ground = none) ∧ sp.pending = [])
    ⟨sp, d, spRun, hd, cd, hsp, (Mux.sponge_run spRun).2.1 empty⟩ fun sp d hd cd ⟨hsp, noneSp⟩ => ?_
  refine (replay hd (valBound_grow hsel (sc'.size.trans cd.size)) (grow hry cd.size)
    (grow hkeep (sc'.size.trans cd.size))).bind fun x e he de hx => ?_
  exact Replay.pure he ⟨⟨hsp.1.lift de, hsp.2⟩, hx, noneSp⟩

end VerifierCircuit.Proof
