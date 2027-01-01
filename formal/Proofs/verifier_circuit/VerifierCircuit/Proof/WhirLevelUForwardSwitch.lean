module

public import VerifierCircuit.Proof.WhirLevelUForward
public import VerifierCircuit.Proof.WhirLevelUKeptRows

open LeanPCS

/-! # Switched steps with checks from an accepting stock run

`switchedRun_forwardU` is `switched_forwardU` for a step that checks values, such as a grind or a Merkle opening. Such a
step records honestly from the empty proof only where the hint of its selector is zero, so the step from the empty
proof is a hypothesis at that hint alone. `PrefixU` joins the front words and the back bytes of two steps.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile

/-- A prefix of front words is a prefix with no back byte. -/
theorem ForwardPrefixU.toPrefixU {s b : Builder} {t u : Transcript} (h : ForwardPrefixU s t b u) :
    PrefixU s t b u [] := by
  obtain ⟨cells, units, front, hunits, inside, bytes⟩ := h.bytes
  exact ⟨h.size, h.agrees, h.reads, cells, units, front, hunits, inside, fun w hw => by simp [bytes w hw]⟩

/-- Two prefixes in a row are one prefix, the back bytes of the second first. -/
theorem PrefixU.trans {s b d : Builder} {t u v : Transcript} {back₁ back₂ : Bytes} (a : PrefixU s t b u back₁)
    (c : PrefixU b u d v back₂) : PrefixU s t d v (back₂ ++ back₁) := by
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

/-- After a run of `readIf` that keeps the pending values, the selections of the sponge and the output succeed. They
read as the step where the selector reads one, and as `keep` and the sponge before the step where it reads zero. -/
private theorem select_run {α β : Type} [Mux α] {Bound : α → Builder → Prop} {read : (Word → UInt64) → α → β}
    (checked : MuxChecked α Bound read) (replay : MuxReplay α Bound) {s c : Builder} {t v : Transcript} {sel : Val}
    {keep x : α} {step : Walk α} (c1 : sel ≠ .constant 1) (c0 : sel ≠ .constant 0)
    (run : ((Transcript.readIf sel step).run t).run s = some ((x, v), c)) (hc : Allocated c) (honest : Honest c)
    (size : s.values.size ≤ c.values.size) (ht : Ready t s) (hv : Ready v c) (hsel : ValBound sel s)
    (hkeep : Bound keep s) (hx : Bound x c) (tags : v.sponge.pending.map Prod.snd = t.sponge.pending.map Prod.snd) :
    ∃ z sp e, ((Transcript.switched sel keep step).run t).run s = some ((z, { v with sponge := sp }), e) ∧
      Allocated e ∧ Extends c e ∧ Ready { v with sponge := sp } e ∧ Bound z e ∧ (∀ w, Agrees w e →
        (eval w sel = 1 → read w z = read w x ∧ readSponge w sp = readSponge w v.sponge) ∧
        (eval w sel = 0 → read w z = read w keep ∧ readSponge w sp = readSponge w t.sponge)) ∧
      ∃ d, (Mux.mux v.sponge sel t.sponge).run c = some (sp, d) ∧ (Mux.mux x sel keep).run d = some (z, e) := by
  have hselc := valBound_grow hsel size
  have old : Ready t c := Ready.grow ht size
  obtain ⟨sp, d, sr, hd, cd, hsp⟩ := sponge_replay hc hselc hv old tags
  obtain ⟨z, e, zr, he, de, hz⟩ := replay hd (valBound_grow hselc cd.size) (checked.grow hx cd.size)
    (checked.grow hkeep (size.trans cd.size))
  have honest_d := cd.honest honest
  refine ⟨z, sp, e, ?_, he, cd.trans de, MuxChecked.sponge.grow hsp de.size, hz, fun w hw => ?_, d, sr, zr⟩
  · rw [switched_run_eq c1 c0]
    simp [StateT.run_bind, run, sr, zr]
  have out := Checked.agrees (checked.checked hd (valBound_grow hselc cd.size) (checked.grow hx cd.size)
    (checked.grow hkeep (size.trans cd.size))) zr he (de.honest honest_d) hw
  have sponge := Checked.agrees (MuxChecked.sponge.checked hc hselc hv old) sr hd honest_d (de.agrees hw)
  exact ⟨fun one => ⟨out.1 one, sponge.1 one⟩, fun zero => ⟨out.2 zero, sponge.2 zero⟩⟩

/-- An honest run of a step from the empty proof: it keeps the values, ends honest and ready, and keeps the tags of the
pending values. -/
def HonestEmpty {α : Type} (s : Builder) (t : Transcript) (step : Walk α) (Bound : α → Builder → Prop) : Prop :=
  ∃ x v c, (step.run { t with cursor := { proof := [] }, reads := false }).run s = some ((x, v), c) ∧ Allocated c ∧
    s.values.size ≤ c.values.size ∧ (∀ w, Agrees w c → Agrees w s) ∧ Honest c ∧ Ready v c ∧ Bound x c ∧
    v.sponge.pending.map Prod.snd = t.sponge.pending.map Prod.snd

/-- `switched_forwardU` for a step that checks values, from a sponge with any pending tags that the step keeps.
Where the hint of the selector is one, the switched step replays its step. Where the hint is zero, the stock program
gives the value `y₀` of `keep`, the step runs honestly from the empty proof, and the walk continues with the stock
state, the cursor and the sponge before the step. -/
theorem switchedRun_forwardU {α β : Type} [Mux α] {Bound : α → Builder → Prop} {read : (Word → UInt64) → α → β}
    (checked : MuxChecked α Bound read) (replay : MuxReplay α Bound) {s : Builder} {t : Transcript} {sel : Val}
    {keep : α} {y₀ : β} {step : Walk α} {p : VerifierProgram β} (hsel : ValBound sel s) (hkeep : Bound keep s)
    (named : NamedValue s read keep y₀)
    (bool : eval (hints s) sel = 0 ∨ eval (hints s) sel = 1)
    (on : eval (hints s) sel = 1 → ForwardU s t step p Bound (fun w x y => read w x = y))
    (drained : eval (hints s) sel = 1 → ∀ a u b, (step.run t).run s = some ((a, u), b) →
      u.sponge.pending.map Prod.snd = t.sponge.pending.map Prod.snd)
    (off : eval (hints s) sel = 0 → Allocated s → Ready t s → Honest s → HonestEmpty s t step Bound)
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
    obtain ⟨x, v, c, re, hc, sc, ac, honest_c, hv, hx, drained⟩ :=
      off zero sync.allocated sync.ready sync.honest
    obtain ⟨cells, units, hfront, hunits, inside⟩ := grows.run re
    have rr : ((Transcript.readIf sel step).run t).run s = some ((x, { v with
        cursor := t.cursor, reads := t.reads, units := v.units.push (t.front.size, v.front.size, sel) }), c) := by
      rw [readIf_run]
      simp only [show sel.assigned (s.values[·]!) = 0 from zero, zero_ne_one, ↓reduceIte, re, Option.map_some]
    obtain ⟨z, sp, e, run, he, ce, hu, hz, law, -⟩ := select_run checked replay c1 c0 rr hc honest_c
      sc sync.ready hv hsel hkeep hx drained
    have agrees (w : Word → UInt64) (hw : Agrees w e) : Agrees w s := ac w (ce.agrees hw)
    have sel_zero (w : Word → UInt64) (hw : Agrees w e) : eval w sel = 0 := by
      rw [reads w (agrees w hw), zero]
    refine ⟨z, _, e, run, ⟨sc.trans ce.size, agrees, rfl, cells,
      units ++ [(t.front.size, v.front.size, sel)], hfront, by simp [hunits], push_inside sel inside, fun w hw => ?_⟩,
      ⟨he, hu, ce.honest honest_c, sync.proof, sync.live, fun w hw => ?_⟩, hz,
      fun w hw => ((law w hw).2 (sel_zero w hw)).1.trans (named w (agrees w hw))⟩
    · rw [front_size_append hfront, activeWords_off w units _ cells sel (by rw [sel_zero w hw]; exact zero_ne_one)]
      rfl
    · rw [((law w hw).2 (sel_zero w hw)).2]
      exact sync.sponge w (agrees w hw)
  · rw [ite_eq_left one]
    constructor
    intro q q' y sync run
    obtain ⟨a, u, b, re, pre, sync', ha, hr⟩ := (on one).replay sync run
    have rr : ((Transcript.readIf sel step).run t).run s =
        some ((a, { u with units := u.units.push (t.front.size, u.front.size, sel) }), b) := by
      rw [readIf_run]
      simp only [show sel.assigned (s.values[·]!) = 1 from one, ↓reduceIte, re]
      rfl
    obtain ⟨z, sp, e, run, he, be, hu, hz, law, -⟩ := select_run checked replay c1 c0 rr sync'.allocated sync'.honest
      pre.size sync.ready sync'.ready hsel hkeep ha (drained one a u b re)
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

private theorem poolReplay : MuxReplay Universal.Merkle.openings.Pool (fun _ _ => True) :=
  fun hs _ _ _ => Replay.pure hs trivial

/-- The switched opening of a level's tree from a run of the opening, from the proof where the activity bit reads one
and from the empty proof where it reads zero. The run changes only the cursor of the transcript. The pool is the pool
of the opening, and the values read as its values where the bit reads one and as zeros where it reads zero. The sponge
reads as before, and the transcript keeps its front words and its reads flag and has no new active front word. -/
theorem rows_run {s : Builder} {t : Transcript} {pool : Universal.Merkle.Pool} {tree : Universal.Merkle.Tree}
    {positions : List Val} {rowWords : OneHot} {leafWords : Nat} {fold : List Word → Build Val}
    (ht : Ready t s) (hact : ValBound tree.active s) (hnot : tree.active ≠ .constant 0) (empty : t.sponge.pending = [])
    (bool : eval (hints s) tree.active = 0 ∨ eval (hints s) tree.active = 1)
    {r : List Val × Universal.Merkle.Pool} {u : Transcript} {b : Builder}
    (run : ((Universal.Merkle.open pool tree positions rowWords leafWords fold).run
      (if eval (hints s) tree.active = 1 then t else { t with cursor := { proof := [] }, reads := false })).run s =
        some ((r, u), b))
    (same : u = { (if eval (hints s) tree.active = 1 then t else
      { t with cursor := { proof := [] }, reads := false }) with cursor := u.cursor })
    (hb : Allocated b) (sb : s.values.size ≤ b.values.size) (agrees : ∀ w, Agrees w b → Agrees w s)
    (honest : Honest b) (hu : Ready u b) (hr : ListBound r.1 b) (hlen : r.1.length = positions.length) :
    ∃ z v e, ((Universal.Whir.rows Universal.Merkle.openings pool tree positions rowWords leafWords fold).run t).run s =
        some ((z, v), e) ∧ z.2 = r.2 ∧ Allocated e ∧ b.values.size ≤ e.values.size ∧
      (∀ w, Agrees w e → Agrees w b) ∧ Honest e ∧ Ready v e ∧ ListBound z.1 e ∧
      z.1.length = positions.length ∧
      v.cursor = (if eval (hints s) tree.active = 1 then u.cursor else t.cursor) ∧ v.front = t.front ∧
      v.reads = t.reads ∧ (∃ us, v.units.toList = t.units.toList ++ us ∧
        ∀ x ∈ us, x.1 = t.front.size ∧ x.2.1 = t.front.size) ∧ v.sponge.pending = [] ∧
      ∀ w, Agrees w e → readSponge w v.sponge = readSponge w t.sponge ∧
        z.1.map (eval w) = if eval (hints s) tree.active = 1 then r.1.map (eval w) else positions.map fun _ => 0 := by
  obtain ⟨r₁, r₂⟩ := r
  have u_sponge : u.sponge = t.sponge := by rw [same]; split <;> rfl
  have u_front : u.front = t.front := by rw [same]; split <;> rfl
  have u_units : u.units = t.units := by rw [same]; split <;> rfl
  have reads (w : Word → UInt64) (hw : Agrees w b) : eval w tree.active = eval (hints s) tree.active :=
    eval_agrees hact (agrees w hw)
  by_cases c1 : tree.active = .constant 1
  · have one : eval (hints s) tree.active = 1 := by rw [c1]; exact eval_constant _ 1
    rw [ite_eq_left one] at run same
    have u_reads : u.reads = t.reads := by rw [same]
    refine ⟨(r₁, r₂), u, b, ?_, rfl, hb, le_rfl, fun w hw => hw, honest, hu, hr, hlen, by simp [one], u_front, u_reads,
      ⟨[], by simp [u_units], by simp⟩, by rw [u_sponge]; exact empty, fun w _ => ⟨by rw [u_sponge], by simp [one]⟩⟩
    unfold Universal.Whir.rows
    rw [c1, switched_one]
    exact run
  have checked := MuxChecked.prod (MuxChecked.list MuxChecked.val positions.length) poolMux
  have replay : MuxReplay (List Val × Universal.Merkle.openings.Pool)
      (fun p b => (p.1.length = positions.length ∧ ∀ x ∈ p.1, ValBound x b) ∧ True) := MuxReplay.prod
    (fun h size => ⟨h.1, fun x m => valBound_grow (h.2 x m) size⟩)
    (fun _ _ => trivial) (MuxReplay.list (Bound := ValBound) valBound_grow MuxReplay.val positions.length)
    poolReplay
  let v : Transcript := { (if eval (hints s) tree.active = 1 then u else
    { u with cursor := t.cursor, reads := t.reads }) with
    units := u.units.push (t.front.size, u.front.size, tree.active) }
  have rr : ((Transcript.readIf tree.active (Universal.Merkle.open pool tree positions rowWords leafWords fold)).run
      t).run s = some (((r₁, r₂), v), b) := by
    rw [readIf_run]
    rcases bool with h | h
    · rw [ite_eq_right (by rw [h]; exact zero_ne_one)] at run
      simp only [show tree.active.assigned (s.values[·]!) = 0 from h, h, zero_ne_one, ↓reduceIte, run,
        Option.map_some, v]
    · rw [ite_eq_left h] at run
      simp only [show tree.active.assigned (s.values[·]!) = 1 from h, h, ↓reduceIte, run, Option.map_some, v]
  have v_sponge : v.sponge = t.sponge := by simp only [v]; split <;> exact u_sponge
  obtain ⟨z, sp, e, zrun, he, be, hv, ⟨⟨hzl, hzb⟩, -⟩, law, d, sr, zr⟩ := select_run checked replay
    (keep := (positions.map fun _ => Val.constant 0, pool)) c1 hnot rr hb honest sb ht
    (by unfold Ready; rw [v_sponge]; exact ht.grow sb) hact ⟨⟨by simp, fun x hx => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
      exact constant_bound _ _⟩, trivial⟩ ⟨⟨hlen, hr⟩, trivial⟩ (by rw [v_sponge])
  have u_reads : eval (hints s) tree.active = 1 → u.reads = t.reads := fun h => by
    rw [same, ite_eq_left h]
  refine ⟨z, { v with sponge := sp }, e, zrun, pairMux_pool zr, he, be.size, fun w hw => be.agrees hw,
    be.honest honest, hv, hzb, hzl, by simp only [v]; split <;> rfl, by simp only [v]; split <;> exact u_front,
    by simp only [v]; split; exacts [u_reads ‹_›, rfl],
    ⟨[(t.front.size, u.front.size, tree.active)], by simp [v, u_units], by simp [u_front]⟩,
    (Mux.sponge_run sr).2.1 empty, fun w hw => ?_⟩
  have hsel : eval w tree.active = eval (hints s) tree.active := reads w (be.agrees hw)
  rcases bool with h | h
  · obtain ⟨rz, rs⟩ := (law w hw).2 (hsel.trans h)
    refine ⟨rs, ?_⟩
    rw [ite_eq_right (by rw [h]; exact zero_ne_one)]
    simpa [eval_constant] using congrArg Prod.fst rz
  · obtain ⟨rz, rs⟩ := (law w hw).1 (hsel.trans h)
    refine ⟨by rw [rs, v_sponge], ?_⟩
    rw [ite_eq_left h]
    simpa using congrArg Prod.fst rz

end VerifierCircuit.Proof
