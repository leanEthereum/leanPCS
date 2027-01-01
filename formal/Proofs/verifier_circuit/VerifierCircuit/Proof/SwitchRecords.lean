module

public import VerifierCircuit.Proof.SwitchReady
public import VerifierCircuit.Proof.WhirRunsMerkle

/-! # Recordings of switched steps

The mux and each selection `Mux.mux` record from an allocated builder for any hints, with two conditions. A list
selects lists of one length, and a sponge selects sponges with the same pending tags and the same kind of retained
challenge. The guarded assertion records where its two sides do not share their cells with different offsets. A
guarded read records where its step records from the transcript and from the transcript with the empty proof, and a
switched step records where its step does so, keeps the pending tags, and the selection of its output records.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The mux records and bounds its output. -/
theorem mux_records {s : Builder} (hs : Allocated s) {sel on off : Val} (hsel : ValBound sel s)
    (ho : ValBound on s) (hf : ValBound off s) : Records s (mux sel on off) ValBound := by
  unfold mux
  split
  · exact Records.pure hs ho
  split
  · exact Records.pure hs hf
  refine (add_replay hs on off ho hf).records.bind fun x b hb sb hx => ?_
  refine (mul_replay hb sel x (valBound_grow hsel sb) hx).records.bind fun y c hc bc hy => ?_
  exact (add_replay hc y off hy (valBound_grow hf (sb.trans bc))).records

private theorem add_cases {a b : Val} (ok : a.cells = b.cells → a.offset = b.offset) :
    BuildReturns (a.add b) (fun d => d = .constant 0 ∨ d.cells.isSome) := by
  obtain ⟨_ | x, k⟩ := a <;> obtain ⟨_ | y, l⟩ := b
  · obtain rfl : k = l := ok rfl
    exact .pure (.inl (congrArg (Val.mk none) (neg_add_cancel k)))
  · exact .pure (.inr rfl)
  · exact .pure (.inr rfl)
  · by_cases eq : x = y
    · subst eq
      obtain rfl : k = l := ok rfl
      simp only [Val.add, BEq.rfl, ite_true, pure_bind]
      exact .pure (.inl (congrArg (Val.mk none) (neg_add_cancel k)))
    · simp only [Val.add, beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true, ite_false, bind_map_left]
      exact BuildReturns.skip _ fun _ => .pure (.inr rfl)

private theorem mul_cells {a b : Val} (zero : a ≠ .constant 0) (one : a ≠ .constant 1) (hb : b.cells.isSome) :
    BuildReturns (a.mul b) (fun v => v.cells.isSome) := by
  obtain ⟨_ | x, k⟩ := a <;> obtain ⟨_ | y, l⟩ := b
  · simp at hb
  · have k0 : k ≠ 0 := fun e => zero (by rw [e]; rfl)
    have k1 : k ≠ 1 := fun e => one (by rw [e]; rfl)
    simp only [Val.mul, Val.scale, k0, k1, ite_false]
    exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => .pure rfl
  · simp at hb
  · simp only [Val.mul]
    split
    · exact BuildReturns.skip _ fun _ => .pure rfl
    split
    · exact BuildReturns.skip _ fun _ => .pure rfl
    refine BuildReturns.skip _ fun _ => ?_
    split
    · exact BuildReturns.skip _ fun _ => .pure rfl
    · exact BuildReturns.skip _ fun _ => BuildReturns.skip _ fun _ => .pure rfl

/-- The guarded assertion records where its two sides with the same cells have the same offset. At a selector that is
not a constant, two different constants, or one cell with two different offsets, fail, since their constraint would
force the selector to zero. -/
theorem assertEqIf_records {s : Builder} (hs : Allocated s) {sel a b : Val} (hsel : ValBound sel s)
    (ha : ValBound a s) (hb : ValBound b s) (ok : a.cells = b.cells → a.offset = b.offset) :
    Records s (assertEqIf sel a b) (fun _ _ => True) := by
  unfold assertEqIf
  split
  · refine assertEq_records hs ha hb ?_
    cases ac : a.cells
    · cases bc : b.cells
      · exact .inl (ok (ac.trans bc.symm))
      · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)
  rename_i one
  split
  · exact Records.pure hs trivial
  rename_i zero
  refine ((add_replay hs a b ha hb).records.returns (add_cases ok)).bind fun d c hc sc ⟨hd, cases⟩ => ?_
  split
  · rename_i nonzero
    have cells : d.cells.isSome := cases.resolve_left nonzero
    have other (z : E) : d ≠ .constant z := fun e => by simp [e, Val.constant] at cells
    simp only [ne_eq, other, not_false_eq_true, guard_true, pure_bind]
    have value : Records c d.value (fun _ _ => True) := ⟨_, c, rfl, hc, le_rfl, trivial⟩
    refine value.bind fun _ e he ce _ => ?_
    refine ((mul_replay he sel d (valBound_grow hsel (sc.trans ce)) (valBound_grow hd ce)).records.returns
      (mul_cells zero one cells)).bind fun p f hf _ ⟨hp, pc⟩ => ?_
    exact assertEq_records hf hp (constant_bound 0 f) (.inr (.inl pc))
  · exact Records.pure hc trivial

private theorem guard_records {s : Builder} (hs : Allocated s) {p : Prop} [Decidable p] (h : p) :
    Records s (guard p) (fun _ _ => True) := by
  simpa [h] using Records.pure (α := Unit) (P := fun _ _ => True) hs (a := ()) trivial

private theorem records_mapM {α β : Type} {s : Builder} {f : α → Build β} {B : β → Builder → Prop}
    {R : α → β → Prop} (grow : ∀ {y b c}, B y b → b.values.size ≤ c.values.size → B y c) (hs : Allocated s)
    (xs : List α) (each : ∀ x ∈ xs, ∀ t, Allocated t → s.values.size ≤ t.values.size →
      Records t (f x) (fun y b => B y b ∧ R x y)) :
    Records s (xs.mapM f) (fun ys b => (∀ y ∈ ys, B y b) ∧ List.Forall₂ R xs ys) := by
  induction xs generalizing s with
  | nil => exact Records.pure hs ⟨by simp, .nil⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (each x (by simp) s hs le_rfl).bind fun y b hb sb ⟨hy, rx⟩ => ?_
    refine (ih hb fun z hz t ht bt => each z (by simp [hz]) t ht (sb.trans bt)).bind
      fun ys c hc bc ⟨hys, rs⟩ => ?_
    exact Records.pure hc ⟨fun v hv => (List.mem_cons.mp hv).elim (fun e => e ▸ grow hy bc) (hys v), .cons rx rs⟩

private theorem forall₂_map {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    (law : ∀ a b, R a b → g b = f a) {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    ys.map g = xs.map f := by
  induction h with
  | nil => rfl
  | cons r _ ih => simp [law _ _ r, ih]

/-- The selection of words records and bounds its words. -/
theorem Mux.vector_records {n : Nat} {s : Builder} (hs : Allocated s) {sel : Val} {on keep : Vector Word n}
    (hsel : ValBound sel s) (ho : Bounded on s) (hk : Bounded keep s) :
    Records s (Mux.mux on sel keep) Bounded := by
  refine (constant_replay hs 0).records.bind fun pad b hb sb hp => ?_
  refine (records_mapM (B := fun ws c => ∀ w ∈ ws, w < c.values.size)
    (R := fun (p : List Word × List Word) ws => ws.length = p.1.length) (fun h z w hw => (h w hw).trans_le z) hb _
    ?_).bind fun groups c hc bc ⟨hg, rel⟩ => ?_
  · rintro ⟨a, k⟩ m t ht bt
    have z := sb.trans bt
    refine (mux_records ht (valBound_grow hsel z)
      (group_bound (fun w hw => (ho w hw).trans_le z) (List.of_mem_zip m).1 (hp.1.trans_le bt))
      (group_bound (fun w hw => (hk w hw).trans_le z) (List.of_mem_zip m).2 (hp.1.trans_le bt))).bind
      fun v d hd _ hv => ?_
    refine (limbs_replay hd v hv).records.bind fun x e he _ hx => ?_
    exact Records.pure he ⟨fun w hw => hx w (List.mem_of_mem_take hw),
      by simpa using (groupsOfThree_spec _).2 a (List.of_mem_zip m).1⟩
  · have fst := congrArg (List.map List.length) (List.map_fst_zip (l₁ := groupsOfThree on.toList)
      (l₂ := groupsOfThree keep.toList) (by simp [groupsOfThree_length]))
    rw [List.map_map] at fst
    have length : groups.flatten.length = n := by
      rw [List.length_flatten, forall₂_map (f := List.length ∘ Prod.fst) (fun _ _ r => r) rel, fst,
        ← List.length_flatten, (groupsOfThree_spec _).1, Vector.length_toList]
    dsimp only
    split
    · refine Records.pure hc fun w hw => ?_
      obtain ⟨g, hg', hw'⟩ := List.mem_flatten.mp (by simpa using hw)
      exact hg g hg' w hw'
    · contradiction

/-- The selection of two sponges with the same pending tags and the same kind of retained challenge records, bounds
the sponge, and keeps the tags and the kind. -/
theorem Mux.sponge_records {s : Builder} (hs : Allocated s) {sel : Val} {on keep : Sponge} (hsel : ValBound sel s)
    (ho : SpongeBound on s) (hk : SpongeBound keep s) (tags : on.pending.map Prod.snd = keep.pending.map Prod.snd)
    (ground : on.ground.isSome = keep.ground.isSome) :
    Records s (Mux.mux on sel keep) (fun p t => SpongeBound p t ∧ p.pending.map Prod.snd = on.pending.map Prod.snd ∧
      p.ground.isSome = on.ground.isSome) := by
  refine (guard_records hs tags).bind fun _ b hb sb _ => ?_
  refine (guard_records hb ground).bind fun _ c hc bc _ => ?_
  refine (records_mapM (B := fun p t => ValBound p.1 t) (R := fun q p => p.2 = q.1.2)
    (fun {p _ _} h z => valBound_grow (v := p.1) h z) hc _ ?_).bind fun pending d hd cd ⟨hp, rel⟩ => ?_
  · rintro ⟨⟨x, tag⟩, ⟨y, _⟩⟩ m t ht ct
    have z := sb.trans (bc.trans ct)
    exact (mux_records ht (valBound_grow hsel z) (valBound_grow (ho.pending _ (List.of_mem_zip m).1) z)
      (valBound_grow (hk.pending _ (List.of_mem_zip m).2) z)).bind fun v e he _ hv => Records.pure he ⟨hv, rfl⟩
  have z := sb.trans (bc.trans cd)
  refine (Mux.vector_records hd (valBound_grow hsel z) (ho.state.grow z) (hk.state.grow z)).bind
    fun state e he de hst => ?_
  have kept : pending.map Prod.snd = on.pending.map Prod.snd := by
    have fst := congrArg (List.map Prod.snd) (List.map_fst_zip (l₁ := on.pending) (l₂ := keep.pending)
      (by simpa using (congrArg List.length tags).le))
    rw [List.map_map] at fst
    rw [forall₂_map (f := fun (q : (Val × UInt64) × (Val × UInt64)) => q.1.2) (fun _ _ r => r) rel]
    exact fst
  dsimp only
  split
  · rename_i a b ha hb'
    rw [bind_map_left]
    refine (mux_records he (valBound_grow hsel (z.trans de)) (valBound_grow (ho.ground a ha) (z.trans de))
      (valBound_grow (hk.ground b hb') (z.trans de))).bind fun v f hf ef hv => ?_
    exact Records.pure hf ⟨⟨hst.grow ef, fun q hq => valBound_grow (hp q hq) (de.trans ef),
      fun _ e => by cases e; exact hv⟩, kept, by simp [ha]⟩
  · rename_i none'
    have empty : on.ground = none := by
      cases ha : on.ground with
      | none => rfl
      | some a =>
        cases hb' : keep.ground with
        | none => simp [ha, hb'] at ground
        | some b => exact (none' a b ha hb').elim
    exact Records.pure he ⟨⟨hst, fun q hq => valBound_grow (hp q hq) de, fun _ e => nomatch e⟩, kept,
      by simp [empty]⟩

/-- A guarded read records where its step records from the transcript and from the transcript with the empty
proof. -/
theorem readIf_records {α : Type} {P : α → Builder → Prop} (sel : Val) {step : Walk α} {s : Builder}
    {t : Transcript} (real : RecordingStage s t step P)
    (empty : RecordingStage s { t with cursor := { proof := [] }, reads := false } step P) :
    RecordingStage s t (Transcript.readIf sel step) P := by
  by_cases one : sel.assigned (s.values[·]!) = 1
  · obtain ⟨a, u, b, run, hb, sb, hu, hp⟩ := real
    exact ⟨a, { u with units := u.units.push (t.front.size, u.front.size, sel) }, b,
      by rw [readIf_run, ite_eq_left one, run]; rfl, hb, sb, hu, hp⟩
  · obtain ⟨a, u, b, run, hb, sb, hu, hp⟩ := empty
    exact ⟨a, { u with cursor := t.cursor, reads := t.reads, units := u.units.push (t.front.size, u.front.size, sel) },
      b, by rw [readIf_run, ite_eq_right one, run]; rfl, hb, sb, hu, hp⟩

/-- A switched step records and bounds its output by `B`, where its step records from both cursors and keeps the
pending tags of the sponge, and the selection of its output records. -/
theorem switched_records {α : Type} [Mux α] {B : α → Builder → Prop} (sel : Val) (keep : α) {step : Walk α}
    {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (hsel : ValBound sel s) (hk : B keep s)
    (grow : ∀ {x b c}, B x b → b.values.size ≤ c.values.size → B x c) (real : RecordingStage s t step B)
    (empty : RecordingStage s { t with cursor := { proof := [] }, reads := false } step B)
    (tags : ∀ {t' : Transcript} {a u b}, t'.sponge = t.sponge → (step.run t').run s = some ((a, u), b) →
      u.sponge.pending.map Prod.snd = t.sponge.pending.map Prod.snd)
    (out : ∀ a b, Allocated b → s.values.size ≤ b.values.size → B a b → Records b (Mux.mux a sel keep) B) :
    RecordingStage s t (Transcript.switched sel keep step) B := by
  by_cases one : sel = .constant 1
  · subst one; simpa using real
  by_cases zero : sel = .constant 0
  · subst zero; simpa using (Stage.pure hs ht hk).recording
  obtain ⟨o, v, b, run, hb, sb, hv, ho⟩ := readIf_records sel real empty
  have kept : v.sponge.pending.map Prod.snd = t.sponge.pending.map Prod.snd := by
    rw [readIf_run] at run
    obtain ⟨⟨⟨y, w⟩, c⟩, branch, e⟩ := Option.map_eq_some_iff.mp run
    cases e
    split at branch
    · exact tags (u := w) rfl branch
    · obtain ⟨⟨⟨z, w'⟩, d⟩, stepRun, e⟩ := Option.map_eq_some_iff.mp branch
      cases e
      exact tags (t' := { t with cursor := { proof := [] }, reads := false }) (u := w') rfl stepRun
  obtain ⟨p, c, pRun, hc, bc, hp, -, pGround⟩ := Mux.sponge_records hb (valBound_grow hsel sb) hv.1
    (ht.grow sb).1 kept (by rw [hv.2, ht.2])
  obtain ⟨x, d, xRun, hd, cd, hx⟩ := out o c hc (sb.trans bc) (grow ho bc)
  refine ⟨x, { v with sponge := p }, d, ?_, hd, sb.trans (bc.trans cd), Ready.grow ⟨hp, ?_⟩ cd, hx⟩
  · rw [switched_of_ne one zero]
    simp [run, pRun, xRun]
  · rw [hv.2] at pGround
    simpa using pGround

end VerifierCircuit.Proof
