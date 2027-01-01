module

public import VerifierCircuit.Proof.Switch
public import VerifierCircuit.Proof.MerkleGadgets
public import VerifierCircuit.Proof.WhirSteps
import Mathlib.Algebra.CharP.Two
import Batteries.Control.Lemmas
import LeanPcs.Field
import LeanPcs.Protocol.OpenPruned

/-! # Switched steps for each satisfying assignment

`mux` reads as `sel (on + off) + off`, and `assertEqIf` holds `sel (a + b) = 0`. `MuxChecked` is the reading of a
selection where the selector evaluates to one or to zero, with an instance for `Unit`, `Val`, `List`, `Vector Word n`,
`α × β` and `Sponge`. `MuxReplay` and `sponge_replay` say that the selection succeeds for any hints. The run of
`readIf`, `switched` and `grindCheckIf` from a transcript (the form of `Walked`) reads as the step where the selector
evaluates to one. `switched` reads as `keep` and the sponge before the step where it evaluates to zero.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit

private theorem select_at_one (a b : E) : 1 * (a + b) + b = a := by
  rw [one_mul, add_assoc, CharTwo.add_self_eq_zero, add_zero]

private theorem select_at_zero (a b : E) : 0 * (a + b) + b = b := by
  rw [zero_mul, zero_add]

private theorem eval_fromLimbs (w : Word → UInt64) (x : Ext) : eval w (Val.fromLimbs x) = readExt w x := by
  simp [eval, Val.fromLimbs]

/-- A run that keeps the builder where it succeeds. -/
private theorem Checked.stays {α : Type} {s : Builder} (hs : Allocated s) {f : Build α} {Q : Prop}
    (same : ∀ {a t}, f.run s = some (a, t) → t = s ∧ Q) : Checked s f (fun _ _ => Q) (fun _ _ => True) :=
  ⟨fun he => by
    obtain ⟨rfl, q⟩ := same he
    exact ⟨hs, Nat.le_refl _, q, fun _ _ h => ⟨h, trivial⟩⟩⟩

private theorem guard_run {p : Prop} [Decidable p] {s t : Builder} {a : Unit}
    (he : (guard p : Build Unit).run s = some (a, t)) : t = s ∧ p := by
  by_cases hp : p
  · simp [guard, hp] at he
    exact ⟨he.symm, hp⟩
  · simp [guard, hp, StateT.run_failure, Option.failure_eq_none] at he

private theorem map_eq_of_forall₂ {α γ δ : Type} {f : α → δ} {g : γ → δ} :
    ∀ {xs : List α} {zs : List γ}, List.Forall₂ (fun x z => f x = g z) xs zs → xs.map f = zs.map g
  | _, _, .nil => rfl
  | _, _, .cons h t => by rw [List.map_cons, List.map_cons, h, map_eq_of_forall₂ t]

/-- Outputs that read as the first or the second element of each pair read as the first or the second list. -/
private theorem zip_reads {α γ δ : Type} {f : α → δ} {g : γ → δ} {xs ys : List α} {zs : List γ}
    (len : xs.length = ys.length) :
    (List.Forall₂ (fun p z => g z = f p.1) (xs.zip ys) zs → zs.map g = xs.map f) ∧
    (List.Forall₂ (fun p z => g z = f p.2) (xs.zip ys) zs → zs.map g = ys.map f) :=
  ⟨fun h => by rw [← map_eq_of_forall₂ (f := f ∘ Prod.fst) (h.imp fun _ _ e => e.symm), ← List.map_map,
      List.map_fst_zip (Nat.le_of_eq len)],
    fun h => by rw [← map_eq_of_forall₂ (f := f ∘ Prod.snd) (h.imp fun _ _ e => e.symm), ← List.map_map,
      List.map_snd_zip (Nat.le_of_eq len.symm)]⟩

private theorem zip_of_map_eq {α β : Type} {f : α → β} :
    ∀ {xs ys : List α}, xs.map f = ys.map f → ∀ p ∈ xs.zip ys, f p.1 = f p.2
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, e, p, h => by
    simp only [List.map_cons, List.cons.injEq] at e
    simp only [List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact e.1
    · exact zip_of_map_eq e.2 p h

private theorem spongeBound_size {p : Sponge} {s t : Builder} (h : SpongeBound p s)
    (size : s.values.size ≤ t.values.size) : SpongeBound p t :=
  ⟨fun i hi => Nat.lt_of_lt_of_le (h.state i hi) size, fun q hq => valBound_grow (h.pending q hq) size,
    fun x hx => valBound_grow (h.ground x hx) size⟩

/-- `mux sel on off` reads as `sel (on + off) + off`. -/
theorem mux_checked {s : Builder} (hs : Allocated s) {sel on off : Val} (hsel : ValBound sel s)
    (hon : ValBound on s) (hoff : ValBound off s) :
    Checked s (mux sel on off) ValBound
      (fun w v => eval w v = eval w sel * (eval w on + eval w off) + eval w off) := by
  unfold mux
  split
  · rename_i h
    subst h
    exact Checked.pure hs hon fun w _ => by rw [eval_constant, select_at_one]
  split
  · rename_i h
    subst h
    exact Checked.pure hs hoff fun w _ => by rw [eval_constant, select_at_zero]
  refine Checked.seq (add_checked hs hon hoff) fun d t ht st hd => ?_
  refine Checked.seq (mul_checked ht (valBound_grow hsel st) hd) fun m u hu su hm => ?_
  exact (add_checked hu hm (valBound_grow hoff (st.trans su))).imp (fun _ _ _ _ h => h)
    fun w v _ e em ed => by rw [e, em, ed]

/-- `assertEqIf sel a b` holds `sel (a + b) = 0`, so `a = b` where the selector evaluates to one. -/
theorem assertEqIf_checked {s : Builder} (hs : Allocated s) {sel a b : Val} (hsel : ValBound sel s)
    (ha : ValBound a s) (hb : ValBound b s) :
    Checked s (assertEqIf sel a b) (fun _ _ => True)
      (fun w _ => eval w sel * (eval w a + eval w b) = 0 ∧ (eval w sel = 1 → eval w a = eval w b)) := by
  suffices h : Checked s (assertEqIf sel a b) (fun _ _ => True)
      (fun w _ => eval w sel * (eval w a + eval w b) = 0) from
    h.imp (fun _ _ _ _ h => h) fun w _ _ h =>
      ⟨h, fun one => CharTwo.add_eq_zero.mp (by rwa [one, one_mul] at h)⟩
  unfold assertEqIf
  split
  · rename_i h
    subst h
    exact (Checked.assertEq hs ha hb).imp (fun _ _ _ _ h => h) fun w _ _ h => by
      rw [h, CharTwo.add_self_eq_zero, mul_zero]
  split
  · rename_i h
    subst h
    exact Checked.pure hs trivial fun w _ => by rw [eval_constant, zero_mul]
  refine Checked.seq (add_checked hs ha hb) fun d t ht st hd => ?_
  split
  · refine Checked.seq (Checked.stays ht fun he => ⟨?_, trivial⟩) fun _ t₀ ht₀ st₀ _ => ?_
    · simp [Val.value] at he
      exact he.2.symm
    refine Checked.seq (Checked.stays ht₀ fun he => ⟨(guard_run he).1, trivial⟩) fun _ t₁ ht₁ st₁ _ => ?_
    refine Checked.seq (mul_checked ht₁ (valBound_grow hsel (st.trans (st₀.trans st₁)))
      (valBound_grow hd (st₀.trans st₁))) fun m u hu _ hm => ?_
    exact (Checked.assertEq hu hm (constant_bound 0 u)).imp (fun _ _ _ _ h => h)
      fun w _ _ e em _ _ ed => by rw [← ed, ← em, e, eval_constant]
  · rename_i h
    obtain rfl : d = .constant 0 := not_not.mp h
    exact Checked.pure ht trivial fun w _ ed => by rw [← ed, eval_constant, mul_zero]

/-- The facts of a `Mux` instance. Its bounds grow with the builder, and the selection reads under `read` as `on` where
the selector evaluates to one and as `keep` where it evaluates to zero. -/
structure MuxChecked (α : Type) {β : Type} [Mux α] (Bound : α → Builder → Prop)
    (read : (Word → UInt64) → α → β) : Prop where
  grow : ∀ {x : α} {s t : Builder}, Bound x s → s.values.size ≤ t.values.size → Bound x t
  checked : ∀ {s : Builder} {sel : Val} {on keep : α}, Allocated s → ValBound sel s → Bound on s → Bound keep s →
    Checked s (Mux.mux on sel keep) Bound
      (fun w r => (eval w sel = 1 → read w r = read w on) ∧ (eval w sel = 0 → read w r = read w keep))

namespace MuxChecked

/-- A value selects as `mux`. -/
theorem val : MuxChecked Val ValBound eval :=
  ⟨fun h size => valBound_grow h size, fun hs hsel hon hkeep => (mux_checked hs hsel hon hkeep).imp
    (fun _ _ _ _ h => h) fun w _ _ e =>
      ⟨fun one => by rw [e, one, select_at_one], fun zero => by rw [e, zero, select_at_zero]⟩⟩

/-- Lists of `n` elements select element by element. -/
theorem list {α β : Type} [Mux α] {Bound : α → Builder → Prop} {read : (Word → UInt64) → α → β}
    (h : MuxChecked α Bound read) (n : Nat) :
    MuxChecked (List α) (fun xs b => xs.length = n ∧ ∀ x ∈ xs, Bound x b) (fun w => List.map (read w)) := by
  refine ⟨fun hx size => ⟨hx.1, fun x m => h.grow (hx.2 x m) size⟩, fun {s sel on keep} hs hsel hon hkeep => ?_⟩
  have len : on.length = keep.length := hon.1.trans hkeep.1.symm
  refine Checked.seq (Checked.stays hs fun he => ⟨(guard_run he).1, trivial⟩) fun _ t ht st _ => ?_
  refine (Checked.mapM _ Bound
    (fun w p r => (eval w sel = 1 → read w r = read w p.1) ∧ (eval w sel = 0 → read w r = read w p.2))
    (fun _ _ _ hb size => h.grow hb size) (on.zip keep) ht fun p mem u hu tu => ?_).imp ?_ ?_
  · obtain ⟨a, b⟩ := p
    obtain ⟨ma, mb⟩ := List.of_mem_zip mem
    exact h.checked hu (valBound_grow hsel (st.trans tu)) (h.grow (hon.2 a ma) (st.trans tu))
      (h.grow (hkeep.2 b mb) (st.trans tu))
  · intro ys b _ _ ⟨hl, hb⟩
    exact ⟨by rw [hl, List.length_zip, len, Nat.min_self, hkeep.1], hb⟩
  · intro w ys _ all _
    exact ⟨fun one => (zip_reads len).1 (all.imp fun _ _ e => e.1 one),
      fun zero => (zip_reads len).2 (all.imp fun _ _ e => e.2 zero)⟩

private theorem groupsOfThree_zip {α : Type} : ∀ (xs ys : List α), xs.length = ys.length →
    (groupsOfThree xs).length = (groupsOfThree ys).length ∧
      ∀ p ∈ (groupsOfThree xs).zip (groupsOfThree ys), p.1.length = p.2.length
  | _ :: _ :: _ :: xs, _ :: _ :: _ :: ys, h => by
    obtain ⟨h₁, h₂⟩ := groupsOfThree_zip xs ys (by simpa using h)
    exact ⟨by simp [groupsOfThree, h₁], by simpa [groupsOfThree] using h₂⟩
  | [], [], _ | [_], [_], _ | [_, _], [_, _], _ => by simp [groupsOfThree]
  | [], _ :: _, h | _ :: _, [], h | [_], _ :: _ :: _, h | _ :: _ :: _, [_], h
  | [_, _], _ :: _ :: _ :: _, h | _ :: _ :: _ :: _, [_, _], h => by
    simp only [List.length_cons, List.length_nil] at h
    omega

private theorem pad_take (pad : Word) : ∀ a : List Word, a.length ≤ 3 →
    (#v[a.getD 0 pad, a.getD 1 pad, a.getD 2 pad] : Ext).toList.take a.length = a
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _, h => by simp at h

private theorem readExt_words {w : Word → UInt64} {x y : Ext} (h : readExt w x = readExt w y) (k : Nat) :
    (x.toList.take k).map w = (y.toList.take k).map w := by
  simp only [readExt, E.ofLimbs.injEq] at h
  have e : x.toList.map w = y.toList.map w := by
    rw [← Vector.toList_map, ← Vector.toList_map]
    congr 1
    ext i hi
    simp only [Vector.getElem_map]
    match i, hi with
    | 0, _ => exact congrArg K.lane h.1
    | 1, _ => exact congrArg K.lane h.2.1
    | 2, _ => exact congrArg K.lane h.2.2
  rw [List.map_take, List.map_take, e]

/-- Words select by three, as one value of `E` each. -/
theorem vector (n : Nat) : MuxChecked (Vector Word n) Bounded (fun w v => v.map w) := by
  refine ⟨fun hx size i hi => Nat.lt_of_lt_of_le (hx i hi) size, fun {s sel on keep} hs hsel hon hkeep => ?_⟩
  obtain ⟨len, lengths⟩ := groupsOfThree_zip on.toList keep.toList (by simp)
  refine Checked.seq (Checked.ofReplay (constant_replay hs 0) fun w _ => Emits.reads (const_emits w 0))
    fun pad t ht st ⟨hpad, _⟩ => ?_
  refine Checked.seq (Checked.mapM _ (fun g b => ∀ i ∈ g, i < b.values.size)
    (fun w p g => (eval w sel = 1 → g.map w = p.1.map w) ∧ (eval w sel = 0 → g.map w = p.2.map w))
    (fun _ _ _ hg size i hi => Nat.lt_of_lt_of_le (hg i hi) size) _ ht fun p mem u hu tu => ?_)
    fun groups u hu tu ⟨_, hg⟩ => ?_
  · obtain ⟨a, b⟩ := p
    obtain ⟨ga, gb⟩ := List.of_mem_zip mem
    have same : a.length = b.length := lengths _ mem
    have short : a.length ≤ 3 := (groupsOfThree_spec on.toList).2 a ga
    have word {c : List Word} {x : Vector Word n} (hx : Bounded x s) (gc : c ∈ groupsOfThree x.toList)
        (i : Nat) : c.getD i pad < u.values.size := by
      rw [List.getD_eq_getElem?_getD]
      cases hc : c[i]? with
      | none => exact Nat.lt_of_lt_of_le hpad tu
      | some j =>
        have mem : j ∈ x.toList := by
          rw [← (groupsOfThree_spec x.toList).1]
          exact List.mem_flatten.mpr ⟨c, gc, List.mem_of_getElem? hc⟩
        exact Nat.lt_of_lt_of_le (hx j mem) (st.trans tu)
    have limbs {c : List Word} {x : Vector Word n} (hx : Bounded x s) (gc : c ∈ groupsOfThree x.toList) :
        ValBound (Val.fromLimbs #v[c.getD 0 pad, c.getD 1 pad, c.getD 2 pad]) u := by
      rintro _ ⟨⟩ i hi
      simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> exact word hx gc _
    refine Checked.seq (mux_checked hu (valBound_grow hsel (st.trans tu)) (limbs hon ga) (limbs hkeep gb))
      fun v c hc _ hv => ?_
    refine Checked.seq (limbs_checked hc hv) fun d e he _ hd => ?_
    refine Checked.pure he (fun i hi => hd i (List.mem_of_mem_take hi)) fun w _ ed ev =>
      ⟨fun one => ?_, fun zero => ?_⟩
    · rw [readExt_words (ed.trans (ev.trans (by rw [one, select_at_one, eval_fromLimbs]))), pad_take pad a short]
    · rw [readExt_words (ed.trans (ev.trans (by rw [zero, select_at_zero, eval_fromLimbs]))), same,
        pad_take pad b (same ▸ short)]
  · dsimp only
    split
    · refine Checked.pure hu (fun i hi => ?_) fun w _ all _ => ⟨fun one => ?_, fun zero => ?_⟩
      · obtain ⟨g, mg, ig⟩ : ∃ g ∈ groups, i ∈ g := by simpa using hi
        exact hg g mg i ig
      · rw [← Vector.toList_inj, Vector.toList_map, Vector.toList_map]
        simp only [Vector.toList_mk]
        rw [List.map_flatten, (zip_reads len).1 (all.imp fun _ _ e => e.1 one), ← List.map_flatten,
          (groupsOfThree_spec on.toList).1]
      · rw [← Vector.toList_inj, Vector.toList_map, Vector.toList_map]
        simp only [Vector.toList_mk]
        rw [List.map_flatten, (zip_reads len).2 (all.imp fun _ _ e => e.2 zero), ← List.map_flatten,
          (groupsOfThree_spec keep.toList).1]
    · exact ⟨fun he => by simp [StateT.run_failure, Option.failure_eq_none] at he⟩

/-- Pairs select side by side. -/
theorem prod {α β γ δ : Type} [Mux α] [Mux β] {A : α → Builder → Prop} {B : β → Builder → Prop}
    {ra : (Word → UInt64) → α → γ} {rb : (Word → UInt64) → β → δ} (ha : MuxChecked α A ra)
    (hb : MuxChecked β B rb) :
    MuxChecked (α × β) (fun p b => A p.1 b ∧ B p.2 b) (fun w p => (ra w p.1, rb w p.2)) := by
  refine ⟨fun h size => ⟨ha.grow h.1 size, hb.grow h.2 size⟩, fun {s sel on keep} hs hsel hon hkeep => ?_⟩
  refine Checked.seq (ha.checked hs hsel hon.1 hkeep.1) fun x t ht st hx => ?_
  refine Checked.seq (hb.checked ht (valBound_grow hsel st) (hb.grow hon.2 st) (hb.grow hkeep.2 st))
    fun y u hu tu hy => ?_
  exact Checked.pure hu ⟨ha.grow hx tu, hy⟩ fun w _ ey ex =>
    ⟨fun one => Prod.ext (ex.1 one) (ey.1 one), fun zero => Prod.ext (ex.2 zero) (ey.2 zero)⟩

private theorem readSponge_eq {w : Word → UInt64} {p q : Sponge} (state : p.state.map w = q.state.map w)
    (pending : p.pending.map (fun x => (eval w x.1, x.2)) = q.pending.map (fun x => (eval w x.1, x.2)))
    (ground : p.ground.map (eval w) = q.ground.map (eval w)) : readSponge w p = readSponge w q := by
  have form (r : Sponge) : readSponge w r = ⟨r.state.map w,
      (r.pending.map (fun x => (eval w x.1, x.2))).map (Prod.map id UInt64.toNat), r.ground.map (eval w)⟩ := by
    rw [List.map_map]
    rfl
  rw [form p, form q, state, pending, ground]

/-- Sponges without a retained challenge select each lane and each pending value. -/
theorem sponge : MuxChecked Sponge (fun p b => SpongeBound p b ∧ p.ground = none) readSponge := by
  refine ⟨fun h size => ⟨spongeBound_size h.1 size, h.2⟩, fun {s sel on keep} hs hsel hon hkeep => ?_⟩
  obtain ⟨⟨state, pending, -⟩, hg⟩ := hon
  obtain ⟨⟨state', pending', -⟩, hg'⟩ := hkeep
  obtain ⟨on₁, on₂, on₃⟩ := on
  obtain ⟨keep₁, keep₂, keep₃⟩ := keep
  simp only at hg hg' state pending state' pending'
  subst hg hg'
  refine Checked.seq (Checked.stays hs fun he => guard_run he) fun _ t ht st tags => ?_
  refine Checked.seq (Checked.stays ht fun he => ⟨(guard_run he).1, trivial⟩) fun _ t₁ ht₁ st₁ _ => ?_
  have len : on₂.length = keep₂.length := by simpa using congrArg List.length tags
  refine Checked.seq (Checked.mapM _ (fun q b => ValBound q.1 b)
    (fun w (p : (Val × UInt64) × (Val × UInt64)) (q : Val × UInt64) =>
      (eval w sel = 1 → (eval w q.1, q.2) = (eval w p.1.1, p.1.2)) ∧
      (eval w sel = 0 → (eval w q.1, q.2) = (eval w p.2.1, p.2.2)))
    (fun q _ _ hq size => valBound_grow (v := q.1) hq size) _ ht₁ fun p mem u hu tu => ?_)
    fun ps u hu tu ⟨_, hps⟩ => ?_
  · obtain ⟨⟨a, tag⟩, ⟨b, tag'⟩⟩ := p
    have same : tag = tag' := zip_of_map_eq tags _ mem
    obtain ⟨ma, mb⟩ := List.of_mem_zip mem
    have size := st.trans (st₁.trans tu)
    refine Checked.seq (mux_checked hu (valBound_grow hsel size) (valBound_grow (pending _ ma) size)
      (valBound_grow (pending' _ mb) size)) fun v c hc _ hv => ?_
    exact Checked.pure hc hv fun w _ e => ⟨fun one => by simp only [e, one, select_at_one],
      fun zero => by simp only [e, zero, select_at_zero, same]⟩
  have size := st.trans (st₁.trans tu)
  refine Checked.seq ((vector 25).checked hu (valBound_grow hsel size) (fun i hi => Nat.lt_of_lt_of_le
    (state i hi) size) (fun i hi => Nat.lt_of_lt_of_le (state' i hi) size)) fun lanes c hc uc hlanes => ?_
  refine Checked.pure hc ⟨⟨hlanes, fun q hq => valBound_grow (hps q hq) uc, by simp⟩, rfl⟩
    fun w _ el all _ _ => ⟨fun one => ?_, fun zero => ?_⟩
  · exact readSponge_eq (el.1 one) ((zip_reads len).1 (all.imp fun _ _ e => e.1 one)) rfl
  · exact readSponge_eq (el.2 zero) ((zip_reads len).2 (all.imp fun _ _ e => e.2 zero)) rfl

end MuxChecked

private theorem guard_replay {s : Builder} (hs : Allocated s) {p : Prop} [Decidable p] (h : p) :
    Replay s (guard p : Build Unit) (fun _ _ => True) := by
  rw [show (guard p : Build Unit) = pure () by simp [guard, h]]
  exact Replay.pure hs trivial

private theorem replay_mapM {α β : Type} {f : α → Build β} {P : α → β → Builder → Prop} (xs : List α)
    {s : Builder} (hs : Allocated s) (grow : ∀ {a b c d}, P a b c → c.values.size ≤ d.values.size → P a b d)
    (step : ∀ a ∈ xs, ∀ t, Allocated t → s.values.size ≤ t.values.size → Replay t (f a) (P a)) :
    Replay s (xs.mapM f) (fun ys t => List.Forall₂ (fun a b => P a b t) xs ys) := by
  induction xs generalizing s with
  | nil => exact Replay.pure hs .nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (step x (by simp) s hs (Nat.le_refl _)).bind fun y t ht st hy => ?_
    refine (ih ht fun a ha u hu tu => step a (by simp [ha]) u hu (st.size.trans tu)).bind fun ys u hu tu all => ?_
    exact Replay.pure hu (.cons (grow hy tu.size) all)

private theorem forall₂_mem {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | _, _, .nil, _, h => nomatch h
  | x :: _, _, .cons r t, y, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨x, List.mem_cons_self .., r⟩
    · obtain ⟨x', hx, r'⟩ := forall₂_mem t y h
      exact ⟨x', List.mem_cons_of_mem _ hx, r'⟩

/-- `mux` succeeds for any hints. -/
theorem mux_replay {s : Builder} (hs : Allocated s) {sel on off : Val} (hsel : ValBound sel s)
    (hon : ValBound on s) (hoff : ValBound off s) : Replay s (mux sel on off) ValBound := by
  unfold mux
  split
  · exact Replay.pure hs hon
  split
  · exact Replay.pure hs hoff
  refine (add_replay hs on off hon hoff).bind fun d t ht st hd => ?_
  refine (mul_replay ht sel d (valBound_grow hsel st.size) hd).bind fun m u hu tu hm => ?_
  exact add_replay hu m off hm (valBound_grow hoff (st.size.trans tu.size))

/-- The selections of a `Mux` instance succeed for any hints and keep the bounds `Bound`. -/
def MuxReplay (α : Type) [Mux α] (Bound : α → Builder → Prop) : Prop :=
  ∀ {s : Builder} {sel : Val} {on keep : α}, Allocated s → ValBound sel s → Bound on s → Bound keep s →
    Replay s (Mux.mux on sel keep) Bound

namespace MuxReplay

/-- A value selects as `mux`. -/
theorem val : MuxReplay Val ValBound := fun hs hsel hon hkeep => mux_replay hs hsel hon hkeep

/-- Lists of `n` elements select element by element. -/
theorem list {α : Type} [Mux α] {Bound : α → Builder → Prop}
    (grow : ∀ {x : α} {s t : Builder}, Bound x s → s.values.size ≤ t.values.size → Bound x t)
    (h : MuxReplay α Bound) (n : Nat) : MuxReplay (List α) (fun xs b => xs.length = n ∧ ∀ x ∈ xs, Bound x b) := by
  intro s sel on keep hs hsel hon hkeep
  have len : on.length = keep.length := hon.1.trans hkeep.1.symm
  refine (guard_replay hs len).bind fun _ t ht st _ => ?_
  refine (replay_mapM (P := fun _ y b => Bound y b) _ ht (fun hy size => grow hy size) fun p mem u hu tu => ?_).imp
    fun ys u _ _ all => ⟨by rw [← all.length_eq, List.length_zip, len, Nat.min_self, hkeep.1], fun y hy => ?_⟩
  · obtain ⟨a, b⟩ := p
    obtain ⟨ma, mb⟩ := List.of_mem_zip mem
    exact h hu (valBound_grow hsel (st.size.trans tu)) (grow (hon.2 a ma) (st.size.trans tu))
      (grow (hkeep.2 b mb) (st.size.trans tu))
  · obtain ⟨_, _, hy⟩ := forall₂_mem all y hy
    exact hy

/-- Words select by three, as one value of `E` each. -/
theorem vector (n : Nat) : MuxReplay (Vector Word n) Bounded := by
  intro s sel on keep hs hsel hon hkeep
  obtain ⟨len, -⟩ := MuxChecked.groupsOfThree_zip on.toList keep.toList (by simp)
  refine (constant_replay hs 0).bind fun pad t ht st ⟨hpad, _⟩ => ?_
  have grow {p : List Word × List Word} {g : List Word} {c d : Builder}
      (hg : g.length = p.1.length ∧ ∀ i ∈ g, i < c.values.size) (size : c.values.size ≤ d.values.size) :
      g.length = p.1.length ∧ ∀ i ∈ g, i < d.values.size := ⟨hg.1, fun i hi => Nat.lt_of_lt_of_le (hg.2 i hi) size⟩
  refine (replay_mapM (P := fun p g b => g.length = p.1.length ∧ ∀ i ∈ g, i < b.values.size) _ ht grow
    fun p mem u hu tu => ?_).bind
    fun groups u hu tu all => ?_
  · obtain ⟨a, b⟩ := p
    obtain ⟨ga, gb⟩ := List.of_mem_zip mem
    have short : a.length ≤ 3 := (groupsOfThree_spec on.toList).2 a ga
    have word {c : List Word} {x : Vector Word n} (hx : Bounded x s) (gc : c ∈ groupsOfThree x.toList)
        (i : Nat) : c.getD i pad < u.values.size := by
      rw [List.getD_eq_getElem?_getD]
      cases hc : c[i]? with
      | none => exact Nat.lt_of_lt_of_le hpad tu
      | some j =>
        have mem : j ∈ x.toList := by
          rw [← (groupsOfThree_spec x.toList).1]
          exact List.mem_flatten.mpr ⟨c, gc, List.mem_of_getElem? hc⟩
        exact Nat.lt_of_lt_of_le (hx j mem) (st.size.trans tu)
    have limbs {c : List Word} {x : Vector Word n} (hx : Bounded x s) (gc : c ∈ groupsOfThree x.toList) :
        ValBound (Val.fromLimbs #v[c.getD 0 pad, c.getD 1 pad, c.getD 2 pad]) u := by
      rintro _ ⟨⟩ i hi
      simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> exact word hx gc _
    refine (mux_replay hu (valBound_grow hsel (st.size.trans tu)) (limbs hon ga) (limbs hkeep gb)).bind
      fun v c hc _ hv => ?_
    refine (limbs_replay hc v hv).bind fun d e he _ hd => ?_
    exact Replay.pure he ⟨by simp [short], fun i hi => hd i (List.mem_of_mem_take hi)⟩
  have total : groups.flatten.length = n := by
    rw [List.length_flatten, (zip_reads len).1 (all.imp fun _ _ e => e.1), ← List.length_flatten,
      (groupsOfThree_spec on.toList).1, Vector.length_toList]
  simp only [total, ↓reduceDIte]
  refine Replay.pure hu fun i hi => ?_
  obtain ⟨g, mg, ig⟩ : ∃ g ∈ groups, i ∈ g := by simpa using hi
  obtain ⟨_, _, _, hg⟩ := forall₂_mem all g mg
  exact hg i ig

/-- Pairs select side by side. -/
theorem prod {α β : Type} [Mux α] [Mux β] {A : α → Builder → Prop} {B : β → Builder → Prop}
    (grow : ∀ {x : α} {s t : Builder}, A x s → s.values.size ≤ t.values.size → A x t)
    (growB : ∀ {y : β} {s t : Builder}, B y s → s.values.size ≤ t.values.size → B y t)
    (ha : MuxReplay α A) (hb : MuxReplay β B) : MuxReplay (α × β) (fun p b => A p.1 b ∧ B p.2 b) := by
  intro s sel on keep hs hsel hon hkeep
  refine (ha hs hsel hon.1 hkeep.1).bind fun x t ht st hx => ?_
  refine (hb ht (valBound_grow hsel st.size) (growB hon.2 st.size) (growB hkeep.2 st.size)).bind fun y u hu tu hy => ?_
  exact Replay.pure hu ⟨grow hx tu.size, hy⟩

end MuxReplay

/-- The selection of two sponges without a retained challenge and with the same pending tags succeeds for any hints. -/
theorem sponge_replay {s : Builder} (hs : Allocated s) {sel : Val} {on keep : Sponge} (hsel : ValBound sel s)
    (hon : SpongeBound on s ∧ on.ground = none) (hkeep : SpongeBound keep s ∧ keep.ground = none)
    (tags : on.pending.map Prod.snd = keep.pending.map Prod.snd) :
    Replay s (Mux.mux on sel keep) (fun p b => SpongeBound p b ∧ p.ground = none) := by
  obtain ⟨⟨state, pending, -⟩, hg⟩ := hon
  obtain ⟨⟨state', pending', -⟩, hg'⟩ := hkeep
  obtain ⟨on₁, on₂, on₃⟩ := on
  obtain ⟨keep₁, keep₂, keep₃⟩ := keep
  simp only at hg hg' state pending state' pending' tags
  subst hg hg'
  refine (guard_replay hs tags).bind fun _ t ht st _ => ?_
  refine (guard_replay ht rfl).bind fun _ t₁ ht₁ st₁ _ => ?_
  refine (replay_mapM (P := fun _ q b => ValBound q.1 b) _ ht₁
    (fun {_ q _ _} hq size => valBound_grow (v := q.1) hq size) fun p mem u hu tu => ?_).bind
    fun ps u hu tu all => ?_
  · obtain ⟨⟨a, tag⟩, ⟨b, tag'⟩⟩ := p
    obtain ⟨ma, mb⟩ := List.of_mem_zip mem
    have size := st.size.trans (st₁.size.trans tu)
    exact (mux_replay hu (valBound_grow hsel size) (valBound_grow (pending _ ma) size)
      (valBound_grow (pending' _ mb) size)).bind fun v c hc _ hv => Replay.pure hc hv
  have size := st.size.trans (st₁.size.trans tu.size)
  refine (MuxReplay.vector 25 hu (valBound_grow hsel size) (fun i hi => Nat.lt_of_lt_of_le (state i hi) size)
    (fun i hi => Nat.lt_of_lt_of_le (state' i hi) size)).bind fun lanes c hc uc hlanes => ?_
  refine Replay.pure hc ⟨⟨hlanes, fun q hq => ?_, by simp⟩, rfl⟩
  obtain ⟨_, _, hq'⟩ := forall₂_mem all q hq
  exact valBound_grow hq' uc.size

/-- At a selector that is not a constant, the run of `switched` is the run of `readIf`, then the selection of the
sponge and of the output. -/
theorem switched_run_eq {α : Type} [Mux α] {sel : Val} (one : sel ≠ .constant 1) (zero : sel ≠ .constant 0)
    (keep : α) (step : Walk α) (t : Transcript) :
    (Transcript.switched sel keep step).run t = (do
      let r ← (Transcript.readIf sel step).run t
      let p ← Mux.mux r.2.sponge sel t.sponge
      let y ← Mux.mux r.1 sel keep
      pure (y, { r.2 with sponge := p })) := by
  rw [switched_of_ne one zero]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, monadLift_self, bind_assoc,
    pure_bind]

private theorem bits_checked {s : Builder} (hs : Allocated s) {i : Word} (hi : i < s.values.size) :
    Checked s (bits i 0) (fun bs b => ∀ x ∈ bs, ValBound x b)
      (fun w bs => ∃ ids : List Word, bs = ids.map Val.ofWord ∧ ids.length = 64 ∧
        ids.map w = bitValues (w i) 0 ids.length) := by
  obtain ⟨ids, t, run, len, bound, _, checks⟩ := bits_replay hs i hi 0 (by omega)
  constructor
  intro bs b he
  rw [run] at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  refine ⟨checks.allocated, checks.size, fun x hx => ?_, fun w base hw => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact ofWord_bound checks.allocated (bound j hj)
  · have hbase : Base w := ⟨base.zero, base.one⟩
    obtain ⟨cp, window⟩ := (checks.copies w hbase hw.1).mp hw.2
    exact ⟨⟨checks.back w hbase hw.1, cp⟩, ids, rfl, len, window.2⟩

private theorem pow_of_bits {w : Word → UInt64} (hz : w 0 = 0) {i : Word} {ids : List Word} {n : Nat}
    (hn : n ≤ ids.length) (window : ids.map w = bitValues (w i) 0 ids.length)
    (zero : ∀ x ∈ (ids.map Val.ofWord).take n, eval w x = 0) : Spec.Verifier.Compile.powOk n (w i) = true := by
  refine decide_eq_true (Nat.eq_of_testBit_eq fun k => ?_)
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hk : k < n
  · have hj : k < ids.length := by omega
    have e := zero (Val.ofWord ids[k]) (List.mem_iff_getElem.mpr ⟨k, by simp; omega, by simp⟩)
    rw [ofWord_eval w hz, ← LeanPcs.Field.ofK_zero] at e
    have wk : w ids[k] = 0 := congrArg K.lane (LeanPcs.Field.ofK_injective e)
    have bit := congrArg (·[k]?) window
    simp [bitValues, bitWord, hj, wk] at bit
    simp [hk, bit]
  · simp [hk]

open Spec.Verifier.Compile in
/-- `grindCheckIf sel n` (the form of `Walked`) is the stock grind where the selector evaluates to one. -/
theorem grindCheckIf_checked {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) {sel : Val}
    (hsel : ValBound sel s) (n : Nat) :
    Checked s ((Transcript.grindCheckIf sel n).run t) (fun r b => SpongeBound r.2.sponge b)
      (fun w r => eval w sel = 1 → FrontRun w t r.2 (VerifierProgram.grindProofOfWork n) ()) := by
  by_cases whole : sel = .constant 1 ∨ n = 0
  · simp only [Transcript.grindCheckIf, whole, ↓reduceIte]
    exact (grindCheck_checked hs ht n).imp (fun _ _ _ _ h => h) fun _ _ _ h _ => h
  by_cases hn : n ≤ 64
  swap
  · exact ⟨fun he => by simp [Transcript.grindCheckIf, whole, guard, hn, StateT.run_failure,
      Option.failure_eq_none] at he⟩
  simp only [Transcript.grindCheckIf, whole, guard, hn, ↓reduceIte, pure_bind]
  rw [StateT.run_bind]
  refine Checked.seq (Checked.ofReplay (next_replay hs t) fun w _ => next_prefix w t)
    fun ⟨v, u⟩ b hb sb ⟨hv, hu, _⟩ => ?_
  have hg : u.sponge.ground = none := by rw [hu]; exact ht.2
  have hps : SpongeBound u.sponge b := by rw [hu]; exact spongeBound_size ht.1 sb
  simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set,
    StateT.run_pure, bind_assoc, pure_bind]
  refine Checked.seq (Checked.ofReplay (nonce_replay hb hps hv hg) fun w base =>
    absorbNonce_reads w base.zero base.one u.sponge v hg) fun ⟨i, p⟩ c hc bc ⟨hi, hp⟩ => ?_
  refine Checked.seq (bits_checked hc hi) fun bs d hd cd hbs => ?_
  refine Checked.seq (Kept.loop (bs.take n) () _ (fun _ _ q => d.values.size ≤ q.values.size)
    (fun w pre _ => ∀ x ∈ pre, eval w sel * (eval w x + eval w (.constant 0)) = 0) hd (Nat.le_refl _)
    (fun _ _ x hx => nomatch hx) fun pre x rest _ q u' split hq dq _ _ => ?_) fun r e he _ ⟨sp, fr, de⟩ => ?_
  · have hx : x ∈ bs := List.mem_of_mem_take (split ▸ List.mem_append_right pre (List.mem_cons_self ..))
    refine Kept.seq (Kept.lift (assertEqIf_checked hq (valBound_grow hsel (sb.trans (bc.trans (cd.trans dq))))
      (valBound_grow (hbs x hx) dq) (constant_bound 0 q))) fun _ u'' q' _ _ hq' qq' _ => ?_
    exact Kept.pure hq' u'' ⟨(), rfl, dq.trans qq'⟩ fun w _ e pre' => ⟨(), rfl, fun y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · exact pre' y hy
      · rw [List.mem_singleton.mp hy]; exact e.1⟩
  refine Checked.pure he (sp ▸ spongeBound_size hp (cd.trans de)) fun w base zero hbits nonce front one => ?_
  obtain ⟨ids, rfl, len, window⟩ := hbits
  obtain ⟨cells, hfront, -, bytes⟩ := front
  have pow : powOk n (w i) = true := pow_of_bits base.zero (by omega) window fun x hx => by
    simpa [one] using zero x hx
  refine ⟨cells, [eval w v], fr ▸ hfront, fun rest roots log => ?_⟩
  have ground : (readSponge w t.sponge).ground = none := by simp [readSponge, ht.2]
  change (w i, readSponge w p) = absorbNonce (m := Id) keccakF1600 (readSponge w u.sponge) (eval w v) at nonce
  rw [hu] at nonce
  simp only [stockRun, VerifierProgram.grindProofOfWork, show n ≠ 0 from fun h => whole (.inr h), ite_false, stockState,
    Spec.Verifier.Compile.run, bytes, LeanPcs.Protocol.Compile.takeScalar_toBytes_append, ground, bind, ← nonce,
    pow, ite_true, sp]
  rfl

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {i : Nat} {x : α}, xs[i]? = some x →
      ∃ y, ys[i]? = some y ∧ R x y
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons r _, 0, _, h => ⟨_, rfl, by simp at h; exact h ▸ r⟩
  | _, _, .cons _ rest, i + 1, _, h => forall₂_getElem? rest (by simpa using h)

theorem forall₂_of_getElem? {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (length : xs.length = ys.length) (each : ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → R x y) :
    List.Forall₂ R xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact .nil
    | cons => cases length
  | cons x xs ih =>
    cases ys with
    | nil => cases length
    | cons y ys =>
      exact .cons (each 0 x y rfl rfl) (ih (by simpa using length) fun i a b ha hb => each (i + 1) a b ha hb)

end VerifierCircuit.Proof
