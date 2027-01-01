module

public import VerifierCircuit.Proof.SizesUBase
public import VerifierCircuit.Proof.FinishRowCheck
import LeanPcs.Field

open LeanPCS

/-! # The honest recording of a one-hot

`HonestBuild s f B` says that the run of `f` from `s` exists, keeps the cells of `s` and leaves an honest builder. It is
the form of `rowCount_replay`. At a value in its interval, `OneHot.new` has an honest run that reads as the value
(`oneHot_new_replay`). `select` and `mask` record gates only (`oneHot_select_replay`, `oneHot_mask_replay`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit

/-- The run of `f` from `s` exists, keeps the cells of `s`, leaves an honest builder and bounds its result by `B`. -/
def HonestBuild {α : Type} (s : Builder) (f : Build α) (B : α → Builder → Prop) : Prop :=
  ∃ a t, f.run s = some (a, t) ∧ Allocated t ∧ Honest t ∧ s.values.size ≤ t.values.size ∧
    (∀ w, Agrees w t → Agrees w s) ∧ B a t

theorem baseWords_of_agrees {s : Builder} (hs : Allocated s) {w : Word → UInt64} (hw : Agrees w s) : BaseWords w :=
  ⟨(base_reads hs hw).2, (base_reads hs hw).1⟩

namespace HonestBuild

variable {α β : Type} {s : Builder} {f : Build α} {B : α → Builder → Prop}

theorem pure (hs : Allocated s) (h : Honest s) {a : α} (hb : B a s) : HonestBuild s (Pure.pure a) B :=
  ⟨a, s, rfl, hs, h, Nat.le_refl _, fun _ => id, hb⟩

theorem bind {g : α → Build β} {C : β → Builder → Prop} (hf : HonestBuild s f B)
    (hg : ∀ a t, Allocated t → Honest t → s.values.size ≤ t.values.size → (∀ w, Agrees w t → Agrees w s) →
      B a t → HonestBuild t (g a) C) : HonestBuild s (f >>= g) C := by
  obtain ⟨a, t, rf, ht, wt, st, at', ba⟩ := hf
  obtain ⟨b, u, rg, hu, wu, tu, au, cb⟩ := hg a t ht wt st at' ba
  exact ⟨b, u, by simp [rf, rg], hu, wu, st.trans tu, fun w hw => at' w (au w hw), cb⟩

theorem imp {C : α → Builder → Prop} (h : HonestBuild s f B) (hb : ∀ a t, B a t → C a t) : HonestBuild s f C := by
  obtain ⟨a, t, r, ht, wt, st, ag, ba⟩ := h
  exact ⟨a, t, r, ht, wt, st, ag, hb a t ba⟩

theorem withRun (h : HonestBuild s f B) : HonestBuild s f (fun a t => B a t ∧ f.run s = some (a, t)) := by
  obtain ⟨a, t, r, ht, wt, st, ag, ba⟩ := h
  exact ⟨a, t, r, ht, wt, st, ag, ba, r⟩

/-- The readings of an extract lemma hold for each assignment that agrees with the end of an honest run. -/
theorem reads {C : α → Builder → Prop} {P : (Word → UInt64) → α → Prop} (h : HonestBuild s f B) (c : Checked s f C P) :
    HonestBuild s f (fun a t => B a t ∧ ∀ w, Agrees w t → P w a) := by
  obtain ⟨a, t, r, ht, wt, st, ag, ba⟩ := h
  exact ⟨a, t, r, ht, wt, st, ag, ba, fun w hw => ((c.check r).2.2.2 w (baseWords_of_agrees ht hw) (wt w hw)).2⟩

/-- The bounds and the readings of an extract lemma hold at the end of an honest run. -/
theorem extract {C : α → Builder → Prop} {P : (Word → UInt64) → α → Prop} (h : HonestBuild s f B)
    (c : Checked s f C P) :
    HonestBuild s f (fun a t => B a t ∧ C a t ∧ ∀ w, Agrees w t → P w a) := by
  obtain ⟨a, t, r, ht, wt, st, ag, ba⟩ := h
  have k := c.check r
  exact ⟨a, t, r, ht, wt, st, ag, ba, k.2.2.1, fun w hw => (k.2.2.2 w (baseWords_of_agrees ht hw) (wt w hw)).2⟩

theorem ofReplay (h : Honest s) (r : Replay s f B) : HonestBuild s f B := by
  obtain ⟨a, t, run, ht, st, hb⟩ := r
  refine ⟨a, t, run, ht, fun w hw => ?_, st.size, fun _ => st.agrees, hb⟩
  have base := h w (st.agrees hw)
  exact ⟨st.raw w hw base.1, (st.copies w).mpr base.2⟩

theorem guard {p : Prop} [Decidable p] (hp : p) (h : HonestBuild s f B) : HonestBuild s (do guard p; f) B := by
  simpa [_root_.guard, hp] using h

theorem option {o : Option β} {x : β} {f : β → Build α} (hx : o = some x) (h : HonestBuild s (f x) B) :
    HonestBuild s (liftM o >>= f) B := by
  subst hx
  exact h

theorem present {o : Option β} {f : β → Build α} (present : o.isSome)
    (h : ∀ x, o = some x → HonestBuild s (f x) B) : HonestBuild s (liftM o >>= f) B := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp present
  exact option hx (h x hx)

theorem lift (hs : Allocated s) (h : Honest s) {o : Option α} {x : α} (hx : o = some x) (hb : B x s) :
    HonestBuild s (liftM o) B := by
  rw [← bind_pure (liftM o : Build α)]
  exact option hx (pure hs h hb)

theorem value {v : Val} {f : E → Build α} (h : HonestBuild s (f (v.assigned (s.values[·]!))) B) :
    HonestBuild s (v.value >>= f) B :=
  h

theorem assertEq (hs : Allocated s) (h : Honest s) {a b : Val} (ha : ValBound a s) (hb : ValBound b s)
    (eq : ∀ w, Agrees w s → eval w a = eval w b) : HonestBuild s (a.assertEq b) (fun _ _ => True) := by
  obtain ⟨t, r, law⟩ := assertEq_replay hs ha hb (eq _ (fun _ _ => rfl))
  refine ⟨(), t, r, law.allocated, fun w hw => ?_, law.size, fun _ => law.checks.agrees, trivial⟩
  have aw := law.checks.agrees hw
  have raw := law.raw_write w hw (h w aw).1
  exact ⟨raw, (law.copies w (baseWords_of_agrees law.allocated hw).oneExt raw).mpr ⟨(h w aw).2, eq w aw⟩⟩

theorem mapM (f : β → Build α) (B : α → Builder → Prop)
    (grow : ∀ {y : α} {s t : Builder}, B y s → s.values.size ≤ t.values.size → B y t) (xs : List β)
    (hs : Allocated s) (h : Honest s)
    (step : ∀ x ∈ xs, ∀ t, Allocated t → Honest t → s.values.size ≤ t.values.size → HonestBuild t (f x) B) :
    HonestBuild s (xs.mapM f) (fun ys t => ys.length = xs.length ∧ ∀ y ∈ ys, B y t) := by
  induction xs generalizing s with
  | nil => exact pure hs h ⟨rfl, by simp⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (step x (by simp) s hs h (Nat.le_refl _)).bind fun y t ht wt st _ hy => ?_
    refine (ih ht wt fun x' hx' u hu wu tu => step x' (by simp [hx']) u hu wu (st.trans tu)).bind
      fun ys u hu wu tu _ ⟨len, hys⟩ => pure hu wu ⟨by simp [len], fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact grow hy tu
    · exact hys z hz

/-- `mapM` with a bound of each output that depends on its input. -/
theorem mapM₂ (f : β → Build α) (B : β → α → Builder → Prop)
    (grow : ∀ {x : β} {y : α} {s t : Builder}, B x y s → s.values.size ≤ t.values.size → B x y t) (xs : List β)
    (hs : Allocated s) (h : Honest s)
    (step : ∀ x ∈ xs, ∀ t, Allocated t → Honest t → s.values.size ≤ t.values.size → HonestBuild t (f x) (B x)) :
    HonestBuild s (xs.mapM f) (fun ys t => List.Forall₂ (fun x y => B x y t) xs ys) := by
  induction xs generalizing s with
  | nil => exact pure hs h .nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (step x (by simp) s hs h (Nat.le_refl _)).bind fun y t ht wt st _ hy => ?_
    exact (ih ht wt fun x' hx' u hu wu tu => step x' (by simp [hx']) u hu wu (st.trans tu)).bind
      fun ys u hu wu tu _ hys => pure hu wu (.cons (grow hy tu) hys)

/-- A loop whose body yields and keeps an invariant of the state. -/
theorem loop (xs : List β) (init : α) (body : β → α → Build (ForInStep α)) (hs : Allocated s) (h : Honest s)
    (h0 : B init s)
    (step : ∀ x ∈ xs, ∀ b t, Allocated t → Honest t → s.values.size ≤ t.values.size → B b t →
      HonestBuild t (body x b) (fun r u => ∃ b', r = .yield b' ∧ B b' u)) :
    HonestBuild s (forIn xs init body) B := by
  induction xs generalizing s init with
  | nil => exact pure hs h h0
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine (step x (by simp) init s hs h (Nat.le_refl _) h0).bind fun r t ht wt st _ ⟨b', hr, hb'⟩ => ?_
    subst hr
    exact ih b' ht wt hb' fun y hy b u hu wu tu => step y (by simp [hy]) b u hu wu (st.trans tu)

end HonestBuild

/-- Pairs that read equal read as equal lists. -/
theorem map_of_forall₂ {α β γ : Type} {f : α → γ} {g : β → γ} {xs : List α} {ys : List β}
    (h : List.Forall₂ (fun x y => g y = f x) xs ys) : ys.map g = xs.map f := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [List.map_cons, List.map_cons, e, ih]

theorem bitsNat_testBit (N a n : Nat) :
    bitsNat ((List.range n).map fun j => N.testBit (a + j)) = (N >>> a) % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_eq_decide_div_mod_eq, bitsNat_bit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : i < n <;> simp [h, List.getD_eq_getElem?_getD]

theorem addTo_replay {s : Builder} (hs : Allocated s) (d : List (Val × Val)) (entry value : Val)
    (hd : ∀ p ∈ d, ValBound p.1 s ∧ ValBound p.2 s) (he : ValBound entry s) (hv : ValBound value s) :
    Replay s (OneHot.addTo d entry value) (fun d t => ∀ p ∈ d, ValBound p.1 t ∧ ValBound p.2 t) := by
  induction d with
  | nil =>
    refine Replay.pure hs fun p hp => ?_
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨hv, he⟩
  | cons p rest ih =>
    obtain ⟨v, sum⟩ := p
    have head := hd _ List.mem_cons_self
    rw [OneHot.addTo]
    split
    · refine (add_replay hs sum entry head.2 he).bind fun x t ht st hx => Replay.pure ht fun q hq => ?_
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨head.1.lift st, hx⟩
      · exact ⟨(hd q (.tail _ hq)).1.lift st, (hd q (.tail _ hq)).2.lift st⟩
    · refine (ih fun q hq => hd q (.tail _ hq)).bind fun r t ht st hr => Replay.pure ht fun q hq => ?_
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨head.1.lift st, head.2.lift st⟩
      · exact hr q hq

/-- `select` replays when it has one value for each entry. -/
theorem oneHot_select_replay {s : Builder} (hs : Allocated s) (o : OneHot) (values : List Val)
    (ho : OneHotBound o s) (hv : ListBound values s) (len : values.length = o.entries.length)
    (nonempty : values ≠ []) : Replay s (o.select values) ValBound := by
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  unfold OneHot.select
  simp only [len, guard_true, pure_bind]
  split
  · exact Replay.pure hs (hv first List.mem_cons_self)
  · refine (Replay.listFold _ [] (P := fun d t => ∀ p ∈ d, ValBound p.1 t ∧ ValBound p.2 t) hs
      (fun _ h => nomatch h) fun p hp b hb sb d hd => ?_).bind fun d t ht st hd => ?_
    · obtain ⟨he, hx⟩ := List.of_mem_zip hp
      exact addTo_replay hb d p.1 p.2 hd (valBound_grow (ho _ he) sb) (valBound_grow (hv _ hx) sb)
    · refine Replay.listFold _ _ (P := ValBound) ht (constant_bound 0 t) fun p hp b hb tb a ha => ?_
      have bound := hd p (List.mem_of_mem_filter hp)
      refine (mul_replay hb p.2 p.1 (valBound_grow bound.2 tb) (valBound_grow bound.1 tb)).bind
        fun m c hc bc hm => ?_
      exact add_replay hc a m (ha.lift bc) hm

/-- At a value in its interval, `OneHot.new` records the bits of the index, their equality table and the zero checks
of the entries past the interval. The run is honest and reads as the value. -/
theorem oneHot_new_replay {s : Builder} (hs : Allocated s) (h : Honest s) {low high value : Nat} (lowV : low ≤ value)
    (valueHigh : value ≤ high) :
    ∃ o t, (OneHot.new low high value).run s = some (o, t) ∧ Allocated t ∧ Honest t ∧
      s.values.size ≤ t.values.size ∧ (∀ w, Agrees w t → Agrees w s) ∧ o.low = low ∧
      o.entries.length = high - low + 1 ∧ OneHotBound o t ∧ ∀ w, Agrees w t → OneHotReads w o value := by
  have fill : high - low + 1 ≤ 2 ^ log2Ceil (high - low + 1) := (log2Ceil_le _ _).mp (Nat.le_refl _)
  let bs := (List.range (log2Ceil (high - low + 1))).map (value - low).testBit
  have runs : HonestBuild s (OneHot.new low high value) (fun o t => o.low = low ∧ o.entries.length = high - low + 1 ∧
      OneHotBound o t ∧ ∀ w, Agrees w t → o.entries.map (eval w) = indicator (high - low + 1) (value - low)) := by
    unfold OneHot.new
    refine HonestBuild.guard ⟨by omega, lowV, valueHigh⟩ (HonestBuild.guard (by omega) ?_)
    obtain ⟨ids, b, run, info, law⟩ := booleans_spec hs bs
    have named : ∀ w, Agrees w b → List.Forall₂ (fun c i => w i = if c then 1 else 0) bs ids :=
      fun w hw => info.imp fun _ _ hi => hi.2 w hw
    have wb : Honest b := by
      intro w hw
      have prev := h w (law.agrees hw)
      have raw := law.forward w hw prev.1
      refine ⟨raw, (law.copies w (base_reads law.allocated hw) raw).mpr ⟨prev.2, fun i hi => ?_⟩⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
      have e := (named w hw).get (by rw [(named w hw).length_eq]; exact hj) hj
      simp only [List.get_eq_getElem] at e
      rw [e]
      split <;> first | exact Or.inl rfl | exact Or.inr rfl
    have bound : ListBound (ids.map Val.ofWord) b := fun v hv => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
      exact ofWord_bound law.allocated (info.get (by rw [info.length_eq]; exact hj) hj).1
    have point : ∀ w, Agrees w b → (ids.map Val.ofWord).map (eval w) = bs.map fun c => if c then 1 else 0 := by
      intro w hw
      rw [List.map_map]
      refine map_of_forall₂ ((named w hw).imp fun c i e => ?_)
      rw [Function.comp_apply, ofWord_eval w (base_reads law.allocated hw).1, e]
      cases c
      · exact LeanPcs.Field.ofK_zero
      · exact LeanPcs.Field.ofK_one
    refine HonestBuild.bind (B := fun bits t => ListBound bits t ∧
        ∀ w, Agrees w t → bits.map (eval w) = bs.map fun c => if c then 1 else 0)
      ⟨_, b, run, law.allocated, wb, law.size, fun _ => law.agrees, bound, point⟩
      fun bits t ht wt st ag ⟨hb, bitsRead⟩ => ?_
    refine ((HonestBuild.ofReplay wt (eqKernel_replay ht bits hb)).reads
      (Checked.ofReplay (eqKernel_replay ht bits hb) fun w base => eqKernel_reads w base bits)).bind
      fun entries u hu wu tu au ⟨he, table⟩ => ?_
    have number : bitsNat bs = value - low := by
      have := bitsNat_testBit (value - low) 0 (log2Ceil (high - low + 1))
      simp only [Nat.zero_add, Nat.shiftRight_zero, Nat.mod_eq_of_lt (show value - low < 2 ^ log2Ceil (high - low + 1)
        by omega)] at this
      exact this
    have tableRead : ∀ w, Agrees w u →
        entries.map (eval w) = indicator (2 ^ log2Ceil (high - low + 1)) (value - low) := by
      intro w hw
      rw [table w hw, bitsRead w (au w hw), eqKernel_bits, number]
      simp only [bs, List.length_map, List.length_range]
    refine (HonestBuild.loop _ PUnit.unit _ (B := fun _ q => u.values.size ≤ q.values.size ∧
        ∀ w, Agrees w q → Agrees w u) hu wu ⟨Nat.le_refl _, fun _ => id⟩
      fun x hx _ q hq wq uq ⟨_, qu⟩ => ?_).bind fun _ v hv wv uv vu ⟨_, _⟩ => ?_
    · refine (HonestBuild.assertEq hq wq (valBound_grow (he x (List.mem_of_mem_drop hx)) uq) (constant_bound 0 q)
        fun w hw => ?_).bind fun _ r hr wr qr rq _ => HonestBuild.pure hr wr ⟨_, rfl, uq.trans qr,
          fun w hw => qu w (rq w hw)⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_drop, eval_constant]
      have length : entries.length = 2 ^ log2Ceil (high - low + 1) := by
        simpa [indicator] using congrArg List.length (tableRead _ (fun _ _ => rfl))
      have inside : high - low + 1 + j < entries.length := by
        rw [List.length_drop] at hj
        omega
      have entry := congrArg (·[high - low + 1 + j]?) (tableRead w (qu w hw))
      simp only [List.getElem?_map, List.getElem?_eq_getElem inside, indicator, List.getElem?_range (length ▸ inside),
        Option.map_some, Option.some.injEq] at entry
      rw [entry, ite_eq_right (by omega)]
    · refine HonestBuild.pure hv wv ⟨rfl, ?_, fun x hx => valBound_grow (he x (List.mem_of_mem_take hx)) uv, ?_⟩
      · have := congrArg List.length (tableRead _ (fun _ _ => rfl))
        simp only [List.length_map, indicator, List.length_range] at this
        simp only [List.length_take, this]
        omega
      · intro w hw
        rw [List.map_take, tableRead w (vu w hw), indicator, ← List.map_take, List.take_range,
          Nat.min_eq_left fill, indicator]
  obtain ⟨o, t, run, ht, wt, st, ag, hlow, hlen, ho, read⟩ := runs
  refine ⟨o, t, run, ht, wt, st, ag, hlow, hlen, ho, fun w hw => ⟨by omega, by omega, ?_⟩⟩
  rw [read w hw, hlen, hlow]

/-- `mask` records gates only. -/
theorem mask_gates {s : Builder} (hs : Allocated s) {o : OneHot} (ho : OneHotBound o s) :
    Replay s o.mask ListBound := by
  unfold OneHot.mask
  refine (Replay.listFold _ _ hs (P := fun (p : List Val × Val) t => ListBound p.1 t ∧ ValBound p.2 t)
    ⟨by simp [ListBound], constant_bound 0 s⟩ fun x hx b hb sb p ⟨hm, ha⟩ => ?_).bind fun p t ht st hp => ?_
  · obtain ⟨m, a⟩ := p
    have hxb : ValBound x b := valBound_grow (ho x (List.mem_of_mem_drop (List.mem_reverse.mp hx))) sb
    refine (add_replay hb a x ha hxb).bind fun y c hc bc hy => Replay.pure hc ⟨fun z hz => ?_, hy⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hy
    · exact (hm z hz).lift bc
  · obtain ⟨above, rest⟩ := p
    refine Replay.pure ht fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · obtain rfl := List.eq_of_mem_replicate hx
      exact constant_bound 1 t
    · exact hp.1 x hx

end VerifierCircuit.Proof
