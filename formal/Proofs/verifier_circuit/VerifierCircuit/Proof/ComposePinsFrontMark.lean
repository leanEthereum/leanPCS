module

public import VerifierCircuit.Proof.ComposePinsStep
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A property of cell vectors that quiet steps keep and that new alone words have. -/
structure Mark (ok : Builder → Prop) (G : Builder → Ext → Prop) : Prop where
  ok_quiet {s t : Builder} : Quiet s t → ok s → ok t
  quiet {s t : Builder} {x : Ext} : Quiet s t → G s x → G t x
  fresh {s t : Builder} {x : Ext} : Quiet s t → PinState s → ok s → (∀ i : Fin 3, x[i] = 0 ∨ s.parent.size ≤ x[i]) →
    AloneCells t x → G t x

/-- The cells of the value, if any, have the property. -/
def Marked (G : Builder → Ext → Prop) (s : Builder) (v : Val) : Prop := ∀ x, v.cells = some x → G s x

/-- Each limb satisfies `P`. -/
def Off (P : Word → Prop) (_ : Builder) (x : Ext) : Prop := ∀ i : Fin 3, P x[i]

/-- Word 0 and each word from the size of the builder on satisfy `P`. -/
def Up (P : Word → Prop) (s : Builder) : Prop := P 0 ∧ ∀ w, s.parent.size ≤ w → P w

/-- Each limb is allocated. -/
def Bound (s : Builder) (x : Ext) : Prop := ∀ i : Fin 3, x[i] < s.parent.size

/-- Each limb is word 0 or a word from `n` on. -/
abbrev Newer (n : Nat) := Off fun w => w = 0 ∨ n ≤ w

theorem off_mark (P : Word → Prop) : Mark (Up P) (Off P) where
  ok_quiet q h := ⟨h.1,fun w hw => h.2 w (Nat.le_trans q.size hw)⟩
  quiet _ h := h
  fresh _ _ o new _ i := (new i).elim (fun z => z ▸ o.1) (o.2 _)

theorem bound_mark : Mark (fun _ => True) Bound where
  ok_quiet _ _ := trivial
  quiet q h i := Nat.lt_of_lt_of_le (h i) q.size
  fresh q st _ _ al i := (al i).elim (fun z => z ▸ Nat.lt_of_lt_of_le (Nat.lt_trans Nat.zero_lt_one st.base) q.size)
    fun h => h.1.bound

theorem alone_mark : Mark (fun _ => True) AloneCells where
  ok_quiet _ _ := trivial
  quiet q h := h.quiet q
  fresh _ _ _ _ al := al

theorem Mark.and {ok ok' : Builder → Prop} {G G' : Builder → Ext → Prop} (M : Mark ok G) (N : Mark ok' G') :
    Mark (fun s => ok s ∧ ok' s) (fun s x => G s x ∧ G' s x) where
  ok_quiet q h := ⟨M.ok_quiet q h.1,N.ok_quiet q h.2⟩
  quiet q h := ⟨M.quiet q h.1,N.quiet q h.2⟩
  fresh q st o new al := ⟨M.fresh q st o.1 new al,N.fresh q st o.2 new al⟩

theorem Mark.imp (p : Prop) {ok : Builder → Prop} {G : Builder → Ext → Prop} (M : Mark ok G) :
    Mark ok fun s x => p → G s x where
  ok_quiet := M.ok_quiet
  quiet q h hp := M.quiet q (h hp)
  fresh q st o new al _ := M.fresh q st o new al

theorem newer_up {n : Nat} {s : Builder} (h : n ≤ s.parent.size) : Up (fun w => w = 0 ∨ n ≤ w) s :=
  ⟨.inl rfl,fun _ hw => .inr (Nat.le_trans h hw)⟩

section
variable {ok : Builder → Prop} {G : Builder → Ext → Prop} {s t : Builder}

theorem Marked.quiet (M : Mark ok G) {v : Val} (h : Marked G s v) (q : Quiet s t) : Marked G t v :=
  fun x hx => M.quiet q (h x hx)

theorem Marked.none {v : Val} (h : v.cells = none) : Marked G s v := fun _ hx => by rw [h] at hx; cases hx

theorem Marked.constant (c : E) : Marked G s (Val.constant c) := Marked.none rfl

theorem Marked.left {G' : Builder → Ext → Prop} {v : Val} (h : Marked (fun s x => G s x ∧ G' s x) s v) :
    Marked G s v := fun x hx => (h x hx).1

theorem Marked.right {G' : Builder → Ext → Prop} {v : Val} (h : Marked (fun s x => G s x ∧ G' s x) s v) :
    Marked G' s v := fun x hx => (h x hx).2

theorem Mark.output (M : Mark ok G) {a b c d : Ext} (run : (gate a b c).run s = some (d,t)) (st : PinState s)
    (o : ok s) : G t d :=
  M.fresh (gate_quiet a b c run st.size) st o (gate_alone run st).2 (gate_alone run st).1

/-- A gate output after a quiet prefix has the mark. -/
theorem Mark.after (M : Mark ok G) {u : Builder} {a b c d : Ext} (q : Quiet s u) (st : PinState s) (o : ok s)
    (run : (gate a b c).run u = some (d,t)) : G t d :=
  M.output run (q.state st) (M.ok_quiet q o)

end

/-- A scaled value is the constant 0, the same cells, or a gate output after a quiet prefix. -/
theorem scale_run {s t : Builder} {x : Ext} {k l : E} {v : Val} (run : (Val.scale x k l).run s = some (v,t)) :
    l = 0 ∧ v = Val.constant 0 ∧ t = s ∨ l = 1 ∧ v = ⟨some x,k⟩ ∧ t = s ∨
      ∃ u r d, (Val.constant l).limbs.run s = some (r,u) ∧ (gate x r zeroExt).run u = some (d,t) ∧
        v = ⟨some d,k * l⟩ := by
  unfold Val.scale at run
  by_cases h0 : l = 0
  · simp [h0] at run; obtain ⟨rfl,rfl⟩ := run; exact .inl ⟨h0,rfl,rfl⟩
  by_cases h1 : l = 1
  · simp [h1] at run; obtain ⟨rfl,rfl⟩ := run; exact .inr (.inl ⟨h1,rfl,rfl⟩)
  simp only [h0,h1,↓reduceIte] at run
  obtain ⟨⟨c,u⟩,hc,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨d,w⟩,hd,e⟩ := Option.bind_eq_some_iff.mp rest
  simp at e
  obtain ⟨rfl,rfl⟩ := e
  exact .inr (.inr ⟨u,c,d,hc,hd,rfl⟩)

theorem scale_zero {s t : Builder} {x : Ext} {k : E} {v : Val} (run : (Val.scale x k 0).run s = some (v,t)) :
    v = Val.constant 0 ∧ t = s := by
  simp [Val.scale] at run; obtain ⟨rfl,rfl⟩ := run; exact ⟨rfl,rfl⟩

/-- A product of two values with cells is a gate output after a quiet prefix. -/
theorem mul_run {s t : Builder} {a b v : Val} (run : (a.mul b).run s = some (v,t)) {x y : Ext}
    (ha : a.cells = some x) (hb : b.cells = some y) (size : s.parent.size = s.values.size) :
    ∃ u p q r d, Quiet s u ∧ (gate p q r).run u = some (d,t) ∧ v = Val.fromLimbs d := by
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  cases ha; cases hb
  have gv {u : Builder} {p q r : Ext} (qu : Quiet s u) (run : (Val.fromLimbs <$> gate p q r).run u = some (v,t)) :
      ∃ u p q r d, Quiet s u ∧ (gate p q r).run u = some (d,t) ∧ v = Val.fromLimbs d := by
    cases hg : (gate p q r).run u with
    | none => simp [hg] at run
    | some z => obtain ⟨d,w⟩ := z; simp [hg] at run; obtain ⟨rfl,rfl⟩ := run; exact ⟨u,p,q,r,d,qu,hg,rfl⟩
  simp only [Val.mul] at run
  by_cases h1 : (decide (k = 0) && decide (l = 1)) = true
  · simp only [h1,↓reduceIte] at run; exact gv (Quiet.refl s) run
  simp only [h1,Bool.false_eq_true,↓reduceIte] at run
  by_cases h2 : (decide (k = 1) && decide (l = 0)) = true
  · simp only [h2,↓reduceIte] at run; exact gv (Quiet.refl s) run
  simp only [h2,Bool.false_eq_true,↓reduceIte] at run
  obtain ⟨⟨x',u⟩,hl,rest⟩ := Option.bind_eq_some_iff.mp run
  have qu := Val.limbs_quiet _ hl size
  by_cases h3 : l = 1
  · simp only [h3,↓reduceIte] at rest; exact gv qu rest
  · simp only [h3,↓reduceIte] at rest
    obtain ⟨⟨y',w⟩,hl',rest'⟩ := Option.bind_eq_some_iff.mp rest
    exact gv (qu.trans (Val.limbs_quiet _ hl' (qu.values size))) rest'

/-- A sum of two values with cells has no cells, or it is a gate output. -/
theorem add_run {s t : Builder} {a b v : Val} (run : (a.add b).run s = some (v,t)) {x y : Ext}
    (ha : a.cells = some x) (hb : b.cells = some y) :
    x = y ∧ v.cells = none ∧ t = s ∨ x ≠ y ∧ ∃ d, (gate x oneExt y).run s = some (d,t) ∧ v.cells = some d := by
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  cases ha; cases hb
  unfold Val.add at run
  by_cases e : x = y
  · subst e; simp at run; obtain ⟨rfl,rfl⟩ := run; exact .inl ⟨rfl,rfl,rfl⟩
  · simp [e] at run
    obtain ⟨d,hd,rfl⟩ := run
    exact .inr ⟨e,d,hd,rfl⟩

section
variable {ok : Builder → Prop} {G : Builder → Ext → Prop} {s t : Builder} {v : Val}

theorem scale_marked (M : Mark ok G) {x : Ext} {k l : E} (run : (Val.scale x k l).run s = some (v,t))
    (st : PinState s) (o : ok s) (hx : G s x) : Marked G t v := by
  rcases scale_run run with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨u,r,d,hr,hd,rfl⟩
  · exact Marked.constant 0
  · rintro _ ⟨⟩; exact hx
  · rintro _ ⟨⟩; exact M.after (Val.limbs_quiet _ hr st.size) st o hd

theorem add_marked (M : Mark ok G) {a b : Val} (run : (a.add b).run s = some (v,t)) (st : PinState s) (o : ok s)
    (ha : Marked G s a) (hb : Marked G s b) : Marked G t v := by
  cases hac : a.cells with
  | none => obtain ⟨rfl,rfl⟩ := add_none_left run hac; exact hb
  | some x =>
    cases hbc : b.cells with
    | none => obtain ⟨rfl,rfl⟩ := add_none_right run hbc; exact ha
    | some y =>
      rcases add_run run hac hbc with ⟨_,h,_⟩ | ⟨_,d,hd,h⟩
      · exact Marked.none h
      · intro z hz; rw [h] at hz; cases hz; exact M.output hd st o

theorem mul_marked (M : Mark ok G) {a b : Val} (run : (a.mul b).run s = some (v,t)) (st : PinState s) (o : ok s)
    (ha : Marked G s a) (hb : Marked G s b) : Marked G t v := by
  cases hac : a.cells with
  | none =>
    rcases mul_none_left run hac with ⟨_,rfl,rfl⟩ | ⟨y,hy,hs⟩
    · exact Marked.constant _
    · exact scale_marked M hs st o (hb y hy)
  | some x =>
    cases hbc : b.cells with
    | none =>
      rcases mul_none_right run hbc with ⟨h,_⟩ | ⟨x',hx,hs⟩
      · rw [hac] at h; cases h
      · exact scale_marked M hs st o (ha x' hx)
    | some y =>
      obtain ⟨u,p,q,r,d,qu,hd,rfl⟩ := mul_run run hac hbc st.size
      rintro _ ⟨⟩; exact M.after qu st o hd

/-- A value with marked cells, or with no cells and offset 0. -/
def Scaler (G : Builder → Ext → Prop) (s : Builder) (v : Val) : Prop := (v.cells = none → v.offset = 0) ∧ Marked G s v

theorem Scaler.quiet (M : Mark ok G) (h : Scaler G s v) (q : Quiet s t) : Scaler G t v := ⟨h.1,h.2.quiet M q⟩

/-- A product with a scaler has marked cells, whatever the other side holds. -/
theorem mul_scaled (M : Mark ok G) {a b : Val} (run : (a.mul b).run s = some (v,t)) (st : PinState s) (o : ok s)
    (ha : Scaler G s a) : Marked G t v := by
  cases hac : a.cells with
  | none =>
    rcases mul_none_left run hac with ⟨_,rfl,rfl⟩ | ⟨y,_,hs⟩
    · exact Marked.constant _
    · rw [ha.1 hac] at hs; obtain ⟨rfl,rfl⟩ := scale_zero hs; exact Marked.constant 0
  | some x =>
    cases hbc : b.cells with
    | none =>
      rcases mul_none_right run hbc with ⟨h,_⟩ | ⟨x',hx,hs⟩
      · rw [hac] at h; cases h
      · exact scale_marked M hs st o (ha.2 x' hx)
    | some y =>
      obtain ⟨u,p,q,r,d,qu,hd,rfl⟩ := mul_run run hac hbc st.size
      rintro _ ⟨⟩; exact M.after qu st o hd

end

/-- Each run from `s` with a separate builder and `ok s` ends with `R` at the end builder. -/
def Ends {α : Type} (ok : Builder → Prop) (s : Builder) (f : Build α) (R : Builder → α → Prop) : Prop :=
  ∀ x t, f.run s = some (x,t) → PinState s → ok s → R t x

/-- A walk from a transcript without a held challenge keeps that and ends with `R`. -/
def WEnds {α : Type} (ok : Builder → Prop) (s : Builder) (tr : Transcript) (f : Walk α) (R : Builder → α → Prop) :
    Prop :=
  ∀ x tr' t, (f.run tr).run s = some ((x,tr'),t) → PinState s → ok s → tr.sponge.ground = none →
    tr'.sponge.ground = none ∧ R t x

section
variable {α β : Type} {ok : Builder → Prop} {G : Builder → Ext → Prop} {s : Builder} {R R' : Builder → α → Prop}

theorem Ends.pure {x : α} (h : R s x) : Ends ok s (Pure.pure x) R := by rintro _ _ ⟨⟩ _ _; exact h

theorem Ends.any {f : Build α} : Ends ok s f fun _ _ => True := fun _ _ _ _ _ => trivial

theorem Ends.mono {f : Build α} (h : Ends ok s f R) (imp : ∀ t x, R t x → R' t x) : Ends ok s f R' :=
  fun _ _ run st o => imp _ _ (h _ _ run st o)

theorem Ends.bind (M : Mark ok G) {f : Build α} {g : α → Build β} {Q : Builder → β → Prop} (qf : Quietly f)
    (hf : Ends ok s f R) (hg : ∀ u x, Quiet s u → R u x → Ends ok u (g x) Q) : Ends ok s (f >>= g) Q := by
  intro y t run st o
  obtain ⟨⟨x,u⟩,h1,h2⟩ := Option.bind_eq_some_iff.mp run
  have q := qf h1 st.size
  exact hg u x q (hf _ _ h1 st o) _ _ h2 (q.state st) (M.ok_quiet q o)

theorem Ends.fold (M : Mark ok G) {xs : List β} {a : α} {f : α → β → Build α} (q : ∀ b x, Quietly (f b x))
    (h0 : R s a) (step : ∀ u b x, x ∈ xs → Quiet s u → R u b → Ends ok u (f b x) R) : Ends ok s (xs.foldlM f a) R := by
  induction xs generalizing s a with
  | nil => exact Ends.pure h0
  | cons y ys ih =>
    rw [List.foldlM_cons]
    exact Ends.bind M (q a y) (step s a y (by simp) (Quiet.refl s) h0) fun u b qu hb =>
      ih hb fun u' b' x m q' hb' => step u' b' x (by simp [m]) (qu.trans q') hb'

theorem Ends.loop (M : Mark ok G) {xs : List β} {a : α} {f : β → α → Build (ForInStep α)}
    (q : ∀ x b, Quietly (f x b)) (h0 : R s a)
    (step : ∀ u x b, x ∈ xs → Quiet s u → R u b → Ends ok u (f x b) fun t r => R t r.value) :
    Ends ok s (forIn xs a f) R := by
  induction xs generalizing s a with
  | nil => exact Ends.pure h0
  | cons y ys ih =>
    rw [List.forIn_cons]
    refine Ends.bind M (q y a) (step s y a (by simp) (Quiet.refl s) h0) fun u r qu hr => ?_
    cases r with
    | done b => exact Ends.pure hr
    | yield b => exact ih hr fun u' x b' m q' hb' => step u' x b' (by simp [m]) (qu.trans q') hb'

theorem Ends.range (M : Mark ok G) (r : Std.Legacy.Range) {a : α} {f : Nat → α → Build (ForInStep α)}
    (q : ∀ x b, Quietly (f x b)) (h0 : R s a)
    (step : ∀ u x b, Quiet s u → R u b → Ends ok u (f x b) fun t r => R t r.value) : Ends ok s (forIn r a f) R := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact Ends.loop M q h0 fun u x b _ qu hb => step u x b qu hb

theorem Ends.list (M : Mark ok G) {xs : List β} {f : β → Build α} (Rq : ∀ {s t y}, Quiet s t → R s y → R t y)
    (q : ∀ x, Quietly (f x)) (step : ∀ u x, x ∈ xs → Quiet s u → Ends ok u (f x) R) :
    Ends ok s (xs.mapM f) fun t ys => ∀ y ∈ ys, R t y := by
  induction xs generalizing s with
  | nil => exact Ends.pure fun _ h => absurd h List.not_mem_nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine Ends.bind M (q x) (step s x (by simp) (Quiet.refl s)) fun u y qu hy => ?_
    refine Ends.bind M (Quietly.list xs q) (ih fun u' x' m q' => step u' x' (by simp [m]) (qu.trans q'))
      fun u' ys q' hys => Ends.pure ?_
    intro z m
    rcases List.mem_cons.mp m with rfl | m
    · exact Rq q' hy
    · exact hys z m

theorem WEnds.pure {tr : Transcript} {x : α} (h : R s x) : WEnds ok s tr (Pure.pure x) R := by
  rintro _ _ _ ⟨⟩ _ _ g; exact ⟨g,h⟩

theorem WEnds.bind (M : Mark ok G) {tr : Transcript} {f : Walk α} {g : α → Walk β} {Q : Builder → β → Prop}
    (qf : WalkQuietly f) (hf : WEnds ok s tr f R) (hg : ∀ u tr' x, Quiet s u → R u x → WEnds ok u tr' (g x) Q) :
    WEnds ok s tr (f >>= g) Q := by
  intro y tr2 t run st o g0
  rw [StateT.run_bind] at run
  obtain ⟨⟨⟨x,tr1⟩,u⟩,h1,h2⟩ := Option.bind_eq_some_iff.mp run
  have q := qf tr h1 st.size
  obtain ⟨g1,hx⟩ := hf _ _ _ h1 st o g0
  exact hg u tr1 x q hx _ _ _ h2 (q.state st) (M.ok_quiet q o) g1

theorem WEnds.lift {tr : Transcript} {f : Build α} (h : Ends ok s f R) : WEnds ok s tr (liftM f : Walk α) R := by
  intro x tr' t run st o g
  obtain ⟨⟨y,u⟩,h1,h2⟩ := Option.bind_eq_some_iff.mp run
  cases h2
  exact ⟨g,h _ _ h1 st o⟩

theorem WEnds.loop (M : Mark ok G) {tr : Transcript} {xs : List β} {a : α} {f : β → α → Walk (ForInStep α)}
    (q : ∀ x b, WalkQuietly (f x b)) (h0 : R s a)
    (step : ∀ u tr' x b, x ∈ xs → Quiet s u → R u b → WEnds ok u tr' (f x b) fun t r => R t r.value) :
    WEnds ok s tr (forIn xs a f) R := by
  induction xs generalizing s tr a with
  | nil => exact WEnds.pure h0
  | cons y ys ih =>
    rw [List.forIn_cons]
    refine WEnds.bind M (q y a) (step s tr y a (by simp) (Quiet.refl s) h0) fun u tr' r qu hr => ?_
    cases r with
    | done b => exact WEnds.pure hr
    | yield b => exact ih hr fun u' tr'' x b' m q' hb' => step u' tr'' x b' (by simp [m]) (qu.trans q') hb'

theorem WEnds.list (M : Mark ok G) {tr : Transcript} {xs : List β} {f : β → Walk α}
    (Rq : ∀ {s t y}, Quiet s t → R s y → R t y) (q : ∀ x, WalkQuietly (f x))
    (step : ∀ u tr' x, x ∈ xs → Quiet s u → WEnds ok u tr' (f x) R) :
    WEnds ok s tr (xs.mapM f) fun t ys => ∀ y ∈ ys, R t y := by
  induction xs generalizing s tr with
  | nil => exact WEnds.pure fun _ h => absurd h List.not_mem_nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine WEnds.bind M (q x) (step s tr x (by simp) (Quiet.refl s)) fun u tr' y qu hy => ?_
    refine WEnds.bind M (WalkQuietly.list xs q) (ih fun u' tr'' x' m q' => step u' tr'' x' (by simp [m]) (qu.trans q'))
      fun u' tr'' ys q' hys => WEnds.pure ?_
    intro z m
    rcases List.mem_cons.mp m with rfl | m
    · exact Rq q' hy
    · exact hys z m

end

end VerifierCircuit.Proof.Pins.Front
