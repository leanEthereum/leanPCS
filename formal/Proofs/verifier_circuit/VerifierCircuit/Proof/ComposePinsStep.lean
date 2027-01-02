module

public import VerifierCircuit.Proof.ComposePinsAssert
import LeanPcs.Field
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The end builder keeps the pin separation and grows. Each alone word outside `old` stays alone. -/
structure Reach (old : List Word) (s t : Builder) : Prop where
  state : PinState t
  size : s.parent.size ≤ t.parent.size
  alone : ∀ w, Alone s w → w ∉ old → Alone t w

/-- Each successful run from a separate builder reaches its end builder. -/
def Guarded {α : Type} (old : List Word) (f : Build α) : Prop :=
  ∀ {s x t}, f.run s = some (x,t) → PinState s → Reach old s t

section
variable {α β : Type} {old : List Word} {s t u : Builder}

theorem Reach.refl (st : PinState s) : Reach old s s := ⟨st,Nat.le_refl _,fun _ a _ => a⟩

theorem Reach.trans (a : Reach old s t) (b : Reach old t u) : Reach old s u :=
  ⟨b.state,Nat.le_trans a.size b.size,fun w h n => b.alone w (a.alone w h n) n⟩

theorem Reach.of_quiet (q : Quiet s t) (st : PinState s) : Reach old s t :=
  ⟨q.state st,q.size,fun _ a _ => a.quiet q⟩

/-- A later step may also touch words that are new since `s`. -/
theorem Reach.extend {news : List Word} (a : Reach old s t) (b : Reach (old ++ news) t u)
    (new : ∀ w ∈ news, s.parent.size ≤ w) : Reach old s u :=
  ⟨b.state,Nat.le_trans a.size b.size,fun w h n => b.alone w (a.alone w h n) fun m =>
    (List.mem_append.mp m).elim n fun m => Nat.not_le_of_lt h.bound (new w m)⟩

theorem Reach.weaken {old' : List Word} (r : Reach old s t) (sub : ∀ w ∈ old, w ∈ old' ∨ s.parent.size ≤ w) :
    Reach old' s t :=
  ⟨r.state,r.size,fun w a n => r.alone w a fun m => (sub w m).elim n (Nat.not_le_of_lt a.bound)⟩

theorem Quietly.guarded {f : Build α} (q : Quietly f) : Guarded old f :=
  fun run st => Reach.of_quiet (q run st.size) st

theorem Guarded.bind {f : Build α} {g : α → Build β} (first : Guarded old f) (next : ∀ x, Guarded old (g x)) :
    Guarded old (f >>= g) := by
  intro s y u run st
  obtain ⟨⟨x,t⟩,hf,hg⟩ := Option.bind_eq_some_iff.mp run
  have r := first hf st
  exact r.trans (next x hg r.state)

theorem Guarded.pure (x : α) : Guarded old (Pure.pure x : Build α) := by
  rintro s _ _ ⟨⟩ st; exact Reach.refl st

theorem Guarded.loop (xs : List α) (a : β) {f : α → β → Build (ForInStep β)}
    (h : ∀ x ∈ xs, ∀ v, Guarded old (f x v)) : Guarded old (forIn xs a f) := by
  induction xs generalizing a with
  | nil => exact Guarded.pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact Guarded.bind (h x (by simp) _) fun step => by
      cases step <;> first | exact Guarded.pure _ | exact ih _ (fun y m => h y (by simp [m]))

theorem Guarded.list (xs : List α) {f : α → Build β} (h : ∀ x ∈ xs, Guarded old (f x)) :
    Guarded old (xs.mapM f) := by
  induction xs with
  | nil => exact Guarded.pure _
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact Guarded.bind (h x (by simp)) fun _ =>
      Guarded.bind (ih fun y m => h y (by simp [m])) fun _ => Guarded.pure _

theorem Guarded.fold (xs : List α) (a : β) {f : β → α → Build β} (h : ∀ v, ∀ x ∈ xs, Guarded old (f v x)) :
    Guarded old (xs.foldlM f a) := by
  induction xs generalizing a with
  | nil => exact Guarded.pure a
  | cons x xs ih =>
    rw [List.foldlM_cons]
    exact Guarded.bind (h a x (by simp)) fun b => ih b (fun v y m => h v y (by simp [m]))

end

theorem assertEq_size {s t : Builder} {a b : Val} (run : (a.assertEq b).run s = some ((),t)) (st : PinState s) :
    s.parent.size ≤ t.parent.size := by
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  cases ac <;> cases bc
  · simp only [Val.assertEq] at run
    by_cases hkl : k + l = 0
    · simp [hkl] at run; subst run; exact Nat.le_refl _
    · simp [hkl] at run
  · rename_i y
    change ((do let r ← (Val.constant (k+l)).limbs; joinAll (y.toList.zip r.toList)) : Build Unit).run s = _ at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    rw [joinAll_size hj]; exact (Val.limbs_quiet _ hl st.size).size
  · rename_i x
    change ((do let r ← (Val.constant (k+l)).limbs; joinAll (x.toList.zip r.toList)) : Build Unit).run s = _ at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    rw [joinAll_size hj]; exact (Val.limbs_quiet _ hl st.size).size
  · rename_i x y
    change ((do let r ← (Val.mk (some y) (k+l)).limbs; joinAll (x.toList.zip r.toList)) : Build Unit).run s = _ at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    rw [joinAll_size hj]; exact (Val.limbs_quiet _ hl st.size).size

/-- A word of an asserted side is word 0, an old word, a word new since `s₀` or a cached word. -/
def Touched (old : List Word) (s₀ s : Builder) (v : Val) : Prop :=
  ∀ x, v.cells = some x → ∀ w ∈ x.toList,
    w = 0 ∨ w ∈ old ∨ s₀.parent.size ≤ w ∨ ∃ k : UInt64, s.constants[k]? = some w

/-- A safe assertion after a reach from `s₀` reaches its end builder from `s₀`. -/
theorem assertEq_reach {old : List Word} {s₀ s t : Builder} {a b : Val} (run : (a.assertEq b).run s = some ((),t))
    (before : Reach old s₀ s) (safe : AssertSafe s a b) (ha : Touched old s₀ s a) (hb : Touched old s₀ s b) :
    Reach old s₀ t := by
  have st := before.state
  refine ⟨assertEq_safe run st safe,Nat.le_trans before.size (assertEq_size run st),fun w al n => ?_⟩
  have al' := before.alone w al n
  have avoid {v : Val} (h : Touched old s₀ s v) : ∀ x, v.cells = some x → w ∉ x.toList := by
    intro x hx m
    rcases h x hx w m with z | o | big | ⟨k,hk⟩
    · exact al'.ne_zero z
    · exact n o
    · exact Nat.not_le_of_lt al.bound big
    · exact al'.free k hk
  exact assertEq_alone run st al' (avoid ha) (avoid hb)

/-- A value of new words of a later step touches only new words. -/
theorem NewVal.touched {old : List Word} {s₀ s : Builder} {n : Nat} {v : Val} (h : NewVal n v)
    (le : s₀.parent.size ≤ n) : Touched old s₀ s v := fun x hx w m => by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  rcases h x hx ⟨i,by simpa using hi⟩ with z | big
  · exact .inl (by simpa using z)
  · exact .inr (.inr (.inl (Nat.le_trans le (by simpa using big))))

theorem touched_none {old : List Word} {s₀ s : Builder} {v : Val} (h : v.cells = none) : Touched old s₀ s v :=
  fun x hx => by rw [h] at hx; cases hx

theorem add_offset {s t : Builder} {a b v : Val} (run : (a.add b).run s = some (v,t)) :
    v.offset = a.offset + b.offset := by
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  cases ac with
  | none => exact congrArg Val.offset (add_none_left run rfl).1
  | some x =>
    cases bc with
    | none => exact congrArg Val.offset (add_none_right run rfl).1
    | some y =>
      unfold Val.add at run
      by_cases e : x = y
      · subst e; simp at run; obtain ⟨rfl,rfl⟩ := run; rfl
      · simp [e] at run; obtain ⟨d,_,rfl⟩ := run; rfl

/-- A product of a value of cells with offset 0 and a constant has offset 0. -/
theorem scale_zero_offset {s t : Builder} {x : Ext} {l : E} {v : Val} (run : (Val.scale x 0 l).run s = some (v,t))
    (st : PinState s) : v.offset = 0 := by
  rcases scale_cells run st with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨o,_⟩
  · rfl
  · rfl
  · rw [o]; exact zero_mul l

/-- Fresh words of a vector allocation are new alone words. -/
theorem free_cells {s t : Builder} {e : E} {v : Val} (run : (Val.free e).run s = some (v,t)) (st : PinState s) :
    AloneVal t v ∧ NewVal s.parent.size v ∧ v.offset = 0 := by
  cases hf : ((words e).mapM Word.free).run s with
  | none => simp [Val.free,hf] at run
  | some z =>
    obtain ⟨d,w⟩ := z
    simp [Val.free,hf] at run
    obtain ⟨rfl,rfl⟩ := run
    have q := Quietly.vector _ Word.free_quiet hf st.size
    obtain ⟨hd,cs,_⟩ := vector_frees hf
    have at3 (i : Fin 3) : d[i] = s.values.size + i := by
      have e : d.toList[i.val]'(by simp) = (List.range' s.values.size 3)[i.val]'(by simp) := by simp only [hd]
      simpa using e
    have base := st.base
    refine ⟨⟨d,rfl,fun i => .inr ⟨alone_new q st ?_ ?_ ?_,fun j ne e => ne (Fin.ext ?_)⟩⟩,
      fun x hx i => ?_,rfl⟩
    · rw [at3,← st.size]; word_omega
    · have hs : w.parent.size = s.parent.size + 3 := by rw [q.values st.size,(vector_frees hf).2.2,st.size]
      rw [at3,← st.size,hs]; word_omega
    · intro k hk; rw [cs] at hk
      have := st.cached k _ hk
      rw [at3,← st.size] at this; word_omega
    · rw [at3,at3] at e; exact Nat.add_left_cancel e
    · cases hx; exact .inr (by rw [at3,← st.size]; word_omega)

private theorem getD_mem {g : List Word} (n : Nat) : g.getD n 0 = 0 ∨ g.getD n 0 ∈ g := by
  rw [List.getD_eq_getElem?_getD]
  cases h : g[n]? with
  | none => simp
  | some x =>
    obtain ⟨hn,e⟩ := List.getElem?_eq_some_iff.mp h
    exact .inr (by simp [← e])

theorem groups_mem {α : Type} {xs : List α} {g : List α} (h : g ∈ groupsOfThree xs) : ∀ w ∈ g, w ∈ xs := by
  induction xs using groupsOfThree.induct with
  | case1 a b c rest ih =>
    simp only [groupsOfThree,List.mem_cons] at h
    rcases h with rfl | h
    · intro w m; simp at m; rcases m with rfl | rfl | rfl <;> simp
    · intro w m; simp [ih h w m]
  | case2 => simp [groupsOfThree] at h
  | case3 xs h1 h2 =>
    rw [groupsOfThree] at h
    · simp at h; subst h; exact fun _ m => m
    all_goals assumption

/-- The bits are new words. Each group check joins new words, word 0 and bits only. -/
theorem booleans_reach {old : List Word} {values : List Bool} {s t : Builder} {bs : List Val}
    (run : (booleans values).run s = some (bs,t)) (st : PinState s) :
    Reach old s t ∧ ∀ v ∈ bs, ∃ w, v = Val.ofWord w ∧ s.parent.size ≤ w ∧ w < t.parent.size := by
  unfold booleans at run
  obtain ⟨⟨ws,u⟩,hw,run⟩ := Option.bind_eq_some_iff.mp run
  have q := Quietly.list _ (fun _ => Word.free_quiet _) hw st.size
  have all := frees_run (values.map fun b => if b = true then (1 : UInt64) else 0) s
  rw [List.mapM_map] at all
  obtain ⟨rfl,hu⟩ := Prod.mk.inj (Option.some.inj (hw.symm.trans all))
  simp only [List.length_map] at run hu
  obtain ⟨⟨_,t'⟩,hloop,run⟩ := Option.bind_eq_some_iff.mp run
  change some _ = some _ at run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
  have r1 : Reach old s u := Reach.of_quiet q st
  have r2 : Reach (old ++ List.range' s.values.size values.length) u t' := by
    refine Guarded.loop _ _ (fun g hg _ => ?_) hloop r1.state
    intro s1 x t1 run st1
    obtain ⟨⟨m,s2⟩,hm,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨sum,s3⟩,hs,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨_,s4⟩,ha,run⟩ := Option.bind_eq_some_iff.mp run
    change some _ = some _ at run
    obtain ⟨-,rfl⟩ := Prod.mk.inj (Option.some.inj run)
    have q2 := Val.mul_quiet _ _ hm st1.size
    have st2 := q2.state st1
    obtain ⟨⟨y,hy,_⟩,_,om⟩ := mul_cells hm st1 rfl rfl
    have q3 := Val.add_quiet _ _ hs st2.size
    obtain ⟨os,cs⟩ := add_cells hs st2 hy rfl
    refine assertEq_reach ha (Reach.of_quiet (q2.trans q3) st1) ?_ ?_ ?_
    · rcases cs with ⟨none,_⟩ | ⟨al,_⟩
      · exact .inr (.inr (.inr ⟨.inl none,by rw [os,om]; simp [Val.fromLimbs]⟩))
      · exact .inl (al.fresh (q3.state st2))
    · rcases cs with ⟨none,_⟩ | ⟨_,nw⟩
      · exact touched_none none
      · exact nw.touched q2.size
    · intro z hz w m
      simp only [Val.fromLimbs,Option.some.injEq] at hz
      subst hz
      simp only [Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inl rfl
      · rcases getD_mem (g := g) 2 with z | m
        · exact .inl z
        · exact .inr (.inl (List.mem_append_right _ (groups_mem hg _ m)))
  have size : s.values.size + values.length ≤ t'.parent.size := by
    have := r2.size; rw [hu] at this; simp at this; rw [← st.size]; word_omega
  refine ⟨r1.extend r2 fun w m => ?_,fun v m => ?_⟩
  · rw [List.mem_range'_1] at m; rw [st.size]; word_omega
  · simp only [List.mem_map,List.mem_range'_1] at m
    obtain ⟨w,⟨lo,hi⟩,rfl⟩ := m
    exact ⟨w,rfl,by rw [st.size]; word_omega,by word_omega⟩

/-- A packed value has offset 0. It has no cells, or it is a new gate output. -/
theorem pack_cells {bits : List Val} {start : Nat} {s t : Builder} {v : Val}
    (run : (pack bits start).run s = some (v,t)) (st : PinState s) :
    v.offset = 0 ∧ (v.cells = none ∨ AloneVal t v ∧ NewVal s.parent.size v) := by
  unfold pack at run
  obtain ⟨⟨_,s1⟩,hg,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨acc,s2⟩,hacc,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨ws,s3⟩,hws,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨m1,s4⟩,h1,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨lo,s5⟩,hlo,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨m2,s6⟩,h2,run⟩ := Option.bind_eq_some_iff.mp run
  have q1 := Quietly.guard _ hg st.size
  have q2 := Quietly.loop _ _ (fun _ _ => by repeat quiet_step) hacc (q1.values st.size)
  have q3 := Val.limbs_quiet _ hws (q2.values (q1.values st.size))
  have q13 := (q1.trans q2).trans q3
  have q4 := Val.mul_quiet _ _ h1 (q13.values st.size)
  have q5 := Val.add_quiet _ _ hlo (q4.values (q13.values st.size))
  have q15 := (q13.trans q4).trans q5
  have q6 := Val.mul_quiet _ _ h2 (q15.values st.size)
  have st5 := q15.state st
  have o1 : m1.offset = 0 := by
    rcases mul_none_right h1 rfl with ⟨h,_⟩ | ⟨x,_,hs⟩
    · cases h
    · exact scale_zero_offset hs (q13.state st)
  have olo : lo.offset = 0 := by rw [add_offset hlo,o1]; simp [Val.ofWord,Val.fromLimbs]
  rcases mul_none_right h2 rfl with ⟨h,_⟩ | ⟨x,_,hs⟩
  · cases h
  rcases scale_cells hs st5 with ⟨h,_⟩ | ⟨h,_⟩ | ⟨o2,a2,n2⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  have o2' : m2.offset = 0 := by rw [o2]; exact zero_mul _
  change (lo.add m2).run s6 = some (v,t) at run
  cases hl : lo.cells with
  | none =>
    obtain ⟨rfl,rfl⟩ := add_none_left run hl
    obtain ⟨y,hy,ay⟩ := a2
    refine ⟨by show lo.offset + m2.offset = 0; rw [olo,o2']; simp,.inr ⟨⟨y,hy,ay⟩,fun z hz => ?_⟩⟩
    exact (n2.mono q15.size) z hz
  | some x' =>
    obtain ⟨y,hy,_⟩ := a2
    obtain ⟨ov,cs⟩ := add_cells run (q6.state st5) hl hy
    refine ⟨by rw [ov,olo,o2']; simp,?_⟩
    rcases cs with ⟨none,_⟩ | ⟨al,nw⟩
    · exact .inl none
    · exact .inr ⟨al,nw.mono (q15.trans q6).size⟩

/-- The bit check joins the checked word, new words and word 0 only. -/
theorem bits_reach {old : List Word} {word : Word} {start : Nat} {s t : Builder} {bs : List Val}
    (run : (bits word start).run s = some (bs,t)) (st : PinState s) (touch : word ∈ old) :
    Reach old s t ∧ ∀ v ∈ bs, ∃ w, v = Val.ofWord w ∧ s.parent.size ≤ w ∧ w < t.parent.size := by
  unfold bits at run
  obtain ⟨⟨x,s1⟩,hv,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨bs',s2⟩,hb,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨p,s3⟩,hp,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_,s4⟩,ha,run⟩ := Option.bind_eq_some_iff.mp run
  change some _ = some _ at run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj run)
  have q1 := Word.value_quiet _ hv st.size
  have st1 := q1.state st
  obtain ⟨rb,hbits⟩ := booleans_reach (old := old) hb st1
  have q3 := pack_quiet _ _ hp rb.state.size
  have st3 := q3.state rb.state
  obtain ⟨op,cp⟩ := pack_cells hp rb.state
  have before : Reach old s s3 := ((Reach.of_quiet q1 st).trans rb).trans (Reach.of_quiet q3 rb.state)
  refine ⟨assertEq_reach ha before ?_ ?_ ?_,fun v m => ?_⟩
  · rcases cp with none | ⟨al,_⟩
    · exact .inr (.inr (.inr ⟨.inl none,by rw [op]; simp [Val.ofWord,Val.fromLimbs]⟩))
    · exact .inl (al.fresh st3)
  · rcases cp with none | ⟨_,nw⟩
    · exact touched_none none
    · exact nw.touched (Nat.le_trans q1.size rb.size)
  · intro z hz w m
    simp only [Val.ofWord,Val.fromLimbs,Option.some.injEq] at hz
    subst hz
    simp only [Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl
    · exact .inr (.inl touch)
    · exact .inl rfl
    · exact .inl rfl
  · obtain ⟨w,rfl,lo,hi⟩ := hbits v m
    exact ⟨w,rfl,Nat.le_trans q1.size lo,
      Nat.lt_of_lt_of_le hi (Nat.le_trans q3.size (assertEq_size ha st3))⟩

theorem bits_guarded {old : List Word} (word : Word) (start : Nat) (touch : word ∈ old) :
    Guarded old (bits word start) :=
  fun run st => (bits_reach run st touch).1

/-- The nonzero check joins only new words and cached words. -/
theorem assertNonzero_guarded {old : List Word} (a : Val) : Guarded old a.assertNonzero := by
  intro s x t run st
  unfold Val.assertNonzero at run
  obtain ⟨⟨inv,u⟩,hinv,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨m,u2⟩,hm,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨y,hy,ay⟩,ni,_⟩ := free_cells hinv st
  have q01 := Val.free_quiet _ hinv st.size
  have stu := q01.state st
  have qm := Val.mul_quiet _ _ hm stu.size
  have key : AloneVal u2 m ∧ NewVal s.parent.size m ∨ m.cells = none := by
    cases hc : a.cells with
    | some x' => obtain ⟨am,nm,_⟩ := mul_cells hm stu hc hy; exact .inl ⟨am,nm.mono q01.size⟩
    | none =>
      rcases mul_none_left hm hc with ⟨h,_⟩ | ⟨y',hy',hs⟩
      · rw [hy] at h; cases h
      · rw [hy] at hy'; cases hy'
        rcases scale_cells hs stu with ⟨_,rfl,_⟩ | ⟨_,rfl,rfl⟩ | ⟨_,am,nm⟩
        · exact .inr rfl
        · exact .inl ⟨⟨y,rfl,ay⟩,fun z hz => by cases hz; exact ni y hy⟩
        · exact .inl ⟨am,nm.mono q01.size⟩
  refine assertEq_reach run (Reach.of_quiet (q01.trans qm) st) ?_ ?_ (touched_none rfl)
  · rcases key with ⟨am,_⟩ | none
    · exact .inl (am.fresh (qm.state stu))
    · exact .inr (.inr (.inl ⟨none,rfl⟩))
  · rcases key with ⟨_,nm⟩ | none
    · exact nm.touched (Nat.le_refl _)
    · exact touched_none none

end VerifierCircuit.Proof.Pins
