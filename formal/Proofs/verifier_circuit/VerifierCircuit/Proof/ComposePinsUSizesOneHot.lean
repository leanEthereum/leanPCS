module

public import VerifierCircuit.Proof.ComposePinsUSizesState
import LeanPcs.Field
import Batteries.Control.Lemmas

/-! # Pins of the one-hots of the sizes

The equality table of new boolean words has entries with cells, and each entry past the first has offset 0. So the
check that pins an entry past the interval to zero joins only with word 0, and `OneHot.new` keeps the reach. Hint bits
are new words and keep each alone word alone.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open Spec.Field Spec.VerifierCircuit

/-- A transcript or hint word is allocated and new. -/
theorem ofWord_late {n w : Nat} {t : Builder} (st : PinState t) (lo : n ≤ w) (hi : w < t.parent.size) :
    Celled t (Val.ofWord w) ∧ Marked (Late n) t (Val.ofWord w) := by
  have b : Bound t #v[w,0,0] := fun i => by
    match i with
    | ⟨0,_⟩ => exact hi
    | ⟨1,_⟩ | ⟨2,_⟩ => exact Nat.lt_trans Nat.zero_lt_one st.base
  refine ⟨⟨_,rfl,b⟩,fun x hx => ?_⟩
  cases hx
  refine ⟨fun i => ?_,b⟩
  match i with
  | ⟨0,_⟩ => exact .inr lo
  | ⟨1,_⟩ | ⟨2,_⟩ => exact .inl rfl

/-- The bits of `booleans` are new words of offset 0. -/
theorem booleans_late {old : List Word} {s₀ s t : Builder} {values : List Bool} {bs : List Val}
    (run : (booleans values).run s = some (bs,t)) (r : Reach old s₀ s) :
    Reach old s₀ t ∧ s.parent.size ≤ t.parent.size ∧
      ∀ v ∈ bs, v.offset = 0 ∧ Celled t v ∧ Marked (Late s₀.parent.size) t v := by
  obtain ⟨rb,info⟩ := booleans_reach (old := old) run r.state
  refine ⟨r.trans rb,rb.size,fun v m => ?_⟩
  obtain ⟨w,rfl,lo,hi⟩ := info v m
  exact ⟨rfl,ofWord_late rb.state (Nat.le_trans r.size lo) hi⟩

/-- The bits of `booleans` are the next words in order. -/
theorem booleans_words {s t : Builder} {values : List Bool} {bs : List Val}
    (run : (booleans values).run s = some (bs,t)) :
    bs = (List.range' s.values.size values.length).map Val.ofWord := by
  unfold booleans at run
  obtain ⟨⟨ws,u⟩,hw,run⟩ := Option.bind_eq_some_iff.mp run
  have all := frees_run (values.map fun b => if b = true then (1 : UInt64) else 0) s
  rw [List.mapM_map] at all
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (hw.symm.trans all))
  obtain ⟨⟨_,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  simp

/-- A new gate output differs from allocated cells. -/
theorem ne_of_new {s : Builder} {x d : Ext} (hx : Bound s x) (hd : s.parent.size ≤ d[0]) : x ≠ d := by
  rintro rfl; exact absurd (hx 0) (Nat.not_lt_of_le hd)

/-- A product with a side of offset 0 has offset 0. -/
theorem mul_offset_zero {s t : Builder} {a b v : Val} (run : (a.mul b).run s = some (v,t)) (st : PinState s)
    (h : a.offset = 0 ∨ b.offset = 0) : v.offset = 0 := by
  have scaled {x : Ext} {k l : E} (h : (Val.scale x k l).run s = some (v,t)) (z : k = 0 ∨ l = 0) : v.offset = 0 := by
    rcases scale_run h with ⟨_,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨_,_,_,_,_,rfl⟩
    · rfl
    · exact z.resolve_right one_ne_zero
    · rcases z with rfl | rfl
      · exact zero_mul _
      · exact mul_zero _
  cases hac : a.cells with
  | none =>
    rcases mul_none_left run hac with ⟨_,rfl,_⟩ | ⟨y,_,hs⟩
    · show a.offset * b.offset = 0; rcases h with h | h <;> rw [h] <;> simp
    · exact scaled hs h.symm
  | some x =>
    cases hbc : b.cells with
    | none =>
      rcases mul_none_right run hbc with ⟨h',_⟩ | ⟨x',_,hs⟩
      · rw [hac] at h'; cases h'
      · exact scaled hs h
    | some y => obtain ⟨_,_,_,_,_,_,_,rfl⟩ := mul_run run hac hbc st.size; rfl

/-- One step of `eqKernel`. -/
private def kernelStep (low : List Val) (r : Val) : Build (List Val) := do
  let pairs ← low.mapM fun v => do
    let hi ← v.mul r
    return (← v.add hi, hi)
  return pairs.map Prod.fst ++ pairs.map Prod.snd

private theorem eqKernel_fold (point : List Val) : eqKernel point = point.foldlM kernelStep [.constant 1] := rfl

private theorem kernelStep_quiet (low : List Val) (r : Val) : Quietly (kernelStep low r) := by
  unfold kernelStep; repeat quiet_step

/-- Allocated cells whose first limb is a word from `n` on. -/
private def NewAt (n : Nat) (t : Builder) (v : Val) : Prop := ∃ d, v.cells = some d ∧ n ≤ d[0] ∧ Bound t d

private theorem kernel_pair {s t : Builder} {v r : Val} {p : Val × Val}
    (run : (do let hi ← v.mul r; return (← v.add hi, hi) : Build (Val × Val)).run s = some (p,t)) (st : PinState s)
    (hr : r.offset = 0) (cr : Celled s r) (hv : v = .constant 1 ∨ Celled s v) :
    Celled t p.1 ∧ Celled t p.2 ∧ p.1.offset = v.offset ∧ p.2.offset = 0 ∧
      (Celled s v → NewAt s.parent.size t p.1 ∧ NewAt s.parent.size t p.2 ∧ p.1.cells ≠ p.2.cells) := by
  obtain ⟨hi,u,h1,run⟩ := build_bind run
  obtain ⟨a,w,h2,run⟩ := build_bind run
  cases run
  obtain ⟨y,hy,by'⟩ := cr
  have q1 := Val.mul_quiet _ _ h1 st.size
  rcases hv with rfl | ⟨x,hx,bx⟩
  · rcases mul_none_left h1 rfl with ⟨h,_⟩ | ⟨y',hy',hs⟩
    · rw [hy] at h; cases h
    rw [hy] at hy'; cases hy'
    obtain ⟨rfl,rfl⟩ := scale_one hs
    obtain ⟨rfl,rfl⟩ := add_none_left h2 rfl
    exact ⟨⟨y,rfl,by'⟩,⟨y,rfl,by'⟩,by simp [hr,Val.constant],hr,fun ⟨_,h,_⟩ => by cases h⟩
  · obtain ⟨d,hd,al,lo,_⟩ := mul_gate h1 st hx hy
    have off : hi.offset = 0 := (mul_cells h1 st hx hy).2.2
    have su := q1.state st
    have bd : Bound u d := AloneCells.bound al su
    rcases add_run h2 hx hd with ⟨e,_⟩ | ⟨_,c,hc,h⟩
    · exact absurd e (ne_of_new bx lo)
    · have q2 := gate_quiet _ _ _ hc su.size
      have bc : Bound t c := fun i => ((gate_cells hc su).1 i).1
      have bd' : Bound t d := fun i => Nat.lt_of_lt_of_le (bd i) q2.size
      have lc := (gate_cells hc su).2.2.1
      refine ⟨⟨c,h,bc⟩,⟨d,hd,bd'⟩,?_,off,fun _ => ⟨⟨c,h,Nat.le_trans q1.size lc,bc⟩,⟨d,hd,lo,bd'⟩,?_⟩⟩
      · rw [add_offset h2,off]; exact add_zero _
      · rw [h,hd]; intro e; cases e; exact absurd (bd 0) (Nat.not_lt_of_le lc)

private theorem kernel_pairs {r : Val} (hr : r.offset = 0) (zero : Prop) : ∀ {vs : List Val} {s t : Builder}
    {ps : List (Val × Val)},
    (vs.mapM fun v => (do let hi ← v.mul r; return (← v.add hi, hi) : Build (Val × Val))).run s = some (ps,t) →
    PinState s → Celled s r → (∀ v ∈ vs, (v = .constant 1 ∨ Celled s v) ∧ (zero → v.offset = 0)) →
    ∀ p ∈ ps, Celled t p.1 ∧ Celled t p.2 ∧ (zero → p.1.offset = 0) ∧ p.2.offset = 0
  | [], _, _, _, run, _, _, _ => by cases run; simp
  | v :: vs, s, t, ps, run, st, cr, hv => by
    rw [List.mapM_cons] at run
    obtain ⟨p,u,h1,run⟩ := build_bind run
    obtain ⟨qs,w,h2,run⟩ := build_bind run
    cases run
    have q1 : Quiet s u := (by repeat quiet_step : Quietly (do let hi ← v.mul r; return (← v.add hi, hi))) h1 st.size
    have q2 := Quietly.list _ (fun _ => by repeat quiet_step) h2 (q1.values st.size)
    obtain ⟨c1,c2,o1,o2,-⟩ := kernel_pair h1 st hr cr (hv v (by simp)).1
    have rest := kernel_pairs hr zero h2 (q1.state st) (cr.grow q1.size) fun v' m =>
      ⟨((hv v' (by simp [m])).1).imp_right fun h => h.grow q1.size,(hv v' (by simp [m])).2⟩
    intro p' m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨c1.grow q2.size,c2.grow q2.size,fun z => o1.trans ((hv v (by simp)).2 z),o2⟩
    · exact rest p' m

private theorem kernel_new {r : Val} (hr : r.offset = 0) : ∀ {vs : List Val} {s t : Builder}
    {ps : List (Val × Val)},
    (vs.mapM fun v => (do let hi ← v.mul r; return (← v.add hi, hi) : Build (Val × Val))).run s = some (ps,t) →
    PinState s → Celled s r → (∀ v ∈ vs, Celled s v) →
    (∀ p ∈ ps, NewAt s.parent.size t p.1 ∧ NewAt s.parent.size t p.2) ∧
      ((ps.map Prod.fst ++ ps.map Prod.snd).map Val.cells).Nodup
  | [], _, _, _, run, _, _, _ => by cases run; simp
  | v :: vs, s, t, ps, run, st, cr, hv => by
    rw [List.mapM_cons] at run
    obtain ⟨p,u,h1,run⟩ := build_bind run
    obtain ⟨qs,w,h2,run⟩ := build_bind run
    cases run
    have q1 : Quiet s u := (by repeat quiet_step : Quietly (do let hi ← v.mul r; return (← v.add hi, hi))) h1 st.size
    have q2 := Quietly.list _ (fun _ => by repeat quiet_step) h2 (q1.values st.size)
    obtain ⟨n1,n2,ne⟩ := (kernel_pair h1 st hr cr (.inr (hv v (by simp)))).2.2.2.2 (hv v (by simp))
    obtain ⟨rest,nd⟩ := kernel_new hr h2 (q1.state st) (cr.grow q1.size) fun v' m => (hv v' (by simp [m])).grow q1.size
    have older {x : Val} (hx : NewAt s.parent.size u x) {y : Val} (hy : NewAt u.parent.size t y) :
        x.cells ≠ y.cells := by
      obtain ⟨d,hd,_,bd⟩ := hx
      obtain ⟨d',hd',lo',_⟩ := hy
      rw [hd,hd']; intro e; cases e; exact absurd (bd 0) (Nat.not_lt_of_le lo')
    have grow {x : Val} (hx : NewAt s.parent.size u x) : NewAt s.parent.size t x :=
      let ⟨d,hd,lo,bd⟩ := hx; ⟨d,hd,lo,fun i => Nat.lt_of_lt_of_le (bd i) q2.size⟩
    refine ⟨fun p' m => ?_,?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨grow n1,grow n2⟩
      · obtain ⟨a,b⟩ := rest p' m
        exact ⟨let ⟨d,hd,lo,bd⟩ := a; ⟨d,hd,Nat.le_trans q1.size lo,bd⟩,
          let ⟨d,hd,lo,bd⟩ := b; ⟨d,hd,Nat.le_trans q1.size lo,bd⟩⟩
    · have perm : List.Perm (((p :: qs).map Prod.fst ++ (p :: qs).map Prod.snd).map Val.cells)
          (p.1.cells :: p.2.cells :: (qs.map Prod.fst ++ qs.map Prod.snd).map Val.cells) := by
        simp only [List.map_cons,List.cons_append,List.map_append]
        exact List.Perm.cons _ List.perm_middle
      refine perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,nd⟩⟩)
      · simp only [List.mem_cons,List.mem_map,List.mem_append]
        rintro (e | ⟨x,⟨q,mq,rfl⟩ | ⟨q,mq,rfl⟩,e⟩)
        · exact ne e
        · exact older n1 (rest q mq).1 e.symm
        · exact older n1 (rest q mq).2 e.symm
      · simp only [List.mem_map,List.mem_append]
        rintro ⟨x,⟨q,mq,rfl⟩ | ⟨q,mq,rfl⟩,e⟩
        · exact older n2 (rest q mq).1 e.symm
        · exact older n2 (rest q mq).2 e.symm

private theorem kernel_step {s t : Builder} {L L' : List Val} {r : Val} (run : (kernelStep L r).run s = some (L',t))
    (st : PinState s) (hr : r.offset = 0) (cr : Celled s r) (hL : L = [.constant 1] ∨ ∀ v ∈ L, Celled s v)
    (ne : L ≠ []) (tail : ∀ v ∈ L.tail, v.offset = 0) :
    (∀ v ∈ L', Celled t v) ∧ L' ≠ [] ∧ (∀ v ∈ L'.tail, v.offset = 0) ∧ (L = [.constant 1] → L'.length = 2) ∧
      ((∀ v ∈ L, Celled s v) → (L'.map Val.cells).Nodup) := by
  obtain ⟨v,vs,rfl⟩ := List.exists_cons_of_ne_nil ne
  unfold kernelStep at run
  obtain ⟨ps,u,hps,ret⟩ := build_bind run
  cases ret
  have hps0 := hps
  have each (w : Val) (m : w ∈ v :: vs) : w = .constant 1 ∨ Celled s w := by
    rcases hL with h | h
    · left; rw [h] at m; exact List.mem_singleton.mp m
    · exact .inr (h w m)
  rw [List.mapM_cons] at hps
  obtain ⟨p,u1,h1,run⟩ := build_bind hps
  obtain ⟨qs,u2,h2,run⟩ := build_bind run
  cases run
  have q1 : Quiet s u1 := (by repeat quiet_step : Quietly (do let hi ← v.mul r; return (← v.add hi, hi))) h1 st.size
  have q2 := Quietly.list _ (fun _ => by repeat quiet_step) h2 (q1.values st.size)
  obtain ⟨c1,c2,_,o2,-⟩ := kernel_pair h1 st hr cr (each v (by simp))
  have rest := kernel_pairs hr True h2 (q1.state st) (cr.grow q1.size) fun w m =>
    ⟨(each w (by simp [m])).imp_right fun h => h.grow q1.size,fun _ => tail w (by simpa using m)⟩
  have full (h : ∀ w ∈ v :: vs, Celled s w) := (kernel_new hr hps0 st cr h).2
  refine ⟨fun w m => ?_,by simp,fun w m => ?_,fun h => ?_,full⟩
  · simp only [List.map_cons,List.cons_append,List.mem_cons,List.mem_append,List.mem_map] at m
    rcases m with rfl | ⟨q,mq,rfl⟩ | rfl | ⟨q,mq,rfl⟩
    · exact c1.grow q2.size
    · exact (rest q mq).1
    · exact c2.grow q2.size
    · exact (rest q mq).2.1
  · simp only [List.map_cons,List.cons_append,List.tail_cons,List.mem_append,List.mem_map,List.mem_cons] at m
    rcases m with ⟨q,mq,rfl⟩ | rfl | ⟨q,mq,rfl⟩
    · exact (rest q mq).2.2.1 trivial
    · exact o2
    · exact (rest q mq).2.2.2
  · obtain ⟨rfl,rfl⟩ := List.cons_eq_cons.mp h
    cases h2; simp

private theorem kernel_fold : ∀ {point : List Val} {s t : Builder} {L es : List Val},
    (point.foldlM kernelStep L).run s = some (es,t) → PinState s → (∀ r ∈ point, r.offset = 0 ∧ Celled s r) →
    (∀ v ∈ L, Celled s v) → L ≠ [] → (∀ v ∈ L.tail, v.offset = 0) →
    (∀ v ∈ es, Celled t v) ∧ (∀ v ∈ es.tail, v.offset = 0) ∧ (point ≠ [] → (es.map Val.cells).Nodup)
  | [], _, _, _, _, run, _, _, hL, _, tail => by cases run; exact ⟨hL,tail,fun h => absurd rfl h⟩
  | r :: rest, s, t, L, es, run, st, hp, hL, ne, tail => by
    rw [List.foldlM_cons] at run
    obtain ⟨L',u,h1,run⟩ := build_bind run
    have q := kernelStep_quiet _ _ h1 st.size
    obtain ⟨c,ne',tail',-,full⟩ := kernel_step h1 st (hp r (by simp)).1 (hp r (by simp)).2 (.inr hL) ne tail
    obtain ⟨c'',tail'',full'⟩ := kernel_fold run (q.state st)
      (fun r' m => ⟨(hp r' (by simp [m])).1,(hp r' (by simp [m])).2.grow q.size⟩) c ne' tail'
    refine ⟨c'',tail'',fun _ => ?_⟩
    cases rest with
    | nil => cases run; exact full hL
    | cons _ _ => exact full' (List.cons_ne_nil _ _)

/-- The equality table of points of offset 0 with cells is the constant 1 for no point, else each entry has cells. The
entries past the first have offset 0. For two points or more, all entries have different cells. -/
private theorem eqKernel_shape {s t : Builder} {point es : List Val} (run : (eqKernel point).run s = some (es,t))
    (st : PinState s) (hp : ∀ r ∈ point, r.offset = 0 ∧ Celled s r) :
    (point = [] → es = [.constant 1]) ∧ (point ≠ [] → ∀ e ∈ es, Celled t e) ∧ (∀ e ∈ es.tail, e.offset = 0) ∧
      (point ≠ [] → es.length = 2 ∨ (es.map Val.cells).Nodup) := by
  rw [eqKernel_fold] at run
  cases point with
  | nil => cases run; simp
  | cons r rest =>
    rw [List.foldlM_cons] at run
    obtain ⟨L,u,h1,run⟩ := build_bind run
    have q := kernelStep_quiet _ _ h1 st.size
    obtain ⟨c,ne,tail,two,-⟩ := kernel_step h1 st (hp r (by simp)).1 (hp r (by simp)).2 (.inl rfl) (by simp)
      (by simp)
    obtain ⟨c',tail',full⟩ := kernel_fold run (q.state st)
      (fun r' m => ⟨(hp r' (by simp [m])).1,(hp r' (by simp [m])).2.grow q.size⟩) c ne tail
    refine ⟨fun h => absurd h (List.cons_ne_nil _ _),fun _ => c',tail',fun _ => ?_⟩
    cases rest with
    | nil => cases run; exact .inl (two rfl)
    | cons _ _ => exact .inr (full (List.cons_ne_nil _ _))

/-- The entries of a one-hot are the constant 1 alone, or each has cells. -/
def Shaped (o : OneHot) : Prop := o.entries = [.constant 1] ∨ ∀ e ∈ o.entries, e.cells ≠ none

/-- A run of a guard keeps the builder and holds its condition. -/
theorem guard_run {p : Prop} [Decidable p] {s t : Builder} {x : Unit}
    (run : (guard p : Build Unit).run s = some (x,t)) : p ∧ t = s := by
  by_cases h : p
  · simp [h] at run; exact ⟨h,run.symm⟩
  · simp [h] at run

/-- Hint bits keep each alone word alone. They are zeros below `start`, then new words up to `stop`. -/
theorem hints_run {value start stop : Nat} {s t : Builder} {bits : List Val}
    (run : (Universal.hints value start stop).run s = some (bits,t)) (st : PinState s) :
    Reach [] s t ∧ value < 2 ^ stop ∧ ∃ hs, bits = List.replicate start (.constant 0) ++ hs ∧
      hs.length = stop - start ∧ ∀ h ∈ hs, ∃ w, h = Val.ofWord w ∧ s.parent.size ≤ w ∧ w < t.parent.size := by
  unfold Universal.hints at run
  obtain ⟨_,u,g,k⟩ := build_bind run
  obtain ⟨⟨lt,_⟩,rfl⟩ := guard_run g
  obtain ⟨hs,u',hb,ret⟩ := build_bind k
  cases ret
  obtain ⟨r,words⟩ := booleans_reach hb st
  exact ⟨r,lt,hs,rfl,by simp [booleans_words hb],words⟩

/-- `powerOf` performs no join. -/
theorem powerOf_quiet (bits : List Val) : Quietly (Universal.powerOf bits) := by
  unfold Universal.powerOf; repeat quiet_step

/-- An assertion of a value of offset 0 against the constant 0 joins only with word 0. -/
theorem zero_check {old : List Word} {s₀ s : Builder} {v : Val} (hv : v.offset = 0)
    (hm : Marked (Late s₀.parent.size) s v) : BSteps old s₀ s (v.assertEq (.constant 0)) fun _ _ => True :=
  assert_steps (.inr (.inr (.inr ⟨.inr rfl,by rw [hv]; exact add_zero _⟩))) hm.touched (touched_none rfl)

/-- `OneHot.new` keeps the reach. The entries are new, they are the constant 1 alone or each has cells, and the one-hot
is separate. -/
theorem oneHot_steps {old : List Word} {s₀ s : Builder} (low high value : Nat) :
    BSteps old s₀ s (OneHot.new low high value) fun t o =>
      o.low ≤ o.value ∧ Shaped o ∧ Marks (Late s₀.parent.size) t o.entries ∧ OneHot.Separate t o := by
  intro o t run r
  unfold OneHot.new at run
  dsimp only at run
  obtain ⟨_,u1,g1,run1⟩ := build_bind run
  obtain ⟨⟨-,lv,-⟩,rfl⟩ := guard_run g1
  obtain ⟨_,u2,g2,run2⟩ := build_bind run1
  obtain ⟨-,rfl⟩ := guard_run g2
  obtain ⟨bits,u3,hb,run3⟩ := build_bind run2
  obtain ⟨r3,le3,hbits⟩ := booleans_late hb r
  obtain ⟨es,u4,he,run4⟩ := build_bind run3
  have q4 := eqKernel_quiet _ he r3.state.size
  have r4 := r3.trans (Reach.of_quiet q4 r3.state)
  obtain ⟨one,cells,tail,sep⟩ := eqKernel_shape he r3.state fun v m => ⟨(hbits v m).1,(hbits v m).2.1⟩
  have marks := eqKernel_marked (late_mark s₀.parent.size) (fun v m => (hbits v m).2.2) _ _ he r3.state
    (lateOk (Nat.le_trans r.size le3))
  obtain ⟨_,u5,hl,ret⟩ := build_bind run4
  cases ret
  have loop : BSteps old s₀ u4 (forIn (es.drop (high - low + 1)) PUnit.unit fun outside _ => do
      outside.assertEq (.constant 0); pure (ForInStep.yield PUnit.unit)) fun _ _ => True :=
    BSteps.loop trivial fun u x _ m le _ => BSteps.bind (zero_check (tail x ?_) ((marks x ?_).grow le))
      fun _ _ _ _ => BSteps.pure trivial
  · obtain ⟨r5,le5,-⟩ := loop _ _ hl r4
    refine ⟨r5,Nat.le_trans le3 (Nat.le_trans q4.size le5),lv,?_,
      fun v m => (marks v (List.mem_of_mem_take m)).grow le5,?_⟩
    · by_cases nb : bits = []
      · left
        rw [one nb]
        exact List.take_of_length_le (by simp)
      · exact .inr fun e m => (cells nb e (List.mem_of_mem_take m)).cells
    by_cases nb : bits = []
    · left; rw [one nb]; simp
    refine .inr ⟨fun e m => (cells nb e (List.mem_of_mem_take m)).grow le5,?_⟩
    rcases sep nb with two | full
    · obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp two
      rcases Nat.lt_or_ge (high - low + 1) 2 with lt | ge
      · right; rw [show high - low + 1 = 1 by omega]; simp
      · left; simp; omega
    · exact .inr (full.sublist ((List.take_sublist _ _).map _))
  · rw [show high - low + 1 = 1 + (high - low) by omega,← List.drop_drop,List.drop_one] at m
    exact List.mem_of_mem_drop m
  · exact List.mem_of_mem_drop m

end VerifierCircuit.Proof.Pins.Front
