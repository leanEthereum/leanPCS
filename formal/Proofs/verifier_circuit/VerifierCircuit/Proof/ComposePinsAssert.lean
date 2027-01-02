module

public import VerifierCircuit.Proof.ComposePinsQuiet
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The side picked from each join is in the class of word 0, or it is plain and its class differs from
    the classes of all other picked sides. -/
def JoinPlan (b : Builder) (side : Word × Word → Word) (pairs : List (Word × Word)) : Prop :=
  ∀ n (h : n < pairs.length), root b.parent (side pairs[n]) = 0 ∨
    Plain b (side pairs[n]) ∧ ∀ m (hm : m < pairs.length), m ≠ n →
      root b.parent (side pairs[m]) ≠ root b.parent (side pairs[n])

def joinAll (pairs : List (Word × Word)) : Build Unit := do
  for (x,y) in pairs do join x y

private theorem JoinPlan.head {b : Builder} {side : Word × Word → Word} (pick : ∀ p, side p = p.1 ∨ side p = p.2)
    {x y : Word} {rest : List (Word × Word)} (plan : JoinPlan b side ((x,y) :: rest)) : SafeJoin b x y := by
  have hf := plan 0 (by simp)
  simp only [List.getElem_cons_zero] at hf
  rcases pick (x,y) with e | e <;> rw [e] at hf <;> rcases hf with z | ⟨pl,_⟩
  · exact .inr (.inr (.inl z))
  · exact .inl pl
  · exact .inr (.inr (.inr z))
  · exact .inr (.inl pl)

private theorem JoinPlan.tail {s t : Builder} {side : Word × Word → Word} (pick : ∀ p, side p = p.1 ∨ side p = p.2)
    {x y : Word} {rest : List (Word × Word)}
    (plan : JoinPlan s side ((x,y) :: rest)) (run : (join x y).run s = some ((),t)) : JoinPlan t side rest := by
  have r := root_join run
  have hf := plan 0 (by simp)
  simp only [List.getElem_cons_zero] at hf
  have fxy : root s.parent (side (x,y)) = root s.parent x ∨ root s.parent (side (x,y)) = root s.parent y := by
    rcases pick (x,y) with e | e <;> rw [e] <;> simp
  intro n h
  have hg := plan (n+1) (by simpa using h)
  simp only [List.getElem_cons_succ] at hg
  rcases hg with z | ⟨pg,dg⟩
  · exact .inl (root_zero_join z run)
  have cs : t.constants = s.constants := by have h := run; change some _ = some _ at h; cases h; rfl
  have gf : root s.parent (side (x,y)) ≠ root s.parent (side rest[n]) := by
    have := dg 0 (by simp) (by simp); simpa only [List.getElem_cons_zero] using this
  have other {m} (hm : m < rest.length) (ne : m ≠ n) :
      root s.parent (side rest[m]) ≠ root s.parent (side rest[n]) := by
    have := dg (m+1) (by simpa using hm) (by simpa using ne); simpa only [List.getElem_cons_succ] using this
  have pf {m} (hm : m < rest.length) : root s.parent (side rest[m]) = 0 ∨
      root s.parent (side (x,y)) ≠ root s.parent (side rest[m]) := by
    rcases plan (m+1) (by simpa using hm) with z | ⟨_,d⟩
    · simp only [List.getElem_cons_succ] at z; exact .inl z
    · simp only [List.getElem_cons_succ] at d
      have := d 0 (by simp) (by simp); exact .inr (by simpa only [List.getElem_cons_zero] using this)
  by_cases hit : root s.parent (side rest[n]) = root s.parent x ∨ root s.parent (side rest[n]) = root s.parent y
  · have rtg : root t.parent (side rest[n]) = min (root s.parent x) (root s.parent y) := by
      rw [r]; split <;> word_omega
    by_cases z : min (root s.parent x) (root s.parent y) = 0
    · exact .inl (rtg.trans z)
    have plf : Plain s (side (x,y)) := (hf.resolve_left (by word_omega)).1
    refine .inr ⟨fun k c hc => ?_,fun m hm ne => ?_⟩
    · rw [cs] at hc; have c1 := pg k c hc; have c2 := plf k c hc
      rw [rtg,r c]; split <;> word_omega
    · have d := other hm ne
      rw [rtg,r]
      rcases pf hm with z' | d' <;> split <;> word_omega
  · have rtg : root t.parent (side rest[n]) = root s.parent (side rest[n]) := by
      rw [r]; split <;> word_omega
    refine .inr ⟨fun k c hc => ?_,fun m hm ne => ?_⟩
    · rw [cs] at hc; have c1 := pg k c hc
      rw [rtg,r c]; split <;> word_omega
    · have d := other hm ne
      rw [rtg,r]; split <;> word_omega

theorem joinAll_state {side : Word × Word → Word} (pick : ∀ p, side p = p.1 ∨ side p = p.2)
    {pairs : List (Word × Word)} {s t : Builder} (run : (joinAll pairs).run s = some ((),t))
    (st : PinState s) (plan : JoinPlan s side pairs) : PinState t := by
  induction pairs generalizing s with
  | nil => simp [joinAll] at run; cases run; exact st
  | cons p rest ih =>
    obtain ⟨x,y⟩ := p
    let m := max (root s.parent x) (root s.parent y)
    let n := min (root s.parent x) (root s.parent y)
    let u : Builder := {s with parent := s.parent.set! m n}
    have he : (join x y).run s = some ((),u) := rfl
    have tail : (joinAll rest).run u = some ((),t) := by
      simpa [joinAll,List.forIn_cons,bind_assoc,he] using run
    exact ih tail (join_state he st (plan.head pick)) (plan.tail pick he)

theorem joinAll_size {pairs : List (Word × Word)} {s t : Builder} (run : (joinAll pairs).run s = some ((),t)) :
    t.parent.size = s.parent.size := by
  induction pairs generalizing s with
  | nil => simp [joinAll] at run; cases run; rfl
  | cons p rest ih =>
    obtain ⟨x,y⟩ := p
    let m := max (root s.parent x) (root s.parent y)
    let n := min (root s.parent x) (root s.parent y)
    let u : Builder := {s with parent := s.parent.set! m n}
    have he : (join x y).run s = some ((),u) := rfl
    have tail : (joinAll rest).run u = some ((),t) := by
      simpa [joinAll,List.forIn_cons,bind_assoc,he] using run
    rw [ih tail,join_size he]

/-- A new word that a quiet step does not cache is alone. -/
theorem alone_new {s t : Builder} {w : Word} (q : Quiet s t) (st : PinState s) (lo : s.parent.size ≤ w)
    (hi : w < t.parent.size) (free : ∀ k : UInt64, t.constants[k]? ≠ some w) : Alone t w := by
  have rw' := q.root_new lo hi
  refine ⟨hi,?_,free⟩
  intro u same
  rw [rw'] at same
  by_cases hu : u < s.parent.size
  · rw [q.root_old hu] at same
    have := Nat.lt_of_le_of_lt (root_le s.parent u) hu
    word_omega
  · by_cases ht : u < t.parent.size
    · rwa [q.root_new (Nat.le_of_not_lt hu) ht] at same
    · rw [root_out (Nat.le_of_not_lt ht)] at same
      have := st.base
      word_omega

theorem frees_run (vs : List UInt64) (s : Builder) :
    (vs.mapM Word.free).run s = some (List.range' s.values.size vs.length,
      {s with values := s.values ++ vs.toArray,
              parent := s.parent ++ (List.range' s.values.size vs.length).toArray}) := by
  induction vs generalizing s with
  | nil => simp
  | cons v vs ih =>
    rw [List.mapM_cons]
    simp only [StateT.run_bind,Word.free,StateT.run_get,StateT.run_set,pure_bind,ih]
    simp [List.range'_succ]
    apply Array.toList_inj.mp
    simp

/-- A vector of fresh words holds consecutive new words and caches none of them. -/
theorem vector_frees {m : Nat} {vs : Vector UInt64 m} {s t : Builder} {d : Vector Word m}
    (run : (vs.mapM Word.free).run s = some (d,t)) :
    d.toList = List.range' s.values.size m ∧ t.constants = s.constants ∧ t.values.size = s.values.size + m := by
  have eq : Array.toList <$> (Vector.toArray <$> vs.mapM Word.free) = vs.toList.mapM Word.free := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  have h := congrArg (fun f => f.run s) eq
  simp only [StateT.run_map,run,frees_run,Vector.length_toList] at h
  obtain ⟨hd,ht⟩ := Prod.mk.inj (Option.some.inj h)
  simp only at ht
  exact ⟨hd,by rw [ht],by rw [ht]; simp⟩

/-- Each limb is allocated, and it is in the class of word 0, or plain in a class apart from the other limbs. -/
def FreshCells (b : Builder) (x : Ext) : Prop :=
  ∀ i : Fin 3, x[i] < b.parent.size ∧ (root b.parent x[i] = 0 ∨
    Plain b x[i] ∧ ∀ j : Fin 3, j ≠ i → root b.parent x[j] ≠ root b.parent x[i])

def FreshVal (b : Builder) (v : Val) : Prop := ∃ x, v.cells = some x ∧ FreshCells b x

theorem FreshCells.quiet {s t : Builder} {x : Ext} (h : FreshCells s x) (st : PinState s) (q : Quiet s t) :
    FreshCells t x := by
  intro i
  obtain ⟨b,side⟩ := h i
  refine ⟨Nat.lt_of_lt_of_le b q.size,?_⟩
  rw [q.root_old b]
  rcases side with z | ⟨pl,d⟩
  · exact .inl z
  · exact .inr ⟨pl.quiet b st q,fun j ne => by rw [q.root_old (h j).1]; exact d j ne⟩

private theorem three {n : Nat} (d : Vector Word 3) (h : d.toList = List.range' n 3) (i : Fin 3) :
    d[i] = n + i := by
  have e : d.toList[i.val]'(by simp) = (List.range' n 3)[i.val]'(by simp) := by simp only [h]
  simpa using e

/-- The limbs of a gate output are new alone words, or word 0 in the upper limbs of a base-field gate. -/
theorem gate_cells {s t : Builder} {a b c d : Ext} (run : (gate a b c).run s = some (d,t)) (st : PinState s) :
    FreshCells t d ∧ (∀ i : Fin 3, d[i] = 0 ∨ s.parent.size ≤ d[i]) ∧ s.parent.size ≤ d[0] ∧
      ∀ i : Fin 3, d[i] ≠ 0 → Alone t d[i] := by
  have q := gate_quiet a b c run st.size
  have sz := q.values st.size
  obtain ⟨words',first,cs,grow⟩ : (∀ i : Fin 3, d[i] = 0 ∨ d[i] = s.values.size + i) ∧ d[0] = s.values.size ∧
      t.constants = s.constants ∧ s.values.size + 1 ≤ t.values.size ∧
      (∀ i : Fin 3, d[i] ≠ 0 → d[i] < t.values.size) := by
    simp only [gate,StateT.run_bind,StateT.run_get,pure_bind] at run
    by_cases hk : (inK a && inK b && inK c) = true
    · rw [ite_eq_left hk] at run
      simp [Word.free] at run
      obtain ⟨hd,rfl⟩ := run
      obtain rfl : d = #v[s.values.size,0,0] := Vector.toArray_inj.mp hd.symm
      refine ⟨fun i => ?_,rfl,rfl,by simp,fun i ne => ?_⟩
      · match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp
      · match i with
        | ⟨0,_⟩ => simp
        | ⟨1,_⟩ | ⟨2,_⟩ => simp at ne
    · rw [ite_eq_right hk] at run
      obtain ⟨⟨e,u⟩,he,rest⟩ := Option.bind_eq_some_iff.mp run
      simp at rest
      obtain ⟨rfl,rfl⟩ := rest
      obtain ⟨hd,hc,hs⟩ := vector_frees he
      refine ⟨fun i => .inr (three e hd i),by simpa using three e hd 0,hc,by simp [hs],fun i _ => ?_⟩
      rw [three e hd i]; simp [hs]
  have base := st.base
  have news (i : Fin 3) (ne : d[i] ≠ 0) : Alone t d[i] := by
    rcases words' i with z | e
    · exact absurd z ne
    refine alone_new q st (by rw [e,st.size]; word_omega) (by rw [sz]; exact grow.2 i ne) fun k hk => ?_
    rw [cs] at hk
    have := st.cached k _ hk
    rw [e,st.size] at this; word_omega
  refine ⟨fun i => ⟨?_,?_⟩,fun i => (words' i).imp_right fun e => by rw [e,st.size]; word_omega,
    by rw [first]; exact Nat.le_of_eq st.size,news⟩
  · by_cases z : d[i] = 0
    · rw [z]; word_omega
    · exact (news i z).bound
  · by_cases z : d[i] = 0
    · left; rw [z,root_def]; simp
    · right
      refine ⟨(news i z).plain,fun j ne => ?_⟩
      rw [(news i z).self_root]
      by_cases zj : d[j] = 0
      · rw [zj,root_def]; simp only [Nat.not_lt_zero,ite_false]; exact Ne.symm z
      · rw [(news j zj).self_root]
        rcases words' i with zi | ei
        · exact absurd zi z
        rcases words' j with zj' | ej
        · exact absurd zj' zj
        rw [ei,ej]; intro h; apply ne; exact Fin.ext (by word_omega)

theorem FreshCells.plan_left {b : Builder} {x : Ext} (h : FreshCells b x) (r : Ext) :
    JoinPlan b Prod.fst (x.toList.zip r.toList) := by
  intro n hn
  have hn3 : n < 3 := by simpa using hn
  simp only [List.getElem_zip,Vector.getElem_toList]
  obtain ⟨_,side⟩ := h ⟨n,hn3⟩
  rcases side with z | ⟨pl,d⟩
  · exact .inl z
  · exact .inr ⟨pl,fun m hm ne => d ⟨m,by simpa using hm⟩ (fun e => ne (congrArg Fin.val e))⟩

theorem FreshCells.plan_right {b : Builder} {r : Ext} (h : FreshCells b r) (x : Ext) :
    JoinPlan b Prod.snd (x.toList.zip r.toList) := by
  intro n hn
  have hn3 : n < 3 := by simpa using hn
  simp only [List.getElem_zip,Vector.getElem_toList]
  obtain ⟨_,side⟩ := h ⟨n,hn3⟩
  rcases side with z | ⟨pl,d⟩
  · exact .inl z
  · exact .inr ⟨pl,fun m hm ne => d ⟨m,by simpa using hm⟩ (fun e => ne (congrArg Fin.val e))⟩

private theorem limbs_cells {s t : Builder} {y r : Ext} {k : E} (run : (Val.mk (some y) k).limbs.run s = some (r,t))
    (st : PinState s) : r = y ∧ t = s ∨ FreshCells t r := by
  by_cases hk : k = 0
  · left
    simp [Val.limbs,hk] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨rfl,rfl⟩
  · right
    simp only [Val.limbs,ite_eq_right hk,StateT.run_bind] at run
    obtain ⟨⟨c,u⟩,hc,hg⟩ := Option.bind_eq_some_iff.mp run
    exact (gate_cells hg ((Quietly.vector _ Word.constant_quiet hc st.size).state st)).1

/-- An assertion keeps the pin separation when one side has fresh cells. -/
theorem assertEq_state {s t : Builder} {a b : Val} (run : (a.assertEq b).run s = some ((),t)) (st : PinState s)
    (fresh : FreshVal s a ∨ FreshVal s b) : PinState t := by
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  cases ac <;> cases bc
  · rcases fresh with ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> cases h
  · rename_i y
    change ((do let r ← (Val.constant (k+l)).limbs; joinAll (y.toList.zip r.toList)) : Build Unit).run s = _ at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    have q := Val.limbs_quiet _ hl st.size
    obtain ⟨x,hx,fx⟩ := fresh.resolve_left (by rintro ⟨_,h,_⟩; cases h)
    cases hx
    exact joinAll_state (fun _ => .inl rfl) hj (q.state st) ((fx.quiet st q).plan_left r)
  · rename_i x
    change ((do let r ← (Val.constant (k+l)).limbs; joinAll (x.toList.zip r.toList)) : Build Unit).run s = _ at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    have q := Val.limbs_quiet _ hl st.size
    obtain ⟨x',hx,fx⟩ := fresh.resolve_right (by rintro ⟨_,h,_⟩; cases h)
    cases hx
    exact joinAll_state (fun _ => .inl rfl) hj (q.state st) ((fx.quiet st q).plan_left r)
  · rename_i x y
    change ((do let r ← (Val.mk (some y) (k+l)).limbs; joinAll (x.toList.zip r.toList)) : Build Unit).run s = _ at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    have q := Val.limbs_quiet _ hl st.size
    rcases fresh with ⟨x',hx,fx⟩ | ⟨y',hy,fy⟩
    · cases hx
      exact joinAll_state (fun _ => .inl rfl) hj (q.state st) ((fx.quiet st q).plan_left r)
    · cases hy
      rcases limbs_cells hl st with ⟨rfl,rfl⟩ | fr
      · exact joinAll_state (fun _ => .inr rfl) hj st (fy.plan_right x)
      · exact joinAll_state (fun _ => .inr rfl) hj (q.state st) (fr.plan_right x)

private theorem constant_words (vs : List UInt64) {s u : Builder} {r : List Word}
    (run : (vs.mapM Word.constant).run s = some (r,u)) (size : s.parent.size = s.values.size) :
    ∀ c ∈ r, (∃ k : UInt64, s.constants[k]? = some c) ∨ s.parent.size ≤ c := by
  induction vs generalizing s r with
  | nil => simp at run; obtain ⟨rfl,rfl⟩ := run; simp
  | cons v vs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨⟨i,s1⟩,hi,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨r',u'⟩,hr,e⟩ := Option.bind_eq_some_iff.mp rest
    cases e
    have q := Word.constant_quiet v hi size
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · change (Word.constant v).run s = some (c,s1) at hi
      cases h : s.constants[v]? with
      | some j => simp [Word.constant,h] at hi; obtain ⟨rfl,_⟩ := hi; exact .inl ⟨v,h⟩
      | none => simp [Word.constant,h,Word.free] at hi; obtain ⟨rfl,_⟩ := hi; exact .inr (Nat.le_of_eq size)
    · rcases ih hr (q.values size) c hc with ⟨k,hk⟩ | big
      · exact (q.pins k c hk).imp (fun h => ⟨k,h⟩) (·.1)
      · exact .inr (Nat.le_trans q.size big)

/-- Every word of a constant vector is cached already or is new. -/
theorem constant_vector_words {m : Nat} {vs : Vector UInt64 m} {s u : Builder} {r : Vector Word m}
    (run : (vs.mapM Word.constant).run s = some (r,u)) (size : s.parent.size = s.values.size) :
    ∀ c ∈ r.toList, (∃ k : UInt64, s.constants[k]? = some c) ∨ s.parent.size ≤ c := by
  have eq : Array.toList <$> (Vector.toArray <$> vs.mapM Word.constant) = vs.toList.mapM Word.constant := by
    rw [Vector.toArray_mapM,Array.toList_mapM]; rfl
  have h := congrArg (fun f => f.run s) eq
  simp only [StateT.run_map,run] at h
  exact constant_words _ h.symm size

theorem joinAll_alone {pairs : List (Word × Word)} {s t : Builder} {w : Word}
    (run : (joinAll pairs).run s = some ((),t)) (al : Alone s w) (avoid : ∀ p ∈ pairs, p.1 ≠ w ∧ p.2 ≠ w) :
    Alone t w := by
  induction pairs generalizing s with
  | nil => simp [joinAll] at run; cases run; exact al
  | cons p rest ih =>
    obtain ⟨x,y⟩ := p
    let m := max (root s.parent x) (root s.parent y)
    let n := min (root s.parent x) (root s.parent y)
    let u : Builder := {s with parent := s.parent.set! m n}
    have he : (join x y).run s = some ((),u) := rfl
    have tail : (joinAll rest).run u = some ((),t) := by
      simpa [joinAll,List.forIn_cons,bind_assoc,he] using run
    have h := avoid (x,y) (by simp)
    exact ih tail (al.join h.1 h.2 he) fun p hp => avoid p (by simp [hp])

/-- An assertion keeps an old lone word alone when the word is in neither side. -/
theorem assertEq_alone {s t : Builder} {a b : Val} {w : Word} (run : (a.assertEq b).run s = some ((),t))
    (st : PinState s) (al : Alone s w) (ha : ∀ x, a.cells = some x → w ∉ x.toList)
    (hb : ∀ y, b.cells = some y → w ∉ y.toList) : Alone t w := by
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  have cached {u : Builder} {r : Ext} {m : E} (hl : (Val.constant m).limbs.run s = some (r,u)) :
      ∀ c ∈ r.toList, c ≠ w := by
    intro c hc e
    simp only [Val.limbs,Val.constant] at hl
    rcases constant_vector_words hl st.size c hc with ⟨k',hk⟩ | big
    · exact al.free k' (e ▸ hk)
    · have := al.bound; rw [e] at big; word_omega
  have zipped {x r : Ext} (hx : w ∉ x.toList) (hr : ∀ c ∈ r.toList, c ≠ w) :
      ∀ p ∈ x.toList.zip r.toList, p.1 ≠ w ∧ p.2 ≠ w := fun p hp =>
    ⟨fun e => hx (e ▸ (List.of_mem_zip hp).1),hr _ (List.of_mem_zip hp).2⟩
  cases ac <;> cases bc
  · simp only [Val.assertEq] at run
    by_cases hkl : k + l = 0
    · simp [hkl] at run; exact run ▸ al
    · simp [hkl] at run
  · rename_i y
    change ((do let r ← (Val.constant (k+l)).limbs; joinAll (y.toList.zip r.toList)) : Build Unit).run s = _ at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    exact joinAll_alone hj (al.quiet (Val.limbs_quiet _ hl st.size)) (zipped (hb y rfl) (cached hl))
  · rename_i x
    change ((do let r ← (Val.constant (k+l)).limbs; joinAll (x.toList.zip r.toList)) : Build Unit).run s = _ at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    exact joinAll_alone hj (al.quiet (Val.limbs_quiet _ hl st.size)) (zipped (ha x rfl) (cached hl))
  · rename_i x y
    change ((do let r ← (Val.mk (some y) (k+l)).limbs; joinAll (x.toList.zip r.toList)) : Build Unit).run s = _ at run
    obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
    have q := Val.limbs_quiet _ hl st.size
    refine joinAll_alone hj (al.quiet q) (zipped (ha x rfl) fun c hc e => ?_)
    by_cases hk : k + l = 0
    · simp [Val.limbs,hk] at hl
      obtain ⟨rfl,rfl⟩ := hl
      exact hb y rfl (e ▸ hc)
    · simp only [Val.limbs,ite_eq_right hk] at hl
      obtain ⟨⟨cs,v⟩,hc',hg⟩ := Option.bind_eq_some_iff.mp hl
      have qv := Quietly.vector _ Word.constant_quiet hc' st.size
      obtain ⟨j,hjl,hj⟩ := List.mem_iff_getElem.mp hc
      rw [Vector.getElem_toList] at hj
      rcases (gate_cells hg (qv.state st)).2.1 ⟨j,by simpa using hjl⟩ with z | big
      · simp only [Fin.getElem_fin] at z
        exact al.ne_zero (e ▸ hj ▸ z)
      · have := Nat.lt_of_lt_of_le al.bound qv.size
        simp only [Fin.getElem_fin] at big
        rw [hj,e] at big; word_omega

/-- Each limb is word 0 or an alone word, and the nonzero limbs differ. -/
def AloneCells (b : Builder) (x : Ext) : Prop :=
  ∀ i : Fin 3, x[i] = 0 ∨ Alone b x[i] ∧ ∀ j : Fin 3, j ≠ i → x[j] ≠ x[i]

def AloneVal (b : Builder) (v : Val) : Prop := ∃ x, v.cells = some x ∧ AloneCells b x

/-- Each limb is word 0 or a word from index `n` on. -/
def NewVal (n : Nat) (v : Val) : Prop := ∀ x, v.cells = some x → ∀ i : Fin 3, x[i] = 0 ∨ n ≤ x[i]

theorem root_zero_word (p : Array Word) : root p 0 = 0 := by rw [root_def]; simp

theorem AloneCells.fresh {b : Builder} {x : Ext} (h : AloneCells b x) (st : PinState b) : FreshCells b x := by
  intro i
  rcases h i with z | ⟨al,d⟩
  · rw [z]; exact ⟨Nat.lt_trans Nat.zero_lt_one st.base,.inl (root_zero_word _)⟩
  · refine ⟨al.bound,.inr ⟨al.plain,fun j ne => ?_⟩⟩
    rw [al.self_root]
    rcases h j with zj | ⟨aj,_⟩
    · rw [zj,root_zero_word]; exact Ne.symm al.ne_zero
    · rw [aj.self_root]; exact d j ne

theorem AloneVal.fresh {b : Builder} {v : Val} (h : AloneVal b v) (st : PinState b) : FreshVal b v :=
  let ⟨x,hx,a⟩ := h; ⟨x,hx,a.fresh st⟩

theorem AloneCells.quiet {s t : Builder} {x : Ext} (h : AloneCells s x) (q : Quiet s t) : AloneCells t x :=
  fun i => (h i).imp_right fun ⟨al,d⟩ => ⟨al.quiet q,d⟩

theorem AloneVal.quiet {s t : Builder} {v : Val} (h : AloneVal s v) (q : Quiet s t) : AloneVal t v :=
  let ⟨x,hx,a⟩ := h; ⟨x,hx,a.quiet q⟩

theorem NewVal.mono {m n : Nat} {v : Val} (h : NewVal n v) (le : m ≤ n) : NewVal m v :=
  fun x hx i => (h x hx i).imp_right (Nat.le_trans le)

/-- The limbs of a gate output are word 0 or new alone words. -/
theorem gate_alone {s t : Builder} {a b c d : Ext} (run : (gate a b c).run s = some (d,t)) (st : PinState s) :
    AloneCells t d ∧ ∀ i : Fin 3, d[i] = 0 ∨ s.parent.size ≤ d[i] := by
  obtain ⟨fc,news,_,al⟩ := gate_cells run st
  refine ⟨fun i => ?_,news⟩
  by_cases z : d[i] = 0
  · exact .inl z
  · refine .inr ⟨al i z,fun j ne e => ?_⟩
    have nz : root t.parent d[i] ≠ 0 := by rw [(al i z).self_root]; exact z
    exact ((fc i).2.resolve_left nz).2 j ne (by rw [e])

private theorem gate_val {s t : Builder} {p q r : Ext} {v : Val}
    (run : (Val.fromLimbs <$> gate p q r).run s = some (v,t)) (st : PinState s) :
    AloneVal t v ∧ NewVal s.parent.size v ∧ v.offset = 0 := by
  cases hg : (gate p q r).run s with
  | none => simp [hg] at run
  | some z =>
    obtain ⟨d,w⟩ := z
    simp [hg] at run
    obtain ⟨rfl,rfl⟩ := run
    obtain ⟨al,nw⟩ := gate_alone hg st
    exact ⟨⟨d,rfl,al⟩,fun x hx => by cases hx; exact nw,rfl⟩

/-- A product of two values with cells is a new gate output. -/
theorem mul_cells {s t : Builder} {a b v : Val} (run : (a.mul b).run s = some (v,t)) (st : PinState s)
    {x y : Ext} (ha : a.cells = some x) (hb : b.cells = some y) :
    AloneVal t v ∧ NewVal s.parent.size v ∧ v.offset = 0 := by
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  cases ha; cases hb
  simp only [Val.mul] at run
  by_cases h1 : (decide (k = 0) && decide (l = 1)) = true
  · simp only [h1,↓reduceIte] at run; exact gate_val run st
  simp only [h1,Bool.false_eq_true,↓reduceIte] at run
  by_cases h2 : (decide (k = 1) && decide (l = 0)) = true
  · simp only [h2,↓reduceIte] at run; exact gate_val run st
  simp only [h2,Bool.false_eq_true,↓reduceIte] at run
  obtain ⟨⟨x',u⟩,hl,rest⟩ := Option.bind_eq_some_iff.mp run
  have qu := Val.limbs_quiet _ hl st.size
  have su := qu.state st
  by_cases h3 : l = 1
  · simp only [h3,↓reduceIte] at rest
    obtain ⟨al,nw,o⟩ := gate_val rest su
    exact ⟨al,nw.mono qu.size,o⟩
  · simp only [h3,↓reduceIte] at rest
    obtain ⟨⟨y',w⟩,hl',rest'⟩ := Option.bind_eq_some_iff.mp rest
    have qw := Val.limbs_quiet _ hl' su.size
    obtain ⟨al,nw,o⟩ := gate_val rest' (qw.state su)
    exact ⟨al,nw.mono (Nat.le_trans qu.size qw.size),o⟩

/-- A sum of two values with cells has no cells, or it is a new gate output. -/
theorem add_cells {s t : Builder} {a b v : Val} (run : (a.add b).run s = some (v,t)) (st : PinState s)
    {x y : Ext} (ha : a.cells = some x) (hb : b.cells = some y) :
    v.offset = a.offset + b.offset ∧ (v.cells = none ∧ t = s ∨ AloneVal t v ∧ NewVal s.parent.size v) := by
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  cases ha; cases hb
  unfold Val.add at run
  by_cases e : x = y
  · subst e
    simp at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  · simp [e] at run
    obtain ⟨d,hd,rfl⟩ := run
    obtain ⟨al,nw⟩ := gate_alone hd st
    exact ⟨rfl,.inr ⟨⟨d,rfl,al⟩,fun z hz => by cases hz; exact nw⟩⟩

/-- A sum with a side without cells keeps the cells of the other side. -/
theorem add_none_left {s t : Builder} {a b v : Val} (run : (a.add b).run s = some (v,t)) (ha : a.cells = none) :
    v = ⟨b.cells,a.offset + b.offset⟩ ∧ t = s := by
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  cases ha
  cases bc <;> simp [Val.add] at run <;> obtain ⟨rfl,rfl⟩ := run <;> exact ⟨rfl,rfl⟩

theorem add_none_right {s t : Builder} {a b v : Val} (run : (a.add b).run s = some (v,t)) (hb : b.cells = none) :
    v = ⟨a.cells,a.offset + b.offset⟩ ∧ t = s := by
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  cases hb
  cases ac <;> simp [Val.add] at run <;> obtain ⟨rfl,rfl⟩ := run <;> exact ⟨rfl,rfl⟩

/-- A scaled value is the constant 0, the same cells, or a new gate output. -/
theorem scale_cells {s t : Builder} {x : Ext} {k l : E} {v : Val} (run : (Val.scale x k l).run s = some (v,t))
    (st : PinState s) :
    l = 0 ∧ v = Val.constant 0 ∧ t = s ∨ l = 1 ∧ v = ⟨some x,k⟩ ∧ t = s ∨
      v.offset = k * l ∧ AloneVal t v ∧ NewVal s.parent.size v := by
  unfold Val.scale at run
  by_cases h0 : l = 0
  · simp [h0] at run; obtain ⟨rfl,rfl⟩ := run; exact .inl ⟨h0,rfl,rfl⟩
  by_cases h1 : l = 1
  · simp [h1] at run; obtain ⟨rfl,rfl⟩ := run; exact .inr (.inl ⟨h1,rfl,rfl⟩)
  simp only [h0,h1,↓reduceIte] at run
  obtain ⟨⟨c,u⟩,hc,rest⟩ := Option.bind_eq_some_iff.mp run
  have qu := Val.limbs_quiet _ hc st.size
  obtain ⟨⟨d,w⟩,hd,e⟩ := Option.bind_eq_some_iff.mp rest
  simp at e
  obtain ⟨rfl,rfl⟩ := e
  obtain ⟨al,nw⟩ := gate_alone hd (qu.state st)
  exact .inr (.inr ⟨rfl,⟨d,rfl,al⟩,fun z hz => by cases hz; exact fun i => (nw i).imp_right (Nat.le_trans qu.size)⟩)

/-- A product with a side without cells is a constant or scales the cells of the other side. -/
theorem mul_none_left {s t : Builder} {a b v : Val} (run : (a.mul b).run s = some (v,t)) (ha : a.cells = none) :
    b.cells = none ∧ v = Val.constant (a.offset * b.offset) ∧ t = s ∨
      ∃ y, b.cells = some y ∧ (Val.scale y b.offset a.offset).run s = some (v,t) := by
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  cases ha
  cases bc with
  | none => simp [Val.mul] at run; obtain ⟨rfl,rfl⟩ := run; exact .inl ⟨rfl,rfl,rfl⟩
  | some y => exact .inr ⟨y,rfl,run⟩

theorem mul_none_right {s t : Builder} {a b v : Val} (run : (a.mul b).run s = some (v,t)) (hb : b.cells = none) :
    a.cells = none ∧ v = Val.constant (a.offset * b.offset) ∧ t = s ∨
      ∃ x, a.cells = some x ∧ (Val.scale x a.offset b.offset).run s = some (v,t) := by
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  cases hb
  cases ac with
  | none => simp [Val.mul] at run; obtain ⟨rfl,rfl⟩ := run; exact .inl ⟨rfl,rfl,rfl⟩
  | some x => exact .inr ⟨x,rfl,run⟩

/-- The limbs of the constant 0 are three copies of word 0. -/
theorem zero_limbs {s : Builder} (st : PinState s) : (Val.constant 0).limbs.run s = some (#v[0,0,0],s) := by
  have w : words 0 = #v[0,0,0] := by decide
  have c : (Word.constant 0).run s = some (0,s) := by simp [Word.constant,st.zero]
  have eq : Array.toList <$> (Vector.toArray <$> (#v[0,0,0] : Vector UInt64 3).mapM Word.constant) =
      [0,0,0].mapM Word.constant := by rw [Vector.toArray_mapM,Array.toList_mapM]
  have h := congrArg (fun f => f.run s) eq
  simp only [Val.limbs,Val.constant,w]
  cases hr : (Vector.mapM Word.constant #v[(0 : UInt64),0,0]).run s with
  | none => simp only [StateT.run_map,hr] at h; simp [c] at h
  | some p =>
    obtain ⟨r,u⟩ := p
    simp only [StateT.run_map,hr] at h
    simp [c] at h
    obtain ⟨h1,rfl⟩ := h
    rw [show r = #v[0,0,0] from Vector.toArray_inj.mp (Array.toList_inj.mp (by simpa using h1))]

/-- One side has fresh cells, or no side has cells, or one side has none and the offsets cancel. -/
def AssertSafe (s : Builder) (a b : Val) : Prop :=
  FreshVal s a ∨ FreshVal s b ∨ a.cells = none ∧ b.cells = none ∨
    (a.cells = none ∨ b.cells = none) ∧ a.offset + b.offset = 0

private theorem zero_plan (b : Builder) (x : Ext) :
    JoinPlan b Prod.snd (x.toList.zip (#v[0,0,0] : Ext).toList) := by
  intro n hn
  have hn3 : n < 3 := by simpa using hn
  left
  match n, hn3 with
  | 0, _ | 1, _ | 2, _ => simp [root_zero_word]

/-- An assertion keeps the pin separation when it is safe. -/
theorem assertEq_safe {s t : Builder} {a b : Val} (run : (a.assertEq b).run s = some ((),t)) (st : PinState s)
    (safe : AssertSafe s a b) : PinState t := by
  rcases safe with f | f | ⟨ha,hb⟩ | ⟨h,kl⟩
  · exact assertEq_state run st (.inl f)
  · exact assertEq_state run st (.inr f)
  · obtain ⟨ac,k⟩ := a
    obtain ⟨bc,l⟩ := b
    cases ha; cases hb
    simp only [Val.assertEq] at run
    by_cases hkl : k + l = 0
    · simp [hkl] at run; exact run ▸ st
    · simp [hkl] at run
  · obtain ⟨ac,k⟩ := a
    obtain ⟨bc,l⟩ := b
    simp only at kl
    rcases h with h | h <;> cases h
    · cases bc with
      | none => simp only [Val.assertEq,kl] at run; simp at run; exact run ▸ st
      | some y =>
        change ((do let r ← (Val.constant (k+l)).limbs; joinAll (y.toList.zip r.toList)) : Build Unit).run s = _ at run
        rw [kl] at run
        obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
        have hl' : (Val.constant 0).limbs.run s = some (r,u) := hl
        rw [zero_limbs st] at hl'
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hl')
        exact joinAll_state (fun _ => .inr rfl) hj st (zero_plan s y)
    · cases ac with
      | none => simp only [Val.assertEq,kl] at run; simp at run; exact run ▸ st
      | some x =>
        change ((do let r ← (Val.constant (k+l)).limbs; joinAll (x.toList.zip r.toList)) : Build Unit).run s = _ at run
        rw [kl] at run
        obtain ⟨⟨r,u⟩,hl,hj⟩ := Option.bind_eq_some_iff.mp run
        have hl' : (Val.constant 0).limbs.run s = some (r,u) := hl
        rw [zero_limbs st] at hl'
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hl')
        exact joinAll_state (fun _ => .inr rfl) hj st (zero_plan s x)

end VerifierCircuit.Proof.Pins
