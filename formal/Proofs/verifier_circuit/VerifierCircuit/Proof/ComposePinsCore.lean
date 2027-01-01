module

public import VerifierCircuit.Proof.FinishJoin
import Std.Data.TreeMap.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open Spec.VerifierCircuit

/-- `omega` after unfolding the word abbreviation. -/
macro "word_omega" : tactic => `(tactic| ((try simp only [Word] at *) <;> omega))

/-- Two cached words share a copy class only in the class of word 0. -/
def Separate (b : Builder) : Prop :=
  ∀ (k v : UInt64) (i j : Word), b.constants[k]? = some i → b.constants[v]? = some j →
    root b.parent i = root b.parent j → root b.parent i ≠ 0 → i = j

structure PinState (b : Builder) : Prop where
  separate : Separate b
  size : b.parent.size = b.values.size
  base : 1 < b.parent.size
  cached : ∀ (k : UInt64) (i : Word), b.constants[k]? = some i → i < b.parent.size
  zero : b.constants[(0 : UInt64)]? = some 0

/-- An allocated word that is the only member of its copy class and is not cached. -/
structure Alone (b : Builder) (w : Word) : Prop where
  bound : w < b.parent.size
  only : ∀ u, root b.parent u = root b.parent w → u = w
  free : ∀ k : UInt64, b.constants[k]? ≠ some w

/-- A step that keeps every old copy class, adds new words as their own classes and caches only new words. -/
structure Quiet (s t : Builder) : Prop where
  size : s.parent.size ≤ t.parent.size
  old : ∀ i < s.parent.size, t.parent[i]! = s.parent[i]!
  new : ∀ i, s.parent.size ≤ i → i < t.parent.size → t.parent[i]! = i
  pins : ∀ (k : UInt64) (j : Word), t.constants[k]? = some j →
    s.constants[k]? = some j ∨ s.parent.size ≤ j ∧ j < t.parent.size
  keep : ∀ (k : UInt64) (j : Word), s.constants[k]? = some j → t.constants[k]? = some j
  values : s.parent.size = s.values.size → t.parent.size = t.values.size

theorem root_def (p : Array Word) (u : Word) : root p u = if p[u]! < u then root p p[u]! else u := by
  rw [root]

theorem root_out {p : Array Word} {u : Word} (h : p.size ≤ u) : root p u = 0 := by
  have z : p[u]! = 0 := getElem!_neg p u (Nat.not_lt_of_le h)
  rw [root_def,z]
  by_cases hu : 0 < u
  · rw [ite_eq_left hu,root_def,ite_eq_right (Nat.not_lt_zero _)]
  · rw [ite_eq_right hu]; exact Nat.eq_zero_of_not_pos hu

theorem root_root (p : Array Word) (u : Word) : root p (root p u) = root p u := by
  rw [root_def p (root p u),ite_eq_right (root_terminal p u)]

theorem Quiet.refl (s : Builder) : Quiet s s :=
  ⟨Nat.le_refl _,fun _ _ => rfl,fun _ a b => absurd b (Nat.not_lt_of_le a),fun _ _ h => .inl h,fun _ _ h => h,id⟩

theorem Quiet.trans {s t u : Builder} (a : Quiet s t) (b : Quiet t u) : Quiet s u := by
  refine ⟨Nat.le_trans a.size b.size,fun i h => (b.old i (Nat.lt_of_lt_of_le h a.size)).trans (a.old i h),?_,?_,
    fun k j h => b.keep k j (a.keep k j h),b.values ∘ a.values⟩
  · intro i lo hi
    by_cases mid : i < t.parent.size
    · exact (b.old i mid).trans (a.new i lo mid)
    · exact b.new i (Nat.le_of_not_lt mid) hi
  · intro k j h
    rcases b.pins k j h with old | ⟨lo,hi⟩
    · rcases a.pins k j old with o | ⟨l,m⟩
      · exact .inl o
      · exact .inr ⟨l,Nat.lt_of_lt_of_le m b.size⟩
    · exact .inr ⟨Nat.le_trans a.size lo,hi⟩

theorem Quiet.root_old {s t : Builder} (q : Quiet s t) {u : Word} (h : u < s.parent.size) :
    root t.parent u = root s.parent u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    rw [root_def t.parent u,root_def s.parent u,q.old u h]
    by_cases lt : s.parent[u]! < u
    · rw [ite_eq_left lt,ite_eq_left lt]; exact ih _ lt (Nat.lt_trans lt h)
    · rw [ite_eq_right lt,ite_eq_right lt]

theorem Quiet.root_new {s t : Builder} (q : Quiet s t) {u : Word} (lo : s.parent.size ≤ u) (hi : u < t.parent.size) :
    root t.parent u = u := by
  rw [root_def,q.new u lo hi,ite_eq_right (Nat.lt_irrefl u)]

theorem Quiet.state {s t : Builder} (q : Quiet s t) (st : PinState s) : PinState t := by
  have side {k : UInt64} {i : Word} (h : t.constants[k]? = some i) :
      s.constants[k]? = some i ∧ i < s.parent.size ∧ root t.parent i = root s.parent i ∨
        s.parent.size ≤ i ∧ i < t.parent.size ∧ root t.parent i = i := by
    rcases q.pins k i h with old | ⟨lo,hi⟩
    · have b := st.cached k i old
      exact .inl ⟨old,b,q.root_old b⟩
    · exact .inr ⟨lo,hi,q.root_new lo hi⟩
  refine ⟨?_,q.values st.size,Nat.lt_of_lt_of_le st.base q.size,?_,q.keep 0 0 st.zero⟩
  · intro k v i j hi hj same nz
    rcases side hi with ⟨pi,bi,ri⟩ | ⟨li,_,ri⟩ <;> rcases side hj with ⟨pj,bj,rj⟩ | ⟨lj,_,rj⟩
    · rw [ri,rj] at same; rw [ri] at nz
      exact st.separate k v i j pi pj same nz
    · have := Nat.lt_of_le_of_lt (root_le s.parent i) bi
      have := ri.symm.trans (same.trans rj); word_omega
    · have := Nat.lt_of_le_of_lt (root_le s.parent j) bj
      have := rj.symm.trans (same.symm.trans ri); word_omega
    · rw [ri,rj] at same; exact same
  · intro k i h
    rcases side h with ⟨_,b,_⟩ | ⟨_,b,_⟩
    · exact Nat.lt_of_lt_of_le b q.size
    · exact b

theorem Alone.self_root {b : Builder} {w : Word} (a : Alone b w) : root b.parent w = w :=
  a.only _ (root_root _ _)

theorem Alone.ne_zero {b : Builder} {w : Word} (a : Alone b w) : w ≠ 0 := by
  intro z
  have := a.only (b.parent.size + 1) (by rw [root_out (Nat.le_succ _),a.self_root,z])
  word_omega

theorem Alone.quiet {s t : Builder} {w : Word} (a : Alone s w) (q : Quiet s t) : Alone t w := by
  have rw' := (q.root_old a.bound).trans a.self_root
  refine ⟨Nat.lt_of_lt_of_le a.bound q.size,?_,?_⟩
  · intro u same
    rw [rw'] at same
    by_cases hu : u < s.parent.size
    · exact a.only u ((q.root_old hu).symm.trans (same.trans a.self_root.symm))
    · by_cases ht : u < t.parent.size
      · rw [q.root_new (Nat.le_of_not_lt hu) ht] at same; exact same
      · rw [root_out (Nat.le_of_not_lt ht)] at same
        exact absurd same.symm a.ne_zero
  · intro k h
    rcases q.pins k w h with old | ⟨lo,_⟩
    · exact a.free k old
    · exact absurd a.bound (Nat.not_lt_of_le lo)

private theorem set_self {p : Array Word} {m : Word} (n : Word) (h : m < p.size) : (p.set! m n)[m]! = n := by
  simp [Array.set!,h]

private theorem set_other {p : Array Word} {m u : Word} (n : Word) (h : u ≠ m) : (p.set! m n)[u]! = p[u]! := by
  simp [Array.set!,getElem!_def,Ne.symm h]

private theorem set_out {p : Array Word} {m : Word} (n : Word) (h : ¬ m < p.size) : p.set! m n = p := by
  simp [Array.set!,Array.setIfInBounds,h]

/-- Linking root `m` below root `n` moves exactly the class of `m`. -/
theorem root_set {p : Array Word} {m n : Word} (hm : ¬ p[m]! < m) (hn : ¬ p[n]! < n) (le : n ≤ m) (u : Word) :
    root (p.set! m n) u = if root p u = m then n else root p u := by
  have rm : root p m = m := by rw [root_def,ite_eq_right hm]
  by_cases big : m < p.size
  · have atn : root (p.set! m n) n = n := by
      by_cases e : n = m
      · subst e; rw [root_def,set_self _ big,ite_eq_right (Nat.lt_irrefl _)]
      · rw [root_def,set_other n e,ite_eq_right hn]
    induction u using Nat.strongRecOn with
    | ind u ih =>
      by_cases e : u = m
      · rw [e,ite_eq_left rm,root_def,set_self n big]
        rcases Nat.eq_or_lt_of_le le with eq | lt
        · rw [eq,ite_eq_right (Nat.lt_irrefl _)]
        · rw [ite_eq_left lt,atn]
      · rw [root_def (p.set! m n) u,set_other n e,root_def p u]
        by_cases lt : p[u]! < u
        · rw [ite_eq_left lt,ite_eq_left lt,ih _ lt]
        · rw [ite_eq_right lt,ite_eq_right lt,ite_eq_right e]
  · have z : p[m]! = 0 := getElem!_neg p m big
    have m0 : m = 0 := by word_omega
    have n0 : n = 0 := by word_omega
    rw [set_out n big]
    split
    next h => rw [h,n0,m0]
    next => rfl

private theorem join_parent {s t : Builder} {x y : Word} (run : (join x y).run s = some ((),t)) :
    t = {s with parent := s.parent.set! (max (root s.parent x) (root s.parent y))
                  (min (root s.parent x) (root s.parent y))} := by
  change some _ = some _ at run
  cases run; rfl

/-- The root of a word after a join. -/
theorem root_join {s t : Builder} {x y : Word} (run : (join x y).run s = some ((),t)) (u : Word) :
    root t.parent u = if root s.parent u = max (root s.parent x) (root s.parent y) then
      min (root s.parent x) (root s.parent y) else root s.parent u := by
  rw [join_parent run]
  have tx := root_terminal s.parent x
  have ty := root_terminal s.parent y
  apply root_set
  · rcases Nat.le_total (root s.parent x) (root s.parent y) with h | h
    · rwa [Nat.max_eq_right h]
    · rwa [Nat.max_eq_left h]
  · rcases Nat.le_total (root s.parent x) (root s.parent y) with h | h
    · rwa [Nat.min_eq_left h]
    · rwa [Nat.min_eq_right h]
  · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)

/-- The copy class of the word holds no cached word. -/
def Plain (b : Builder) (w : Word) : Prop :=
  ∀ (k : UInt64) (c : Word), b.constants[k]? = some c → root b.parent c ≠ root b.parent w

theorem Alone.plain {b : Builder} {w : Word} (al : Alone b w) : Plain b w :=
  fun k c hc hr => al.free k (al.only c hr ▸ hc)

theorem Plain.quiet {s t : Builder} {w : Word} (pl : Plain s w) (hw : w < s.parent.size) (st : PinState s)
    (q : Quiet s t) : Plain t w := by
  intro k c hc
  rw [q.root_old hw]
  rcases q.pins k c hc with old | ⟨lo,hi⟩
  · rw [q.root_old (st.cached k c old)]; exact pl k c old
  · rw [q.root_new lo hi]
    have := Nat.lt_of_le_of_lt (root_le s.parent w) hw
    intro e; word_omega

/-- One side of a safe join has a plain class or is already in the class of word 0. -/
def SafeJoin (b : Builder) (x y : Word) : Prop :=
  Plain b x ∨ Plain b y ∨ root b.parent x = 0 ∨ root b.parent y = 0

theorem join_state {s t : Builder} {x y : Word} (run : (join x y).run s = some ((),t)) (st : PinState s)
    (safe : SafeJoin s x y) : PinState t := by
  have r := root_join run
  have eq := join_parent run
  have cs : t.constants = s.constants := by rw [eq]
  refine ⟨?_,by rw [eq]; simpa using st.size,by rw [eq]; simpa using st.base,
    fun k i h => by rw [eq]; simpa using st.cached k i (cs ▸ h),cs ▸ st.zero⟩
  intro k v i j hi hj same nz
  rw [cs] at hi hj
  rw [r,r] at same; rw [r] at nz
  by_cases ss : root s.parent i = root s.parent j
  · apply st.separate k v i j hi hj ss
    intro z; apply nz; split <;> word_omega
  · exfalso
    have key : (root s.parent i = root s.parent x ∧ root s.parent j = root s.parent y ∨
        root s.parent i = root s.parent y ∧ root s.parent j = root s.parent x) ∧
        root s.parent x ≠ 0 ∧ root s.parent y ≠ 0 := by
      split at same <;> split at same <;> split at nz <;> word_omega
    obtain ⟨side,nx,ny⟩ := key
    rcases safe with pl | pl | z | z
    · rcases side with ⟨e,_⟩ | ⟨_,e⟩
      · exact pl k i hi e
      · exact pl v j hj e
    · rcases side with ⟨_,e⟩ | ⟨e,_⟩
      · exact pl v j hj e
      · exact pl k i hi e
    · exact nx z
    · exact ny z

theorem Alone.join {s t : Builder} {w x y : Word} (al : Alone s w) (hx : x ≠ w) (hy : y ≠ w)
    (run : (join x y).run s = some ((),t)) : Alone t w := by
  have eq := join_parent run
  have r := root_join run
  have ax : root s.parent x ≠ w := fun h => hx (al.only x (h.trans al.self_root.symm))
  have ay : root s.parent y ≠ w := fun h => hy (al.only y (h.trans al.self_root.symm))
  have mw : max (root s.parent x) (root s.parent y) ≠ w := by
    rcases Nat.le_total (root s.parent x) (root s.parent y) with h | h
    · rwa [Nat.max_eq_right h]
    · rwa [Nat.max_eq_left h]
  have nw : min (root s.parent x) (root s.parent y) ≠ w := by
    rcases Nat.le_total (root s.parent x) (root s.parent y) with h | h
    · rwa [Nat.min_eq_left h]
    · rwa [Nat.min_eq_right h]
  refine ⟨by rw [eq]; simpa using al.bound,?_,fun k h => al.free k (by rw [eq] at h; exact h)⟩
  intro u same
  rw [r u,r w,al.self_root,ite_eq_right (Ne.symm mw)] at same
  split at same
  · exact absurd same nw
  · exact al.only u (same.trans al.self_root.symm)

theorem root_zero_join {s t : Builder} {w x y : Word} (z : root s.parent w = 0)
    (run : (join x y).run s = some ((),t)) : root t.parent w = 0 := by
  rw [root_join run,z]
  split <;> word_omega

end VerifierCircuit.Proof.Pins
