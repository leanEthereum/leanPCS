module

public import VerifierCircuit.Proof.ComposePinsWhirUSwitch
public import Spec.VerifierCircuit.Universal.Whir
import Batteries.Control.Lemmas

/-! # The pin facts of the WHIR fold state and the tail of a universal level

The sums loop of a level adds the row value times the selector of the last level to the sum of the values of each
slot, and the coordinates times that selector to the sums of its coordinates. Each new sum is made from its inputs and
from new words. So the sums of the values share no word with each other, with the sums of the coordinates or with
other allocated values, where the inputs of different slots share no word.

`FoldPins` states the pin facts of the fold state between the levels that the residual checks of `last` and the final
sumcheck read. The coordinates of the query slots take only the cells of the slots and new cells. The tail of a level,
the sums of the residual, of the values and of the coordinates, keeps `FoldPins` where the new inputs share no word
with the values.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open LeanVM.Parameters Spec.VerifierCircuit VerifierCircuit.Proof.Pins.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The values that the sum of slot `j` reads. They are the sum of the slot before the level and, where the selector of
the last level is the constant 1, the row value of the slot. -/
def sumInputs (last : Val) (values : List Val) (pairs : List (Val × List Val)) (j : Nat) : List Val :=
  (pairs[j]?.map (·.1)).toList ++ if last = .constant 1 then values[j]?.toList else []

/-- The pin facts of the sums `ps` of a level at `t`. The sums of the values have offset zero and no cells or alone
cells, the sums of the coordinates have offset zero and are allocated, and the sums of the values share no word with
each other, with the sums of the coordinates or with `others`. -/
def Sums (t : Builder) (others : List Val) (ps : List (Val × List Val)) : Prop :=
  (∀ p ∈ ps, (p.1.offset = 0 ∧ Lone t p.1) ∧ ∀ c ∈ p.2, c.offset = 0 ∧ Below t.parent.size c) ∧
    (ps.map (·.1)).Pairwise Front.Apart ∧ ∀ a ∈ ps.map (·.1), ∀ c ∈ (ps.map (·.2)).flatten ++ others, Front.Apart a c

section
variable {s t : Builder} {tr : Transcript} {a b v : Val}

/-- An option read in a walk returns its value and changes nothing. -/
theorem WEnds.option {α : Type} (o : Option α) :
    WEnds s tr (liftM o : Walk α) fun x u t => o = some x ∧ u = tr ∧ t = s := by
  refine ⟨fun {x u t} run => ?_⟩
  cases o with
  | none => cases run
  | some y => cases run; exact ⟨rfl,rfl,rfl⟩

/-- A value without cells or with alone cells is allocated. -/
theorem Lone.below (h : Lone t v) (st : PinState t) : Below t.parent.size v := by
  rcases h with n | al
  · intro w m; simp [cellWords,n] at m
  · exact aloneVal_bounded al st

/-- A value allocated before word `m` is allocated before each later word. -/
theorem Below.grow {m n : Nat} (h : Below m v) (le : m ≤ n) : Below n v := fun w hw => Nat.lt_of_lt_of_le (h w hw) le

/-- A product by a value that is not the constant 1, with a right side of offset zero, takes no cell of its sides. -/
theorem mul_from_sel (run : (a.mul b).run s = some (v,t)) (st : PinState s) (one : a ≠ .constant 1)
    (zb : b.offset = 0) : CellsFrom s t [] v := by
  cases ha : a.cells with
  | none =>
    rcases mul_none_left run ha with ⟨-,rfl,-⟩ | ⟨y,hy,hs⟩
    · exact .inl rfl
    · rcases scale_cells hs st with ⟨-,rfl,-⟩ | ⟨h1,-⟩ | ⟨-,al,nw⟩
      · exact .inl rfl
      · obtain ⟨c,k⟩ := a
        cases ha
        cases h1
        exact absurd rfl one
      · exact .inr (.inr ⟨al,nw⟩)
  | some x =>
    cases hb : b.cells with
    | none =>
      rcases mul_none_right run hb with ⟨h,-⟩ | ⟨x',hx,hs⟩
      · rw [ha] at h; cases h
      · rw [zb] at hs
        rcases scale_cells hs st with ⟨-,rfl,-⟩ | ⟨h1,-⟩ | ⟨-,al,nw⟩
        · exact .inl rfl
        · exact absurd h1 (by decide)
        · exact .inr (.inr ⟨al,nw⟩)
    | some y => obtain ⟨al,nw,-⟩ := mul_cells run st ha hb; exact .inr (.inr ⟨al,nw⟩)

/-- A value made from values that share no word with `a` shares no word with `a`, where `a` is allocated before the
value is made. -/
theorem apart_from {q : Builder} {xs : List Val} (h : CellsFrom q t xs v) (hx : ∀ x ∈ xs, Front.Apart x a)
    (ha : Below q.parent.size a) : Front.Apart v a := by
  rcases h with n | ⟨c,m,e⟩ | ⟨-,nw⟩
  · exact apart_none n
  · exact Apart.of_cells e (hx c m)
  · exact Apart.symm (apart_of_lt ha nw)

end

/-- The sums loop of a level keeps the transcript and performs no join. Its sums have the pin facts `Sums`, where the
inputs of the sums of the values have offset zero and no cells or alone cells, the inputs of different slots share no
word, and the inputs of the sums of the values share no word with the inputs of the sums of the coordinates or with
`others`. Where the selector of the last level is the constant 1, each slot has a row value. -/
theorem sums_frame {s : Builder} {tr : Transcript} {last : Val} {values : List Val} {normalized : List (List Val)}
    {pairs : List (Val × List Val)} {others : List Val} (st : PinState s)
    (hin : ∀ j, ∀ a ∈ sumInputs last values pairs j, a.offset = 0 ∧ Lone s a) (hrow : ∀ v ∈ values, v.offset = 0)
    (hc : ∀ c ∈ (pairs.map (·.2)).flatten ++ normalized.flatten, c.offset = 0 ∧ Below s.parent.size c)
    (ho : ∀ y ∈ others, Below s.parent.size y) (slots : last = .constant 1 → pairs.length ≤ values.length)
    (apart : ∀ j k, j ≠ k → ∀ a ∈ sumInputs last values pairs j, ∀ b ∈ sumInputs last values pairs k,
      Front.Apart a b)
    (cross : ∀ j, ∀ a ∈ sumInputs last values pairs j,
      ∀ c ∈ (pairs.map (·.2)).flatten ++ normalized.flatten ++ others, Front.Apart a c) :
    WEnds s tr (forIn pairs.zipIdx (#[] : Array (Val × List Val)) fun x sums => do
      let v ← liftM values[if x.2 < values.length then x.2 else 0]?
      let v ← liftM (last.mul v)
      let sum ← liftM (x.1.1.add v)
      let xs ← liftM normalized[if x.2 < values.length then x.2 else 0]?
      let cs ← (x.1.2.zip xs).mapM fun x => do
        let p ← liftM (last.mul x.2)
        liftM (x.1.add p)
      pure (ForInStep.yield (sums.push (sum, cs ++ x.1.2.drop xs.length)))) fun sums u t =>
      u = tr ∧ Quiet s t ∧ sums.size = pairs.length ∧ Sums t others sums.toList := by
  have inBelow (j : Nat) (a : Val) (m : a ∈ sumInputs last values pairs j) : Below s.parent.size a :=
    Lone.below (hin j a m).2 st
  refine (WEnds.loop pairs.zipIdx #[] _ (fun pre (sums : Array (Val × List Val)) u q => u = tr ∧ Quiet s q ∧
      sums.size = pre.length ∧ Sums q others sums.toList ∧
      (∀ p ∈ sums.toList, ∀ c ∈ (pairs.map (·.2)).flatten ++ normalized.flatten ++ others, Front.Apart p.1 c) ∧
      ∀ p ∈ sums.toList, ∀ k, pre.length ≤ k → ∀ b ∈ sumInputs last values pairs k,
        Front.Apart p.1 b ∧ ∀ c ∈ p.2, Front.Apart c b)
    ⟨rfl,Quiet.refl s,by simp,⟨by simp,.nil,by simp⟩,by simp,by simp⟩ ?step).imp ?fin
  case fin => rintro _ _ _ ⟨e,q,len,h,_⟩; exact ⟨e,q,by simpa using len,h⟩
  rintro pre ⟨⟨v0,c0⟩,m⟩ rest sums u q hxs ⟨rfl,qq,len,⟨hs,pw,sh⟩,hold,fut⟩
  obtain ⟨rfl,hget⟩ := zipIdx_split hxs
  have stq := qq.state st
  have lt : pre.length < pairs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hm : sumInputs last values pairs pre.length =
      v0 :: if last = .constant 1 then values[pre.length]?.toList else [] := by
    simp [sumInputs,hget]
  have m0 : v0 ∈ sumInputs last values pairs pre.length := by rw [hm]; exact List.mem_cons_self
  have mc0 : ∀ c ∈ c0, c ∈ (pairs.map (·.2)).flatten ++ normalized.flatten :=
    fun c mc => List.mem_append_left _ (List.mem_flatten.mpr ⟨c0,List.mem_map.mpr ⟨(v0,c0),
      List.mem_of_getElem? hget,rfl⟩,mc⟩)
  dsimp only
  refine WEnds.bind (WEnds.option _) fun v u1 q1 ⟨hv,e1,e1'⟩ => ?_
  subst u1 q1
  refine WEnds.bind (WEnds.liftE ⟨fun h => h⟩) fun p u2 q2 ⟨e2,hp⟩ => ?_
  subst u2
  have fp : CellsFrom q q2 (if last = .constant 1 then values[pre.length]?.toList else []) p ∧ p.offset = 0 ∧
      Quiet q q2 := by
    obtain ⟨-,zp,qp⟩ := mul_from_right hp stq (hrow v (List.mem_of_getElem? hv))
    refine ⟨?_,zp,qp⟩
    by_cases one : last = .constant 1
    · simp only [one,↓reduceIte]
      simp only [Nat.lt_of_lt_of_le lt (slots one),↓reduceIte] at hv
      rw [hv]
      exact (mul_from_right hp stq (hrow v (List.mem_of_getElem? hv))).1
    · simp only [one,↓reduceIte]
      exact mul_from_sel hp stq one (hrow v (List.mem_of_getElem? hv))
  obtain ⟨fp,zp,qp⟩ := fp
  have st2 := qp.state stq
  refine WEnds.bind (WEnds.liftE ⟨fun h => h⟩) fun sum u3 q3 ⟨e3,hsum⟩ => ?_
  subst u3
  obtain ⟨fs,zs,q23⟩ := add_from hsum st2
  have fs : CellsFrom q q3 (sumInputs last values pairs pre.length) sum := by
    refine fs.bind (fun c mc => ?_) q23 qp.size
    rcases List.mem_cons.mp mc with rfl | mc
    · exact .self m0
    · rw [List.mem_singleton.mp mc]
      exact fp.bind (fun c' mc' => .self (by rw [hm]; exact List.mem_cons_of_mem _ mc')) qp (Nat.le_refl _)
  have zs : sum.offset = 0 := by rw [zs,(hin _ v0 m0).1,zp]; exact add_zero 0
  have q3' := qp.trans q23
  have st3 := q3'.state stq
  have ls : Lone q3 sum := fs.lone fun a ma => Lone.quiet (hin _ a ma).2 (qq.trans q3')
  have bs := Lone.below ls st3
  have oldBelow : ∀ p ∈ sums.toList, Below q.parent.size p.1 ∧ ∀ c ∈ p.2, Below q.parent.size c :=
    fun p mp => ⟨Lone.below (hs p mp).1.2 stq,fun c mc => ((hs p mp).2 c mc).2⟩
  have sumInputs' : ∀ c ∈ (pairs.map (·.2)).flatten ++ normalized.flatten ++ others, Front.Apart sum c := by
    intro c mc
    refine apart_from fs (fun a ma => cross _ a ma c mc) ?_
    rcases List.mem_append.mp mc with mc | mc
    · exact ((hc c mc).2).grow qq.size
    · exact (ho c mc).grow qq.size
  have sumFuture : ∀ k, pre.length < k → ∀ b ∈ sumInputs last values pairs k, Front.Apart sum b :=
    fun k lk b mb => apart_from fs (fun a ma => apart _ k (Nat.ne_of_lt lk) a ma b mb) ((inBelow k b mb).grow qq.size)
  have sumOld : ∀ p ∈ sums.toList, Front.Apart sum p.1 ∧ ∀ c ∈ p.2, Front.Apart sum c := fun p mp =>
    ⟨apart_from fs (fun a ma => Apart.symm (fut p mp _ (Nat.le_refl _) a ma).1) (oldBelow p mp).1,
      fun c mc => apart_from fs (fun a ma => Apart.symm ((fut p mp _ (Nat.le_refl _) a ma).2 c mc))
        ((oldBelow p mp).2 c mc)⟩
  refine WEnds.bind (WEnds.option _) fun xs u4 q4 ⟨hxs4,e4,e4'⟩ => ?_
  subst u4 q4
  have mxs : ∀ x ∈ xs, x ∈ (pairs.map (·.2)).flatten ++ normalized.flatten :=
    fun x mx => List.mem_append_right _ (List.mem_flatten.mpr ⟨xs,List.mem_of_getElem? hxs4,mx⟩)
  let sumsList := sums.toList.map (·.1) ++ [sum]
  have sumsBelow : ∀ a ∈ sumsList, Below q3.parent.size a := by
    intro a ma
    rcases List.mem_append.mp ma with ma | ma
    · obtain ⟨p,mp,rfl⟩ := List.mem_map.mp ma; exact (oldBelow p mp).1.grow q3'.size
    · rw [List.mem_singleton.mp ma]; exact bs
  have sumsInputs : ∀ a ∈ sumsList, ∀ c ∈ (pairs.map (·.2)).flatten ++ normalized.flatten, Front.Apart a c := by
    intro a ma c mc
    rcases List.mem_append.mp ma with ma | ma
    · obtain ⟨p,mp,rfl⟩ := List.mem_map.mp ma; exact hold p mp c (List.mem_append_left _ mc)
    · rw [List.mem_singleton.mp ma]; exact sumInputs' c (List.mem_append_left _ mc)
  refine WEnds.bind (WEnds.mapList _ (fun cs u' t => u' = u ∧ Quiet q3 t ∧ ∀ c ∈ cs, (c.offset = 0 ∧
      Below t.parent.size c) ∧ (∀ a ∈ sumsList, Front.Apart a c) ∧
      ∀ k, pre.length < k → ∀ b ∈ sumInputs last values pairs k, Front.Apart c b)
    ⟨rfl,Quiet.refl _,by simp⟩ fun y my cs u' t ⟨e',qt,hcs⟩ => ?_) fun cs u5 q5 ⟨e5,q35,hcs⟩ => ?_
  · subst u'
    obtain ⟨m1,m2⟩ := List.of_mem_zip my
    have i1 := mc0 _ m1
    have i2 := mxs _ m2
    have stt := qt.state st3
    refine WEnds.bind (WEnds.liftE ⟨fun h => h⟩) fun d u6 q6 ⟨e6,hd⟩ => ?_
    subst u6
    obtain ⟨fd,zd,qd⟩ := mul_from_right hd stt (hc _ i2).1
    refine (WEnds.liftE ⟨fun h => h⟩).imp fun c u7 q7 ⟨e7,hc7⟩ => ?_
    obtain ⟨fc,zc,qc⟩ := add_from hc7 (qd.state stt)
    have fc : CellsFrom t q7 [y.1,y.2] c := by
      refine fc.bind (fun c' mc => ?_) qc qd.size
      rcases List.mem_cons.mp mc with rfl | mc
      · exact .self List.mem_cons_self
      · rw [List.mem_singleton.mp mc]
        exact fd.bind (fun c'' mc'' => by rw [List.mem_singleton.mp mc'']; exact .self (by simp)) qd
          (Nat.le_refl _)
    have ins : ∀ x ∈ [y.1,y.2], x ∈ (pairs.map (·.2)).flatten ++ normalized.flatten := by
      intro x mx
      rcases List.mem_cons.mp mx with rfl | mx
      · exact i1
      · rw [List.mem_singleton.mp mx]; exact i2
    have q7' := qd.trans qc
    refine ⟨e7,qt.trans q7',fun c' mc' => ?_⟩
    rcases List.mem_append.mp mc' with mc' | mc'
    · obtain ⟨h1,h2,h3⟩ := hcs c' mc'
      exact ⟨⟨h1.1,h1.2.grow q7'.size⟩,h2,h3⟩
    · rw [List.mem_singleton.mp mc']
      refine ⟨⟨by rw [zc,(hc _ i1).1,zd]; exact add_zero 0,fc.below (q7'.state stt) fun x mx =>
        ((hc x (ins x mx)).2).grow (qq.trans (q3'.trans (qt.trans q7'))).size⟩,fun a ma => ?_,fun k lk b mb => ?_⟩
      · exact Apart.symm (apart_from fc (fun x mx => Apart.symm (sumsInputs a ma x (ins x mx)))
          ((sumsBelow a ma).grow qt.size))
      · exact apart_from fc (fun x mx => Apart.symm (cross k b mb x (List.mem_append_left _ (ins x mx))))
          ((inBelow k b mb).grow (qq.trans (q3'.trans qt)).size)
  · subst u5
    have hnew : ∀ c ∈ cs ++ c0.drop xs.length, (c.offset = 0 ∧ Below q5.parent.size c) ∧
        (∀ a ∈ sumsList, Front.Apart a c) ∧
        ∀ k, pre.length < k → ∀ b ∈ sumInputs last values pairs k, Front.Apart c b := by
      intro c mc
      rcases List.mem_append.mp mc with mc | mc
      · exact hcs c mc
      · have mC := mc0 c (List.mem_of_mem_drop mc)
        exact ⟨⟨(hc c mC).1,(hc c mC).2.grow (qq.trans (q3'.trans q35)).size⟩,fun a ma => sumsInputs a ma c mC,
          fun k _ b mb => Apart.symm (cross k b mb c (List.mem_append_left _ mC))⟩
    have q5' := q3'.trans q35
    refine WEnds.pure ⟨_,rfl,rfl,qq.trans q5',by simp [len],?_,?_,?_⟩
    · simp only [Sums,Array.toList_push,List.map_append,List.map_cons,List.map_nil,List.flatten_append,
        List.flatten_cons,List.flatten_nil,List.append_nil]
      refine ⟨fun p mp => ?_,List.pairwise_append.mpr ⟨pw,List.pairwise_singleton _ _,fun a ma b mb => ?_⟩,
        fun a ma c mc => ?_⟩
      · rcases List.mem_append.mp mp with mp | mp
        · exact ⟨⟨(hs p mp).1.1,Lone.quiet (hs p mp).1.2 q5'⟩,fun c mc =>
            ⟨((hs p mp).2 c mc).1,((hs p mp).2 c mc).2.grow q5'.size⟩⟩
        · rw [List.mem_singleton.mp mp]; exact ⟨⟨zs,Lone.quiet ls q35⟩,fun c mc => (hnew c mc).1⟩
      · rw [List.mem_singleton.mp mb]
        obtain ⟨p,mp,rfl⟩ := List.mem_map.mp ma
        exact Apart.symm (sumOld p mp).1
      · rcases List.mem_append.mp ma with ma | ma
        · rcases List.mem_append.mp mc with mc | mc
          · rcases List.mem_append.mp mc with mc | mc
            · exact sh a ma c (List.mem_append_left _ mc)
            · exact (hnew c mc).2.1 a (List.mem_append_left _ ma)
          · exact sh a ma c (List.mem_append_right _ mc)
        · rw [List.mem_singleton.mp ma]
          rcases List.mem_append.mp mc with mc | mc
          · rcases List.mem_append.mp mc with mc | mc
            · obtain ⟨l,ml,mcl⟩ := List.mem_flatten.mp mc
              obtain ⟨p,mp,rfl⟩ := List.mem_map.mp ml
              exact (sumOld p mp).2 c mcl
            · exact (hnew c mc).2.1 sum (List.mem_append_right _ (List.mem_singleton_self _))
          · exact sumInputs' c (List.mem_append_right _ mc)
    · simp only [Array.toList_push]
      intro p mp c mc
      rcases List.mem_append.mp mp with mp | mp
      · exact hold p mp c mc
      · rw [List.mem_singleton.mp mp]; exact sumInputs' c mc
    · simp only [Array.toList_push,List.length_append,List.length_singleton]
      intro p mp k lk b mb
      rcases List.mem_append.mp mp with mp | mp
      · exact fut p mp k (by omega) b mb
      · rw [List.mem_singleton.mp mp]
        exact ⟨sumFuture k (by omega) b mb,fun c mc => (hnew c mc).2.2 k (by omega) b mb⟩

/-- The pin facts of the fold state between the levels. The claim is allocated. The values have offset zero, have no
cells or alone cells, and share no word with each other or with the residual and the coordinates. The residual and the
coordinates have offset zero and are allocated. -/
structure FoldPins (s : Builder) (fold : Universal.Whir.FoldState) : Prop where
  state : PinState s
  claim : Below s.parent.size fold.claim
  values : ∀ v ∈ fold.values, v.offset = 0 ∧ Lone s v
  apart : fold.values.Pairwise Front.Apart
  others : ∀ x ∈ fold.residual ++ fold.normalized.flatten, x.offset = 0 ∧ Below s.parent.size x
  shared : ∀ v ∈ fold.values, ∀ x ∈ fold.residual ++ fold.normalized.flatten, Front.Apart v x

section
variable {s t : Builder} {a b v : Val}

/-- A value without cells or with alone cells keeps that along a reach that loses no alone word. -/
theorem lone_reach (h : Lone s v) (r : Reach [] s t) : Lone t v := by
  rcases h with n | ⟨x,hx,al⟩
  · exact .inl n
  · exact .inr ⟨x,hx,fun i => (al i).imp_right fun ⟨a,d⟩ => ⟨r.alone _ a (by simp),d⟩⟩

/-- A query value is new since the start of its level. -/
theorem queryVal_newVal {s₁ : Builder} (h : QueryVal s₁ t v) : NewVal s₁.parent.size v := by
  intro x hx i
  rcases h.2 x[i] (by simp [cellWords,hx]) with z | ⟨lo,-⟩
  · exact .inl z
  · exact .inr lo

/-- A query value is allocated. -/
theorem QueryVal.below {s₁ : Builder} (h : QueryVal s₁ t v) (st : PinState t) : Below t.parent.size v := by
  intro w m
  rcases h.2 w m with rfl | ⟨-,hi⟩
  · exact Nat.lt_trans (by decide) st.base
  · exact hi

/-- Two entries of a list of values that share no word, at different indices, share no word. -/
theorem pairwise_apart {l : List Val} (h : l.Pairwise Front.Apart) {i j : Nat} (hi : l[i]? = some a)
    (hj : l[j]? = some b) (ne : i ≠ j) : Front.Apart a b := by
  obtain ⟨hi',rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj',rfl⟩ := List.getElem?_eq_some_iff.mp hj
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact List.pairwise_iff_getElem.mp h i j hi' hj' lt
  · exact Apart.symm (List.pairwise_iff_getElem.mp h j i hj' hi' lt)

/-- A product takes the cells of one side, no cells or new cells. -/
theorem mul_from (run : (a.mul b).run s = some (v,t)) (st : PinState s) : CellsFrom s t [a,b] v := by
  cases ha : a.cells with
  | none =>
    rcases mul_none_left run ha with ⟨-,rfl,-⟩ | ⟨y,hy,hs⟩
    · exact .inl rfl
    · rcases scale_cells hs st with ⟨-,rfl,-⟩ | ⟨-,rfl,-⟩ | ⟨-,al,nw⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨b,by simp,hy.symm⟩)
      · exact .inr (.inr ⟨al,nw⟩)
  | some x =>
    cases hb : b.cells with
    | none =>
      rcases mul_none_right run hb with ⟨h,-⟩ | ⟨x',hx,hs⟩
      · rw [ha] at h; cases h
      · rcases scale_cells hs st with ⟨-,rfl,-⟩ | ⟨-,rfl,-⟩ | ⟨-,al,nw⟩
        · exact .inl rfl
        · exact .inr (.inl ⟨a,by simp,hx.symm⟩)
        · exact .inr (.inr ⟨al,nw⟩)
    | some y => obtain ⟨al,nw,-⟩ := mul_cells run st ha hb; exact .inr (.inr ⟨al,nw⟩)

/-- A map over a list ends with `R` for each output where each step does and `R` survives a quiet step. -/
theorem Ends.mapList {α β : Type} {xs : List α} {f : α → Build β} {R : β → Builder → Prop}
    (Rq : ∀ {y t t'}, Quiet t t' → R y t → R y t')
    (step : ∀ x ∈ xs, ∀ q, Quiet s q → Ends q (f x) fun y t => Quiet q t ∧ R y t) :
    Ends s (xs.mapM f) fun ys t => Quiet s t ∧ ys.length = xs.length ∧ ∀ y ∈ ys, R y t := by
  induction xs generalizing s with
  | nil => exact Ends.pure ⟨Quiet.refl _,rfl,by simp⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine Ends.bind (step x List.mem_cons_self s (Quiet.refl s)) fun y q1 ⟨qq1,hy⟩ => ?_
    refine Ends.bind (ih fun x' m q qq => step x' (List.mem_cons_of_mem _ m) q (qq1.trans qq))
      fun ys q2 ⟨qq2,len,hys⟩ => Ends.pure ⟨qq1.trans qq2,by simp [len],fun y' m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact Rq qq2 hy
    · exact hys y' m

/-- The coordinates of the query slots take only the cells of the slots and new cells, and have offset zero where
the slots have. There is one list of coordinates for each slot. -/
theorem coordinates_from {mu : Nat} {qs : List Val} (st : PinState s) (z : ∀ q ∈ qs, q.offset = 0) :
    Ends s (Whir.coordinates mu qs) fun cs t => Quiet s t ∧ cs.length = qs.length ∧
      ∀ c ∈ cs, ∀ x ∈ c, CellsFrom s t qs x ∧ x.offset = 0 := by
  unfold Whir.coordinates
  refine Ends.mapList (fun q h x m => ⟨(h x m).1.quiet q,(h x m).2⟩) fun p mp q qq => ?_
  refine Ends.bind (Ends.loop _ _ _ (fun _ (b : Val × Array Val) q' => Quiet q q' ∧
      (CellsFrom s q' qs b.1 ∧ b.1.offset = 0) ∧ ∀ c ∈ b.2, CellsFrom s q' qs c ∧ c.offset = 0)
    ⟨Quiet.refl _,⟨.self mp,z p mp⟩,by simp⟩ ?step) fun b q1 ⟨qq1,_,hout⟩ =>
      Ends.pure ⟨qq1,fun x mx => hout x (by simpa using mx)⟩
  rintro pre ⟨r,i⟩ rest ⟨w,out⟩ q1 _ ⟨qq1,⟨hw,zw⟩,hout⟩
  have st1 := (qq.trans qq1).state st
  refine Ends.bind ⟨fun h => mul_from_const h st1 rfl zw⟩ fun c q2 ⟨fc,zc,qc⟩ => ?_
  have hc : CellsFrom s q2 qs c := fc.bind (fun a ma => by rw [List.mem_singleton.mp ma]; exact hw) qc
    (qq.trans qq1).size
  have hout' : ∀ c' ∈ out.push c, CellsFrom s q2 qs c' ∧ c'.offset = 0 := fun c' m => by
    rcases Array.mem_push.mp m with m | rfl
    exacts [⟨(hout c' m).1.quiet qc,(hout c' m).2⟩,⟨hc,zc⟩]
  have st2 := qc.state st1
  split
  · refine Ends.bind ⟨fun h => add_from h st2⟩ fun d q3 ⟨fd,_,qd⟩ => ?_
    refine Ends.bind (P := fun w' q4 => CellsFrom q3 q4 [w,d] w' ∧ Quiet q3 q4 ∧ w'.offset = 0)
      ⟨fun h => ⟨mul_from h (qd.state st2),Val.mul_quiet _ _ h (qd.state st2).size,
        (mul_offset_zero w d (.inl zw)).run h⟩⟩ fun w' q4 ⟨fw,qw,zw'⟩ => ?_
    refine Ends.pure ⟨_,rfl,qq1.trans (qc.trans (qd.trans qw)),⟨?_,zw'⟩,
      fun c' m => ⟨(hout' c' m).1.quiet (qd.trans qw),(hout' c' m).2⟩⟩
    refine fw.bind (fun a ma => ?_) qw ((qq.trans qq1).trans (qc.trans qd)).size
    rcases List.mem_cons.mp ma with rfl | ma
    · exact (hw.quiet qc).quiet qd
    · rw [List.mem_singleton.mp ma]
      refine fd.bind (fun a' ma' => ?_) qd ((qq.trans qq1).trans qc).size
      rcases List.mem_cons.mp ma' with rfl | ma'
      · exact hw.quiet qc
      · rw [List.mem_singleton.mp ma']; exact .inl rfl
  · exact Ends.pure ⟨_,rfl,qq1.trans qc,⟨hw.quiet qc,zw⟩,hout'⟩

/-- An input of the sum of slot `j` over a zip is the entry `j` of the old sums or, where the selector of the last
level is the constant 1, the row value `j`. -/
theorem mem_sumInputs {last : Val} {values olds : List Val} {coords : List (List Val)} {j : Nat}
    (m : a ∈ sumInputs last values (olds.zip coords) j) :
    olds[j]? = some a ∨ last = .constant 1 ∧ values[j]? = some a := by
  unfold sumInputs at m
  rcases List.mem_append.mp m with m | m
  · left
    cases h : (olds.zip coords)[j]? with
    | none => simp [h] at m
    | some p =>
      obtain ⟨a',b'⟩ := p
      simp only [h,Option.map_some,Option.toList_some,List.mem_singleton] at m
      subst m
      exact (List.getElem?_zip_eq_some.mp h).1
  · right
    by_cases one : last = .constant 1
    · simp only [one,↓reduceIte] at m
      cases h : values[j]? with
      | none => simp [h] at m
      | some b => simp only [h,Option.toList_some,List.mem_singleton] at m; exact ⟨one,m ▸ rfl⟩
    · simp [one] at m

end

/-- The tail of a level makes the sums of the residual, of the values and of the coordinates. It keeps the
transcript, performs no join and gives a fold state with `FoldPins`. The old fold state has the fields of `FoldPins`
at `q`. The row values have offset zero, have no cells or alone cells, and share no word with each other or with the
old fold state. The residual and the coordinates of the level have offset zero, are allocated and share no word with
the values. Where the selector of the last level is the constant 1, each slot has a row value. -/
theorem tailU_frame {merkle : Universal.Whir.Openings} {q : Builder} {tr : Transcript}
    {state : Universal.Whir.FoldState} {claim : Val} {root : Digest} {folds : List Val}
    {glued : List Spec.VerifierCircuit.Whir.Glued} {last : Val} {residual values : List Val}
    {normalized : List (List Val)}
    {pool : merkle.Pool} (st : PinState q) (hc : Below q.parent.size claim)
    (old : ∀ v ∈ state.values, v.offset = 0 ∧ Lone q v) (oldApart : state.values.Pairwise Front.Apart)
    (oldOthers : ∀ x ∈ state.residual ++ state.normalized.flatten, x.offset = 0 ∧ Below q.parent.size x)
    (oldShared : ∀ v ∈ state.values, ∀ x ∈ state.residual ++ state.normalized.flatten, Front.Apart v x)
    (rows : ∀ v ∈ values, v.offset = 0 ∧ Lone q v) (rowsApart : values.Pairwise Front.Apart)
    (fresh : ∀ x ∈ residual ++ normalized.flatten, x.offset = 0 ∧ Below q.parent.size x)
    (apartOld : ∀ v ∈ values, ∀ x ∈ state.values ++ state.residual ++ state.normalized.flatten, Front.Apart v x)
    (apartFresh : ∀ v ∈ state.values ++ values, ∀ x ∈ residual ++ normalized.flatten, Front.Apart v x)
    (slots : last = .constant 1 → state.values.length ≤ values.length) :
    WEnds q tr (do
      let rs ← (state.residual.zip residual).mapM fun x => liftM (x.1.add x.2)
      let sums ← forIn (state.values.zip state.normalized).zipIdx (#[] : Array (Val × List Val)) fun x sums => do
        let v ← liftM values[if x.2 < values.length then x.2 else 0]?
        let v ← liftM (last.mul v)
        let sum ← liftM (x.1.1.add v)
        let xs ← liftM normalized[if x.2 < values.length then x.2 else 0]?
        let cs ← (x.1.2.zip xs).mapM fun x => do
          let p ← liftM (last.mul x.2)
          liftM (x.1.add p)
        pure (ForInStep.yield (sums.push (sum, cs ++ x.1.2.drop xs.length)))
      pure ((⟨claim, root, folds, glued, rs ++ state.residual.drop residual.length, sums.toList.map (·.1),
        sums.toList.map (·.2)⟩ : Universal.Whir.FoldState), pool))
      fun r u t => u = tr ∧ Quiet q t ∧ FoldPins t r.1 ∧ r.1.values.length ≤ state.values.length := by
  have inR : ∀ v ∈ state.values ++ values, ∀ x ∈ state.residual ++ residual,
      Front.Apart v x ∧ x.offset = 0 ∧ Below q.parent.size x := by
    intro v mv x mx
    rcases List.mem_append.mp mx with mx | mx
    · refine ⟨?_,oldOthers x (List.mem_append_left _ mx)⟩
      rcases List.mem_append.mp mv with mv | mv
      · exact oldShared v mv x (List.mem_append_left _ mx)
      · exact apartOld v mv x (List.mem_append_left _ (List.mem_append_right _ mx))
    · exact ⟨apartFresh v mv x (List.mem_append_left _ mx),fresh x (List.mem_append_left _ mx)⟩
  refine WEnds.bind (WEnds.mapList _ (fun rs u' t => u' = tr ∧ Quiet q t ∧ ∀ x ∈ rs, (x.offset = 0 ∧
      Below t.parent.size x) ∧ ∀ v ∈ state.values ++ values, Front.Apart v x)
    ⟨rfl,Quiet.refl _,by simp⟩ fun p mp rs u' t ⟨e,qt,hrs⟩ => ?_) fun rs u1 q1 ⟨e1,qq1,hrs⟩ => ?_
  · subst u'
    obtain ⟨m1,m2⟩ := List.of_mem_zip mp
    have ins : ∀ a ∈ [p.1,p.2], a ∈ state.residual ++ residual := by
      intro a ma
      rcases List.mem_cons.mp ma with rfl | ma
      · exact List.mem_append_left _ m1
      · rw [List.mem_singleton.mp ma]; exact List.mem_append_right _ m2
    refine (WEnds.liftE ⟨fun h => h⟩).imp fun x u2 q2 ⟨e2,hx⟩ => ?_
    have stt := qt.state st
    obtain ⟨fx,zx,qx⟩ := add_from hx stt
    refine ⟨e2,qt.trans qx,fun y my => ?_⟩
    rcases List.mem_append.mp my with my | my
    · exact ⟨⟨(hrs y my).1.1,(hrs y my).1.2.grow qx.size⟩,(hrs y my).2⟩
    · rw [List.mem_singleton.mp my]
      have zx : x.offset = 0 := by
        rw [zx,(oldOthers p.1 (List.mem_append_left _ m1)).1,(fresh p.2 (List.mem_append_left _ m2)).1]
        exact add_zero 0
      refine ⟨⟨zx,fx.below (qx.state stt) fun a ma => ?_⟩,
        fun v mv => Apart.symm (apart_from fx (fun a ma => Apart.symm (inR v mv a (ins a ma)).1) ?_)⟩
      · rcases List.mem_append.mp (ins a ma) with m | m
        · exact ((oldOthers a (List.mem_append_left _ m)).2.grow qt.size).grow qx.size
        · exact ((fresh a (List.mem_append_left _ m)).2.grow qt.size).grow qx.size
      · rcases List.mem_append.mp mv with mv | mv
        · exact (Lone.below (old v mv).2 st).grow qt.size
        · exact (Lone.below (rows v mv).2 st).grow qt.size
  · subst u1
    have st1 := qq1.state st
    have avoid : ∀ a ∈ state.values ++ values, ∀ c ∈ state.normalized.flatten ++ normalized.flatten ++
        (rs ++ state.residual.drop residual.length), Front.Apart a c := by
      intro a ma c mc
      rcases List.mem_append.mp mc with mc | mc
      · rcases List.mem_append.mp mc with mc | mc
        · rcases List.mem_append.mp ma with ma | ma
          · exact oldShared a ma c (List.mem_append_right _ mc)
          · exact apartOld a ma c (List.mem_append_right _ mc)
        · exact apartFresh a ma c (List.mem_append_right _ mc)
      · rcases List.mem_append.mp mc with mc | mc
        · exact (hrs c mc).2 a ma
        · exact (inR a ma c (List.mem_append_left _ (List.mem_of_mem_drop mc))).1
    have inputs : ∀ j, ∀ a ∈ sumInputs last values (state.values.zip state.normalized) j,
        a ∈ state.values ++ values := fun j a ma => by
      rcases mem_sumInputs ma with h | ⟨-,h⟩
      · exact List.mem_append_left _ (List.mem_of_getElem? h)
      · exact List.mem_append_right _ (List.mem_of_getElem? h)
    have coords : ∀ c ∈ ((state.values.zip state.normalized).map (·.2)).flatten, c ∈ state.normalized.flatten := by
      intro c mc
      obtain ⟨l,ml,mcl⟩ := List.mem_flatten.mp mc
      obtain ⟨p,mp,rfl⟩ := List.mem_map.mp ml
      exact List.mem_flatten.mpr ⟨p.2,(List.of_mem_zip mp).2,mcl⟩
    refine WEnds.bind (sums_frame (others := rs ++ state.residual.drop residual.length) st1 (fun j a ma => ?_)
      (fun v mv => (rows v mv).1) (fun c mc => ?_) (fun y my => ?_) (fun one => ?_) (fun j k ne a ma b mb => ?_)
      (fun j a ma c mc => ?_)) fun sums u2 q2 ⟨e2,qq2,len,hS,pw,sh⟩ => ?_
    · rcases List.mem_append.mp (inputs j a ma) with m | m
      · exact ⟨(old a m).1,Lone.quiet (old a m).2 qq1⟩
      · exact ⟨(rows a m).1,Lone.quiet (rows a m).2 qq1⟩
    · rcases List.mem_append.mp mc with mc | mc
      · have h := oldOthers c (List.mem_append_right _ (coords c mc))
        exact ⟨h.1,h.2.grow qq1.size⟩
      · have h := fresh c (List.mem_append_right _ mc)
        exact ⟨h.1,h.2.grow qq1.size⟩
    · rcases List.mem_append.mp my with my | my
      · exact (hrs y my).1.2
      · exact (oldOthers y (List.mem_append_left _ (List.mem_of_mem_drop my))).2.grow qq1.size
    · rw [List.length_zip]; exact Nat.le_trans (Nat.min_le_left _ _) (slots one)
    · rcases mem_sumInputs ma with ha | ⟨-,ha⟩ <;> rcases mem_sumInputs mb with hb | ⟨-,hb⟩
      · exact pairwise_apart oldApart ha hb ne
      · exact Apart.symm (apartOld b (List.mem_of_getElem? hb) a
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? ha))))
      · exact apartOld a (List.mem_of_getElem? ha) b
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? hb)))
      · exact pairwise_apart rowsApart ha hb ne
    · refine avoid a (inputs j a ma) c ?_
      rcases List.mem_append.mp mc with mc | mc
      · rcases List.mem_append.mp mc with mc | mc
        · exact List.mem_append_left _ (List.mem_append_left _ (coords c mc))
        · exact List.mem_append_left _ (List.mem_append_right _ mc)
      · exact List.mem_append_right _ mc
    · have q12 := qq1.trans qq2
      refine WEnds.pure ⟨e2,q12,⟨q12.state st,hc.grow q12.size,fun v mv => ?_,pw,fun x mx => ?_,
        fun v mv x mx => ?_⟩,by simp [len,List.length_zip]⟩
      · obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mv
        exact (hS p mp).1
      · rcases List.mem_append.mp mx with mx | mx
        · rcases List.mem_append.mp mx with mx | mx
          · exact ⟨(hrs x mx).1.1,(hrs x mx).1.2.grow qq2.size⟩
          · have h := oldOthers x (List.mem_append_left _ (List.mem_of_mem_drop mx))
            exact ⟨h.1,h.2.grow q12.size⟩
        · obtain ⟨l,ml,mxl⟩ := List.mem_flatten.mp mx
          obtain ⟨p,mp,rfl⟩ := List.mem_map.mp ml
          exact (hS p mp).2 x mxl
      · rcases List.mem_append.mp mx with mx | mx
        · exact sh v mv x (List.mem_append_right _ mx)
        · exact sh v mv x (List.mem_append_left _ mx)

end VerifierCircuit.Proof.Pins
