module

public import VerifierCircuit.Proof.ComposePinsWhirULevel
public import VerifierCircuit.Proof.ComposePinsWhirURows
public import VerifierCircuit.Proof.ComposePinsWhirUBranch
public import VerifierCircuit.Proof.ComposePinsWhirUQueries
public import VerifierCircuit.Proof.ComposePinsUSizesOneHot
import Batteries.Control.Lemmas

/-! # The WHIR frame of a universal level

A level of WHIR keeps the pin facts `FoldPins` of the fold state. Its fold rounds, its two branches, its query slots
and the selection of the next root keep the frame of the level. The row values of the Merkle opening are new, and
the residual, the query slots and their coordinates are older than the row values or made from the slots, so the
new inputs of the sums share no word with the values.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open LeanVM.Parameters Spec.VerifierCircuit VerifierCircuit.Proof.Pins.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

section
variable {s t : Builder} {tr : Transcript} {v : Val}

/-- A quiet build step lifted to the walk keeps the transcript and gives allocated values where each run does. -/
theorem WEnds.below {α : Type} {f : Build α} {R : α → Builder → Prop} (q : Quietly f) (st : PinState s)
    (h : ∀ x t, f.run s = some (x,t) → Quiet s t → R x t) :
    WEnds s tr (liftM f) fun x u t => u = tr ∧ Quiet s t ∧ R x t :=
  WEnds.liftE ⟨fun run => ⟨q run st.size,h _ _ run (q run st.size)⟩⟩

/-- A value made from allocated values is allocated. -/
theorem CellsFrom.below' {xs : List Val} (h : CellsFrom s t xs v) (st : PinState t)
    (hx : ∀ x ∈ xs, Below s.parent.size x) (le : s.parent.size ≤ t.parent.size) : Below t.parent.size v :=
  h.below st fun x m => (hx x m).grow le

/-- A quiet build step of two allocated inputs that takes only their cells and new cells gives an allocated value. -/
theorem WEnds.below2 {f : Build Val} {a b : Val} (q : Quietly f) (st : PinState s)
    (h : ∀ v t, f.run s = some (v,t) → CellsFrom s t [a,b] v) (ha : Below s.parent.size a)
    (hb : Below s.parent.size b) : WEnds s tr (liftM f) fun v u t => u = tr ∧ Quiet s t ∧ Below t.parent.size v :=
  WEnds.below q st fun v t run qq => (h v t run).below' (qq.state st) (fun x m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ha
    · rw [List.mem_singleton.mp m]; exact hb) qq.size

end

/-- A level of WHIR keeps the pin facts of the fold state and a transcript without a held challenge. The Merkle
openings have `OpeningsPins`, the fold state has `FoldPins`, the transcript holds no challenge, and the selector of
the fold rounds and the query masks of the level are allocated. Where the selector of the last level is the constant
1, the level has a query slot for each value of the fold state. -/
theorem levelU_frame {merkle : Universal.Whir.Openings} (hm : OpeningsPins merkle) {s : Builder} {tr : Transcript}
    {state : Universal.Whir.FoldState} {pool : merkle.Pool} {ladder : Universal.Whir.Ladder} {level : Nat}
    (inv : FoldPins s state) (g : tr.sponge.ground = none)
    (sel : ∀ l, ladder.levels[level]? = some l → Below s.parent.size l.active ∧ ∀ m ∈ l.queries, Below s.parent.size m)
    (slots : ∀ l, ladder.levels[level]? = some l → l.last = .constant 1 → state.values.length ≤ l.queries.length) :
    WEnds s tr (state.level merkle pool ladder level) fun r u t =>
      FoldPins t r.1 ∧ u.sponge.ground = none ∧ s.parent.size ≤ t.parent.size ∧
        r.1.values.length ≤ state.values.length := by
  unfold Universal.Whir.FoldState.level
  refine WEnds.bind (WEnds.option _) fun top u0 t0 ⟨_,e0,e0'⟩ => ?_
  subst u0 t0
  refine WEnds.bind (WEnds.option _) fun slot u0 t0 ⟨hslot,e0,e0'⟩ => ?_
  subst u0 t0
  refine WEnds.bind (WEnds.option _) fun count u0 t0 ⟨_,e0,e0'⟩ => ?_
  subst u0 t0
  obtain ⟨sa,sq⟩ := sel slot hslot
  have st := inv.state
  refine WEnds.bind (foldRounds_frame st g sa inv.claim) fun acc u1 t1 ⟨q1,g1,hc1⟩ => ?_
  have st1 := q1.state st
  refine WEnds.bind (lastBranch_frame slot (Reach.refl st1) g1) fun p2 u2 t2 ⟨f2,hres,hf2,zf2⟩ => ?_
  refine WEnds.bind (nextBranch_frame slot state.root f2.reach (f2.calm g1) ⟨hf2,zf2⟩)
    fun p3 u3 t3 ⟨f3,⟨hf3,_⟩,_,bv3⟩ => ?_
  refine WEnds.bind (queriesU_frame f3.reach f3.held hf3) fun positions u4 t4 ⟨f4,hq4,len4⟩ => ?_
  rw [ite_bind (level = 0)]
  refine WEnds.bind (P := fun _ u t => u = u4 ∧ Reach [] t1 t ∧ t4.parent.size ≤ t.parent.size) ?_
    fun rowWords u5 t5 ⟨e5,r5,l5⟩ => ?_
  · split
    · exact WEnds.pure ⟨rfl,f4.reach,Nat.le_refl _⟩
    · refine WEnds.liftE ⟨fun {o t} h => ?_⟩
      obtain ⟨r,l,-⟩ := Front.oneHot_steps (old := []) (s₀ := t1) _ _ _ o t h f4.reach
      exact ⟨r,l⟩
  subst u5
  refine WEnds.bind (WEnds.below (eqKernel_quiet _) r5.state fun _ _ _ _ => True.intro) fun eq u6 t6 ⟨e6,q6,_⟩ => ?_
  subst u6
  have g4 : u4.sponge.ground = none := f4.calm (f3.calm (f2.calm g1))
  refine WEnds.bind (switchedSample_calm slot.next (reach_quiet r5 q6) g4) fun lam u7 t70 ⟨f7,_,_,ll⟩ => ?_
  refine WEnds.bind (WEnds.below (by unfold Universal.Whir.levelWeights OneHot.mask; repeat quiet_step)
    f7.reach.state fun _ _ _ _ => True.intro) fun weights u7' t7 ⟨e7,q7,_⟩ => ?_
  subst u7'
  replace f7 := f7.quiet q7
  replace ll := ll.quiet q7
  have l47 : t4.parent.size ≤ t7.parent.size := Nat.le_trans l5 (Nat.le_trans q6.size f7.size)
  refine WEnds.bind (rows_frame hm f7.reach f7.held (fun ws => ?_) fun v m => (hq4 v m).grow l47)
    fun p8 u8 t8 ⟨f8,rv,rp,rl⟩ => ?_
  · dsimp only
    split
    · exact Quietly.bind (Quietly.pure _) fun _ => dot_quiet _ _
    · exact Quietly.bind (Quietly.list _ fun g => by split <;> repeat quiet_step) fun _ => dot_quiet _ _
  have st8 := f8.reach.state
  refine WEnds.bind (WEnds.liftE (coordinates_from st8 fun q m => (hq4 q m).1)) fun normalized u9 t9 ⟨e9,q9,_,hn9⟩ => ?_
  subst u9
  have st9 := q9.state st8
  have l1 : s.parent.size ≤ t1.parent.size := q1.size
  have l17 : t1.parent.size ≤ t7.parent.size :=
    Nat.le_trans f2.size (Nat.le_trans f3.size (Nat.le_trans f4.size l47))
  have l79 : t7.parent.size ≤ t9.parent.size := Nat.le_trans f8.size q9.size
  have oldBelow : ∀ x ∈ state.values ++ state.residual ++ state.normalized.flatten, Below s.parent.size x := by
    intro x mx
    rcases List.mem_append.mp mx with mx | mx
    · rcases List.mem_append.mp mx with mx | mx
      · exact Lone.below (inv.values x mx).2 st
      · exact (inv.others x (List.mem_append_left _ mx)).2
    · exact (inv.others x (List.mem_append_right _ mx)).2
  have v0 : ∀ v ∈ state.values, Below t1.parent.size v :=
    fun v m => (oldBelow v (List.mem_append_left _ (List.mem_append_left _ m))).grow l1
  have posBelow : ∀ q ∈ positions, Below t7.parent.size q :=
    fun q m => (QueryVal.below (hq4 q m) f4.reach.state).grow l47
  have oldLone : ∀ v ∈ state.values, v.offset = 0 ∧ Lone t9 v := fun v m =>
    ⟨(inv.values v m).1,Lone.quiet (lone_reach (Lone.quiet (inv.values v m).2 q1) f8.reach) q9⟩
  have rows : ∀ v ∈ p8.1, v.offset = 0 ∧ Lone t9 v := fun v m => ⟨(rv v m).1,Lone.quiet (rv v m).2.1 q9⟩
  have fresh : ∀ x ∈ p2.1 ++ normalized.flatten, x.offset = 0 ∧ Below t9.parent.size x := by
    intro x mx
    rcases List.mem_append.mp mx with mx | mx
    · exact ⟨(hres x mx).1,(QueryVal.below (hres x mx) f2.reach.state).grow
        (Nat.le_trans f3.size (Nat.le_trans f4.size (Nat.le_trans l47 l79)))⟩
    · obtain ⟨c,mc,mxc⟩ := List.mem_flatten.mp mx
      exact ⟨(hn9 c mc x mxc).2,(hn9 c mc x mxc).1.below' st9 (fun q m => (posBelow q m).grow f8.size) q9.size⟩
  have apartOld : ∀ v ∈ p8.1, ∀ x ∈ state.values ++ state.residual ++ state.normalized.flatten,
      Front.Apart v x := fun v m x mx => Apart.symm (apart_of_lt ((oldBelow x mx).grow (Nat.le_trans l1 l17))
        (rv v m).2.2)
  have apartFresh : ∀ v ∈ state.values ++ p8.1, ∀ x ∈ p2.1 ++ normalized.flatten, Front.Apart v x := by
    intro v mv x mx
    rcases List.mem_append.mp mv with mv | mv <;> rcases List.mem_append.mp mx with mx | mx
    · exact apart_of_lt (v0 v mv) (queryVal_newVal (hres x mx))
    · obtain ⟨c,mc,mxc⟩ := List.mem_flatten.mp mx
      exact Apart.symm (apart_from (hn9 c mc x mxc).1 (fun q m => Apart.symm (apart_of_lt (v0 v mv)
        (queryVal_newVal (hq4 q m)))) ((v0 v mv).grow (Nat.le_trans l17 f8.size)))
    · exact Apart.symm (apart_of_lt ((QueryVal.below (hres x mx) f2.reach.state).grow
        (Nat.le_trans f3.size (Nat.le_trans f4.size l47))) (rv v mv).2.2)
    · obtain ⟨c,mc,mxc⟩ := List.mem_flatten.mp mx
      exact Apart.symm (apart_from (hn9 c mc x mxc).1 (fun q m => apart_of_lt (posBelow q m) (rv v mv).2.2)
        (Lone.below (rv v mv).2.1 st8))
  have slots' : slot.last = .constant 1 → state.values.length ≤ p8.1.length := fun one => by
    rw [rl]; exact Nat.le_trans (slots slot hslot one) len4
  have g8 : u8.sponge.ground = none := f8.calm (f7.calm g4)
  have size : ∀ t, Quiet t9 t → s.parent.size ≤ t.parent.size := fun t q =>
    Nat.le_trans l1 (Nat.le_trans l17 (Nat.le_trans l79 q.size))
  have claim1 : Below t9.parent.size acc.1 := (show Below t1.parent.size acc.1 from hc1).grow (Nat.le_trans l17 l79)
  split
  · have lamBelow : Below t9.parent.size lam := (Lone.below ll f7.reach.state).grow l79
    have val : Below t9.parent.size p3.2.1 := bv3.grow (Nat.le_trans f4.size (Nat.le_trans l47 l79))
    refine WEnds.bind (WEnds.below (powers_quiet _ _) st9 fun xs t run _ => (fun x m => marked_bound.mp
      (Front.powers_marked Front.bound_mark (marked_bound.mpr lamBelow) _ xs t run st9 trivial x m) :
        ∀ x ∈ xs, Below t.parent.size x)) fun ps u10 t10 ⟨e10,q10,hps⟩ => ?_
    subst u10
    refine WEnds.bind (WEnds.mapList _ (fun ws u' t => u' = u8 ∧ Quiet t10 t ∧ ∀ w ∈ ws, Below t.parent.size w)
      ⟨rfl,Quiet.refl _,by simp⟩ fun x mx ws u' t ⟨e',qt,hws⟩ => ?_) fun ws u11 t11 ⟨e11,q11,hws⟩ => ?_
    · subst u'
      obtain ⟨m1,m2⟩ := List.of_mem_zip mx
      have stt := qt.state (q10.state st9)
      refine (WEnds.below2 (Val.mul_quiet _ _) stt (fun _ _ h => mul_from h stt) (Below.grow (hps _ m1) qt.size)
        ((sq _ m2).grow (size t (q10.trans qt)))).imp fun w u t' ⟨e,q,hw⟩ => ⟨e,qt.trans q,fun w' m => ?_⟩
      rcases List.mem_append.mp m with m | m
      · exact (hws w' m).grow q.size
      · rw [List.mem_singleton.mp m]; exact hw
    subst u11
    have q911 := q10.trans q11
    have st11 := q911.state st9
    refine WEnds.bind (WEnds.below (dot_quiet _ _) st11 fun d t run _ => (marked_bound.mp
      (Front.dot_marked Front.bound_mark (fun w m => marked_bound.mpr (hws w m)) (fun v m => marked_bound.mpr
        ((Lone.below (rows v m).2 st9).grow q911.size)) d t run st11 trivial) : Below t.parent.size d))
      fun d u12 t12 ⟨e12,q12,hd⟩ => ?_
    subst u12
    have q912 := q911.trans q12
    have st12 := q912.state st9
    refine WEnds.bind (WEnds.below2 (Val.mul_quiet _ _) st12 (fun _ _ h => mul_from h st12)
      (lamBelow.grow q912.size) hd) fun a u13 t13 ⟨e13,q13,ha⟩ => ?_
    subst u13
    have q913 := q912.trans q13
    have st13 := q913.state st9
    refine WEnds.bind (WEnds.below2 (Val.add_quiet _ _) st13 (fun _ _ h => (add_from h st13).1)
      (val.grow q913.size) ha) fun b u14 t14 ⟨e14,q14,hb⟩ => ?_
    subst u14
    have q914 := q913.trans q14
    have st14 := q914.state st9
    refine WEnds.bind (WEnds.below2 (Val.mul_quiet _ _) st14 (fun _ _ h => mul_from h st14)
      (lamBelow.grow q914.size) hb) fun c u15 t15 ⟨e15,q15,hc⟩ => ?_
    subst u15
    have q915 := q914.trans q15
    have st15 := q915.state st9
    refine WEnds.bind (WEnds.below2 (Val.add_quiet _ _) st15 (fun _ _ h => (add_from h st15).1)
      (claim1.grow q915.size) hc) fun c' u16 t16 ⟨e16,q16,hc'⟩ => ?_
    subst u16
    have Q := q915.trans q16
    exact (tailU_frame (Q.state st9) hc' (fun v m => ⟨(oldLone v m).1,Lone.quiet (oldLone v m).2 Q⟩) inv.apart
      (fun x m => ⟨(inv.others x m).1,(inv.others x m).2.grow (size _ Q)⟩) inv.shared
      (fun v m => ⟨(rows v m).1,Lone.quiet (rows v m).2 Q⟩) rp (fun x m => ⟨(fresh x m).1,(fresh x m).2.grow Q.size⟩)
      apartOld apartFresh slots').imp fun _ _ t ⟨e,q,fp,len⟩ => ⟨fp,e ▸ g8,size t (Q.trans q),len⟩
  · exact (tailU_frame st9 claim1 oldLone inv.apart (fun x m => ⟨(inv.others x m).1,(inv.others x m).2.grow
      (Nat.le_trans l1 (Nat.le_trans l17 l79))⟩) inv.shared rows rp fresh apartOld apartFresh slots').imp
      fun _ _ t ⟨e,q,fp,len⟩ => ⟨fp,e ▸ g8,size t q,len⟩

end VerifierCircuit.Proof.Pins
