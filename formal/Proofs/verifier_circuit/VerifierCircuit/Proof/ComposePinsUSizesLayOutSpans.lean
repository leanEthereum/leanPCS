module

public import VerifierCircuit.Proof.ComposePinsUSizesLayOutStart
import LeanPcs.Field
import Batteries.Control.Lemmas

/-! # The spans and the steps of the layout

The span of a group is the constant power of `x` of the group or a new gate output, and the spans lie apart. A block
after the first of its group is the product of the block before it and the step of its kappa. So it is a constant
other than 0, the step itself, or a new gate output.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

attribute [local instance] lexOrd

/-- Cells below a builder lie below each larger builder. -/
theorem Marked.bound_grow {s t : Builder} {v : Val} (h : Marked Bound s v) (le : s.parent.size ≤ t.parent.size) :
    Marked Bound t v :=
  fun x hx i => Nat.lt_of_lt_of_le (h x hx i) le

/-- Cells below the size of `u` lie apart from cells of word 0 and of words from that size on. -/
theorem Apart.of_new {u : Builder} {v v' : Val} (h : Marked Bound u v) (h' : NewVal u.parent.size v') :
    Apart v v' := by
  intro x y hx hy w wx wy
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp wx
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp wy
  have lt := h x hx ⟨i,by simpa using hi⟩
  rcases h' y hy ⟨j,by simpa using hj⟩ with z | ge
  · simp only [Vector.getElem_toList] at e ⊢
    simp only [Fin.getElem_fin] at z
    rw [← e,z]
  · simp only [Vector.getElem_toList] at e ⊢
    simp only [Fin.getElem_fin] at ge lt
    rw [e] at ge
    word_omega

/-- Apartness is symmetric. -/
theorem Apart.symm {v v' : Val} (h : Apart v v') : Apart v' v :=
  fun x y hx hy w wx wy => h y x hy hx w wy wx

/-- A block after the first of its group is a constant other than 0, a value with cells below `s`, or a new gate output
since `n`. -/
def Later (s : Builder) (n : Nat) (t : Builder) (v : Val) : Prop :=
  (∃ c, v = .constant c ∧ c ≠ 0) ∨ v.cells ≠ none ∧ Marked Bound s v ∨ GateOut n t v

/-- A later block stays one in a quiet later builder. -/
theorem Later.quiet {s t t' : Builder} {n : Nat} {v : Val} (h : Later s n t v) (q : Quiet t t') : Later s n t' v :=
  h.imp_right fun h => h.imp_right fun g => g.quiet q

/-- A later block is a constant other than 0 or has cells. -/
private theorem Later.factor {s t : Builder} {n : Nat} {v : Val} (h : Later s n t v) :
    (∃ c, v = .constant c ∧ c ≠ 0) ∨ v.cells ≠ none := by
  rcases h with c | ⟨c,_⟩ | ⟨d,hd,_⟩
  · exact .inl c
  · exact .inr c
  · exact .inr (by rw [hd]; exact Option.some_ne_none d)

/-- A product with a step of a kappa is a later block. -/
private theorem mul_step {s u t : Builder} {n : Nat} {pw step r : Val} (run : (pw.mul step).run u = some (r,t))
    (st : PinState u) (hp : (∃ c, pw = .constant c ∧ c ≠ 0) ∨ pw.cells ≠ none)
    (hs : (∃ c, step = .constant c ∧ c ≠ 0 ∧ c ≠ 1) ∨ step.cells ≠ none ∧ Marked Bound s step)
    (hn : n ≤ u.parent.size) : Later s n t r := by
  rcases hp with ⟨c,rfl,c0⟩ | pc
  · rcases mul_none_left run rfl with ⟨sc,rfl,rfl⟩ | ⟨y,hy,hsc⟩
    · rcases hs with ⟨c',rfl,c0',_⟩ | ⟨ne,_⟩
      · exact .inl ⟨_,rfl,mul_ne_zero c0 c0'⟩
      · exact absurd sc ne
    · by_cases c1 : c = 1
      · subst c1
        obtain ⟨rfl,rfl⟩ := scale_one hsc
        rcases hs with ⟨c',rfl,_⟩ | ⟨_,b⟩
        · cases hy
        · refine .inr (.inl ⟨by simp,fun x hx => b x (by rw [hy]; simpa using hx)⟩)
      · exact .inr (.inr ((scale_gate hsc st c0 c1).mono hn))
  · rcases hs with ⟨c',rfl,c0',c1'⟩ | ⟨sc,_⟩
    · exact .inr (.inr ((mul_constant_gate run st pc c0' c1').mono hn))
    · obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp pc
      obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp sc
      exact .inr (.inr ((mul_gate run st hx hy).mono hn))

/-- The steps of a group push its start and then its later blocks, one for each count. -/
theorem steps_ok {s : Builder} {n : Nat} {step start : Val}
    (hs : (∃ c, step = .constant c ∧ c ≠ 0 ∧ c ≠ 1) ∨ step.cells ≠ none ∧ Marked Bound s step)
    (hst : (∃ c, start = .constant c ∧ c ≠ 0) ∨ start.cells ≠ none) (count : Nat) {old : List Word} {s₀ u : Builder}
    {O : Order} {powers : Array Val} (hn : n ≤ u.parent.size) :
    SSteps old s₀ u O (forIn [:count] (powers,start) fun _ (q : Array Val × Val) => (do
        let next ← liftM (q.2.mul step)
        pure (ForInStep.yield (q.1.push q.2,next)) : StateT Order Build (ForInStep (Array Val × Val))))
      fun t q O' => O' = O ∧ Quiet u t ∧ ∃ L, q.1.toList = powers.toList ++ L ∧ L.length = count ∧
        (L = [] ∨ ∃ L', L = start :: L' ∧ ∀ w ∈ L', Later s n t w) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have len : (List.range' [:count].start [:count].size [:count].step).length = count := by simp
  refine BSteps.mono (SSteps.count (R := fun i t (q : Array Val × Val) O' => O' = O ∧ Quiet u t ∧
      ∃ L, q.1.toList = powers.toList ++ L ∧ L.length = i ∧
        (L = [] ∧ q.2 = start ∨ ∃ L', L = start :: L' ∧ (∀ w ∈ L', Later s n t w) ∧ Later s n t q.2))
    ⟨rfl,Quiet.refl u,[],by simp,rfl,.inl ⟨rfl,rfl⟩⟩ ?_)
    fun t r ⟨e,q',L,hL,hl,h⟩ => ⟨e,q',L,hL,hl.trans len,h.imp And.left fun ⟨L',e',hw,_⟩ => ⟨L',e',hw⟩⟩
  intro i _ u1 ⟨ps,pw⟩ O1 _ ⟨e1,q1,L,hL,hl,hpw⟩
  subst O1
  have factor : (∃ c, pw = .constant c ∧ c ≠ 0) ∨ pw.cells ≠ none := by
    rcases hpw with ⟨_,rfl⟩ | ⟨_,_,_,h⟩
    · exact hst
    · exact h.factor
  refine SSteps.bind (SSteps.quiet (Val.mul_quiet _ _) fun r t run st =>
    mul_step run st factor hs (Nat.le_trans hn q1.size)) fun u2 next O2 _ ⟨e2,q2,hnext⟩ => ?_
  subst O2
  refine SSteps.pure ⟨⟨_,rfl⟩,rfl,q1.trans q2,L ++ [pw],by simp only at hL; simp [hL],by simp [hl],.inr ?_⟩
  rcases hpw with ⟨rfl,rfl⟩ | ⟨L',rfl,hw,hl'⟩
  · exact ⟨[],rfl,by simp,hnext⟩
  · refine ⟨L' ++ [pw],rfl,fun w m => ?_,hnext⟩
    rcases List.mem_append.mp m with m | m
    · exact (hw w m).quiet q2
    · rw [List.mem_singleton.mp m]; exact hl'.quiet q2

/-- The spans of the groups. Each is the constant power of `x` of its group, which is not 1, or a new gate output
since `n`. They lie apart, below the end builder and on word 0 and words from the start size on. -/
theorem spans_ok (T : Std.TreeMap Source Kappa compare) {old : List Word} {s₀ : Builder} (n : Nat) :
    ∀ (groups : List (Source × Nat)) {u : Builder} {O : Order}, OrderOk u O → O.kappas = T →
      n ≤ u.parent.size → (∀ x ∈ groups, 0 < x.2 ∧ x.2 < 2 ^ 64 - 1) →
      SSteps old s₀ u O (groups.mapM fun x => (do
          let k ← liftM T[x.1]?
          liftM (power k.oneHot x.2) : StateT Order Build Val))
        fun t spans O' => O' = O ∧ Quiet u t ∧ List.Forall₂ (fun x v => SpanOk T n t ((x,v),0)) groups spans ∧
          (∀ v ∈ spans, Marked Bound t v ∧ NewVal u.parent.size v) ∧ spans.Pairwise Apart
  | [], u, O, _, _, _, _ => SSteps.pure ⟨rfl,Quiet.refl u,.nil,by simp,.nil⟩
  | x :: rest, u, O, ho, hT, hn, hc => by
    rw [List.mapM_cons]
    have head : SSteps old s₀ u O (do
        let k ← liftM T[x.1]?
        liftM (power k.oneHot x.2) : StateT Order Build Val) fun t v O' => O' = O ∧ Quiet u t ∧
          SpanOk T n t ((x,v),0) ∧ Marked Bound t v ∧ NewVal u.parent.size v := by
      refine SSteps.bind (SSteps.option (R := fun t k p => t = u ∧ p = O ∧ T[x.1]? = some k) fun k e => ⟨rfl,rfl,e⟩)
        fun u1 k O1 _ ⟨e1,eO1,ek⟩ => ?_
      subst u1 O1
      have hk := ho.kappas x.1 k (hT ▸ ek)
      have wt (v : Val) : weight T ((x,v),0) = x.2 * 2 ^ k.oneHot.low := by simp [weight,ek]
      refine SSteps.quiet (by unfold Universal.power; exact OneHot.select_quiet _ _) fun v t run st => ?_
      obtain ⟨q,cls⟩ := power_class run st hk.separate (hc x (by simp)).1 (hc x (by simp)).2
      rcases cls with ⟨_,ev⟩ | g
      · refine ⟨.inl ⟨by rw [wt]; exact ev,by rw [wt]; exact gpow_mul_ne_one _ (hc x (by simp)).1 (hc x (by simp)).2⟩,
          fun y hy => (by rw [ev] at hy; cases hy),fun y hy => (by rw [ev] at hy; cases hy)⟩
      · exact ⟨.inr (g.mono hn),g.bound (q.state st),g.new⟩
    refine SSteps.bind head fun u1 v O1 _ ⟨e1,q1,hv,bv,nv⟩ => ?_
    subst O1
    refine SSteps.bind (spans_ok T n rest (ho.grow q1.size) hT (Nat.le_trans hn q1.size)
      fun y m => hc y (by simp [m])) fun u2 vs O2 _ ⟨e2,q2,hvs,bvs,pvs⟩ => ?_
    subst O2
    refine SSteps.pure ⟨rfl,q1.trans q2,.cons (hv.quiet q2) hvs,fun w m => ?_,
      .cons (fun w m => Apart.of_new bv (bvs w m).2) pvs⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨bv.bound_grow q2.size,nv⟩
    · exact ⟨(bvs w m).1,(bvs w m).2.mono q1.size⟩

/-- What one call of `layOut` from an order of `OrderOk` gives. The call performs no join and keeps the order as
`OrderOk`. The powers of its runs of one kappa have the lengths of the runs of the sources. A run of one block has a
constant power or an alone power on new words. With the total of the least sizes below the order of `x`, the runs
before a run of one block lie apart from it. -/
def LayOutFacts : Prop :=
  ∀ (kappas : List Source) {old : List Word} {s₀ s : Builder} {O : Order}, OrderOk s O →
    kappas.length < 2 ^ 64 - 1 →
    SSteps old s₀ s O (Order.layOut kappas) fun t r O' =>
      Quiet s t ∧ OrderOk t O' ∧ O'.kappas = O.kappas ∧ r.2.low ≤ r.2.value ∧ r.1.length = kappas.length ∧
      (∀ b ∈ r.1, Marked Bound t b.power) ∧
      ∃ Ps : List (List Val), (r.1.splitBy fun a b => a.kappa == b.kappa).map (·.map Block.power) = Ps ∧
        (∀ P ∈ Ps, ∃ run ∈ kappas.splitBy (· == ·), P.length = run.length) ∧
        (∀ v, [v] ∈ Ps → v.cells = none ∨ AloneVal t v ∧ NewVal s.parent.size v) ∧
        (r.2.low < 2 ^ 64 - 1 → Ps.Pairwise fun P P' => P'.length = 1 → ∀ v ∈ P, ∀ v' ∈ P', Apart v v')

end VerifierCircuit.Proof.Pins.Front
