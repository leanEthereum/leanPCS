module

public import VerifierCircuit.Count.ZeroPinsSteps
public import VerifierCircuit.Proof.AsmUBase
public import VerifierCircuit.Proof.FinishWhirUProductRecorded
public import VerifierCircuit.Proof.ComposePinsUWalk
import Batteries.Control.Lemmas

/-! # The class of word 0 through the bus and table checks

The first product gives the GKR evaluation three fresh limbs. The share and table checks join only
alone words and word 0, including when the table sumcheck has no rounds.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal Proof Proof.Pins Proof.Pins.Front
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

section
variable {s t : Builder} {a b : Val}

private theorem joinAll_avoid {pairs : List (Word × Word)}
    (run : (Pins.joinAll pairs).run s = some ((),t)) :
    t.constants = s.constants ∧ ∀ w,
      (∀ p ∈ pairs, root s.parent w ≠ root s.parent p.1 ∧ root s.parent w ≠ root s.parent p.2) →
      root t.parent w = root s.parent w := by
  induction pairs generalizing s with
  | nil => cases run; exact ⟨rfl,fun _ _ => rfl⟩
  | cons p rest ih =>
    obtain ⟨x,y⟩ := p
    let a := root s.parent x
    let b := root s.parent y
    let u : Builder := {s with parent := s.parent.set! (max a b) (min a b)}
    have he : (join x y).run s = some ((),u) := rfl
    have tail : (Pins.joinAll rest).run u = some ((),t) := by
      simpa [Pins.joinAll,List.forIn_cons,bind_assoc,he] using run
    obtain ⟨cs,step⟩ := ih tail
    refine ⟨cs,fun w avoid => ?_⟩
    have h := avoid (x,y) List.mem_cons_self
    dsimp only at h
    have fixed : root u.parent w = root s.parent w := by rw [root_join he]; split <;> word_omega
    have next (i : Word) (hi : root s.parent w ≠ root s.parent i) : root u.parent w ≠ root u.parent i := by
      rw [fixed,root_join he]; split <;> word_omega
    exact (step w fun p m => ⟨next _ (avoid p (List.mem_cons_of_mem _ m)).1,
      next _ (avoid p (List.mem_cons_of_mem _ m)).2⟩).trans fixed

private theorem join_alone {x y : Ext} (run : (Pins.joinAll (x.toList.zip y.toList)).run s = some ((),t))
    (z : ZeroPins s) (hx : AloneCells s x) (hy : AloneCells s y) : ZeroPins t := by
  intro k w hit hw
  by_contra nz
  obtain ⟨cs,fixed⟩ := joinAll_avoid run
  rw [cs] at hit
  have avoid {d : Ext} (hd : AloneCells s d) (i : Word) (m : i ∈ d.toList) : root s.parent w ≠ root s.parent i := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp m
    simp only [Vector.length_toList] at hj
    simp only [Vector.getElem_toList]
    rcases hd ⟨j,hj⟩ with e | ⟨al,-⟩
    · change d[j] = 0 at e
      rw [e,root_zero_word]; exact fun e => nz (z k w hit e)
    · exact al.plain k w hit
  have eq := fixed w fun p m =>
    ⟨avoid hx _ (List.of_mem_zip m).1,avoid hy _ (List.of_mem_zip m).2⟩
  exact nz (z k w hit (eq.symm.trans hw))

private def LoneZero (s : Builder) (v : Val) : Prop := v.offset = 0 ∧ Marked AloneCells s v

private theorem LoneZero.quiet (h : LoneZero s a) (q : Quiet s t) : LoneZero t a :=
  ⟨h.1,h.2.quiet alone_mark q⟩

private theorem LoneZero.check (ha : LoneZero s a) (hb : LoneZero s b)
    (run : (a.assertEq b).run s = some ((),t)) (st : PinState s) (z : ZeroPins s) : PinState t ∧ ZeroPins t := by
  have cancel : a.offset + b.offset = 0 := by rw [ha.1,hb.1,add_zero]
  have safe : AssertSafe s a b := by
    cases e : a.cells with
    | none => exact .inr (.inr (.inr ⟨.inl e,cancel⟩))
    | some x => exact .inl ⟨x,e,(ha.2 x e).fresh st⟩
  refine ⟨assertEq_safe run st safe,?_⟩
  have zero {x : Ext} (al : AloneCells s x) (i : Fin 3) :
      x[i] < s.parent.size ∧ (root s.parent x[i] = 0 → (words (a.offset + b.offset))[i] = 0) ∧
        ((words (a.offset + b.offset))[i] = 0 → Apart s x i) := by
    refine ⟨(al.fresh st i).1,fun _ => ?_,fun _ => (al.fresh st i).2⟩
    rw [cancel,show words (0 : E) = #v[0,0,0] by decide]
    match i with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
  cases hx : a.cells <;> cases hy : b.cells
  · exact z.assertEq run st (by simp [ZeroSafe,hx,hy])
  · exact z.assertEq run st (by simp only [ZeroSafe,hx,hy]; exact zero (hb.2 _ hy))
  · exact z.assertEq run st (by simp only [ZeroSafe,hx,hy]; exact zero (ha.2 _ hx))
  · simp only [Val.assertEq,hx,hy,cancel,Val.limbs,↓reduceIte,pure_bind] at run
    exact join_alone run z (ha.2 _ hx) (hb.2 _ hy)

private theorem LoneZero.scaler (h : LoneZero s a) : Scaler AloneCells s a := ⟨fun _ => h.1,h.2⟩

private theorem LoneZero.add (ha : LoneZero s a) (hb : LoneZero s b) :
    Ends (fun _ => True) s (a.add b) LoneZero :=
  fun _ _ run st o => ⟨(add_zero_offsets a b ha.1 hb.1).run run,add_marked alone_mark run st o ha.2 hb.2⟩

private theorem LoneZero.mul (h : LoneZero s a ∨ LoneZero s b) :
    Ends (fun _ => True) s (a.mul b) LoneZero := by
  intro v t run st o
  refine ⟨(Proof.mul_offset_zero a b (h.imp And.left And.left)).run run,?_⟩
  exact h.elim (fun ha => mul_scaled alone_mark run st o ha.scaler)
    (fun hb => mul_scaled_right alone_mark run st o hb.scaler)

private theorem LoneZero.dot {xs ys : List Val}
    (h : (∀ x ∈ xs, LoneZero s x) ∨ (∀ y ∈ ys, LoneZero s y)) :
    Ends (fun _ => True) s (Spec.VerifierCircuit.dot xs ys) LoneZero := by
  unfold Spec.VerifierCircuit.dot
  refine Ends.bind alone_mark (Quietly.guard _) (Ends.guard _) fun u _ q _ => ?_
  refine Ends.fold alone_mark (fun _ _ => by repeat quiet_step) ⟨rfl,Marked.constant 0⟩
    fun u1 acc ⟨x,y⟩ m q1 ha => ?_
  refine Ends.bind alone_mark (Val.mul_quiet _ _) (LoneZero.mul ?_) fun _ _ q2 hp => (ha.quiet q2).add hp
  exact h.imp (fun hx => (hx x (List.of_mem_zip m).1).quiet (q.trans q1))
    (fun hy => (hy y (List.of_mem_zip m).2).quiet (q.trans q1))

private theorem LoneZero.mux {sel : Val} (ha : LoneZero s a) (hb : LoneZero s b) :
    Ends (fun _ => True) s (Mux.mux a sel b) LoneZero := by
  intro v t run st _
  obtain ⟨fromCells,z,q⟩ := Pins.mux_from (sel := sel) (on := a) (off := b) run st ha.1 hb.1
  refine ⟨z,fun x hx => ?_⟩
  rcases fromCells with e | ⟨w,m,eq⟩ | ⟨⟨y,e,al⟩,-⟩
  · rw [e] at hx; cases hx
  · have h : LoneZero s w := by
      rcases List.mem_cons.mp m with rfl | m
      · exact ha
      · rw [List.mem_singleton.mp m]; exact hb
    exact (h.quiet q).2 x (eq.symm.trans hx)
  · rw [e] at hx; cases hx; exact al

end

section
variable {s : Builder} {tr : Transcript} {claim : Val} {count : Nat}

private theorem LoneZero.switched {sels : List Val} (hc : LoneZero s claim) :
    WEnds (fun _ => True) s tr (switchedSumcheck claim count (sels.map (·, none)))
      fun t p => LoneZero t p.2 := by
  unfold switchedSumcheck
  refine WEnds.bind alone_mark (by repeat quiet_step)
    (WEnds.loop alone_mark (R := fun t (p : Val × Array Val) => LoneZero t p.1)
      (fun _ _ => by repeat quiet_step) hc fun u tr1 r ⟨cl,pt⟩ m q h => ?_) fun _ _ _ _ h => WEnds.pure h
  obtain ⟨sel,_,rfl⟩ := List.mem_map.mp m
  refine WEnds.bind alone_mark (by repeat quiet_step) (R := fun t (p : Val × Val) => LoneZero t p.2)
    (WEnds.switched alone_mark (by repeat quiet_step) (fun q h => h.quiet q) h (fun tr' _ => ?_)
      fun u' ⟨a,b⟩ qu hb => ?_) fun _ _ _ _ h => WEnds.pure h
  · refine WEnds.bind alone_mark (Transcript.sumcheckRoundPoly_quiet _ _ _)
      (R := fun t cs => Marks AloneCells t cs ∧ ZeroOffsets cs) (fun _ _ _ r st _ g => by
        obtain ⟨g',m⟩ := roundPoly_marked alone_mark h.2 (fun _ e => by cases e) _ _ _ r st trivial g
        exact ⟨g',m,(roundOffsets _ _ h.1 _).run r⟩) fun u1 tr2 cs q1 ⟨hm,hz⟩ => ?_
    refine WEnds.bind alone_mark Transcript.sample_quiet (sample_scaler alone_mark) fun u2 tr3 x q2 hx => ?_
    refine WEnds.bind alone_mark (by repeat quiet_step) (WEnds.lift (Ends.and
      (polyEval_marked alone_mark (hm.quiet alone_mark q2) hx.2)
      (R' := fun _ v => v.offset = 0) fun _ _ r _ _ => (polyEval_zero_offsets _ _ hz).run r))
      fun _ _ _ _ h => WEnds.pure ⟨h.2,h.1⟩
  · exact Ends.mono (Mux.prod_ends alone_mark (fun _ _ => trivial) (fun _ _ => Mux.val_quiet _ _ _)
      (fun _ _ => Mux.val_quiet _ _ _) Ends.any fun u'' q' =>
        (hb.quiet q').mux (h.quiet (qu.trans q'))) fun _ _ h => h.2

private theorem LoneZero.constraints (tb : LeanVM.Protocol.Verifier.Table) {xs : List Val}
    (h : ∀ x ∈ xs, LoneZero s x) :
    Ends (fun _ => True) s (Spec.VerifierCircuit.constraints tb xs) fun t cs => ∀ x ∈ cs, LoneZero t x := by
  have get (i : Nat) : LoneZero s xs[i]! := by
    by_cases hi : i < xs.length
    · rw [getElem!_pos xs i hi]; exact h _ (List.getElem_mem hi)
    · rw [getElem!_neg xs i hi]; exact ⟨rfl,Marked.none rfl⟩
  unfold Spec.VerifierCircuit.constraints
  split
  · exact Ends.pure fun _ m => absurd m List.not_mem_nil
  dsimp only
  refine Ends.bind alone_mark (Val.mul_quiet _ _) (LoneZero.mul (.inl (get _))) fun u p q hp => ?_
  refine Ends.bind alone_mark (Val.add_quiet _ _) (((get _).quiet q).add hp) fun u1 a q1 ha => ?_
  refine Ends.bind alone_mark (Val.add_quiet _ _) Ends.any fun u2 b q2 _ => ?_
  refine Ends.bind alone_mark (Val.mul_quiet _ _) (LoneZero.mul (.inl ((get _).quiet ((q.trans q1).trans q2))))
    fun u3 c q3 hc => Ends.pure ?_
  exact List.forall_mem_cons.mpr ⟨ha.quiet (q2.trans q3),by simpa using hc⟩

private theorem LoneZero.powers {base : Val} (hb : LoneZero s base) (n : Nat) :
    Ends (fun _ => True) s (Spec.VerifierCircuit.powers base n) fun t xs => ∀ v ∈ xs.drop 1, LoneZero t v := by
  unfold Spec.VerifierCircuit.powers
  refine Ends.bind alone_mark (by repeat quiet_step) (Ends.range alone_mark
    (R := fun t (p : Val × Array Val) => ∀ v ∈ (p.2.toList ++ [p.1]).drop 1, LoneZero t v) [:n]
    (fun _ _ => by repeat quiet_step) (by simp)
    fun u _ ⟨acc,xs⟩ q h => ?_) fun _ _ _ h => Ends.pure fun v m => h v ?_
  · refine Ends.bind alone_mark (Val.mul_quiet _ _) (LoneZero.mul (.inr (hb.quiet q)))
      fun t p q' hp => Ends.pure ?_
    simp only [ForInStep.value,Array.toList_push,List.drop_append_of_le_length
      (show 1 ≤ (xs.toList ++ [acc]).length by simp)]
    exact List.forall_mem_append.mpr ⟨fun v m => (h v m).quiet q',by simpa using hp⟩
  · rw [List.drop_append]
    exact List.mem_append_left _ m

end

section
variable {α β : Type} {old : List Word} {s₀ s : Builder} {tr : Transcript}

private theorem ZKeeps.calmQ {f : Walk α} {g : α → Walk β} (h : Calm f)
    (k : ∀ u tr' x, Quiet s u → ZKeeps old s₀ u tr' (g x)) : ZKeeps old s₀ s tr (f >>= g) :=
  ZKeeps.bind (Steps.calm h) (ZKeeps.calm h) fun u tr' x _ => k u tr' x

private theorem ZKeeps.mark {f : Walk α} {g : α → Walk β} {R : Builder → α → Prop}
    (q : WalkQuietly f) (h : WEnds (fun _ => True) s tr f R)
    (k : ∀ u tr' x, Quiet s u → R u x → ZKeeps old s₀ u tr' (g x)) : ZKeeps old s₀ s tr (f >>= g) :=
  ZKeeps.bind (Steps.markQ q (fun _ _ => trivial) h) (ZKeeps.quiet q) fun u tr' x _ h => k u tr' x h.1 h.2

private theorem ZKeeps.test {a b : Val} {g : Walk β}
    (h : ∀ {t}, (a.assertEq b).run s = some ((),t) → PinState s → ZeroPins s → PinState t ∧ ZeroPins t)
    (q : WalkQuietly g) : ZKeeps old s₀ s tr (do liftM (a.assertEq b); g) := by
  intro x tr' t run r _ z
  obtain ⟨_,tr1,u,h1,h2⟩ := walk_bind run
  obtain ⟨st,z'⟩ := h (lift_run h1).1 r.state z
  exact z'.quiet st (q tr1 h2 st.size)

private theorem table_zero (tables : List LeanVM.Protocol.Verifier.Table) (counts : Counts) (forms : Array (Array
                                                                                                             SymForm))
    (fp point : List Val) (target : Val) (hf : ∀ x ∈ fp, LoneZero s x) (ht : LoneZero s target) :
    ZKeeps old s₀ s tr (Universal.tableSumcheck tables counts forms fp point target) := by
  unfold Universal.tableSumcheck
  refine ZKeeps.calmQ (Calm.lift (Quietly.list _ fun _ => OneHot.mask_quiet _)) fun u1 tr1 below q1 => ?_
  refine ZKeeps.calmQ (Calm.lift (Quietly.list _ fun _ => by dsimp only; split <;> repeat quiet_step))
    fun u2 tr2 active q2 => ?_
  refine ZKeeps.mark (switchedSumcheck_quiet _ _ _) (ht.quiet (q1.trans q2)).switched
    fun u3 tr3 ⟨challenges,claim⟩ q3 hc => ?_
  refine ZKeeps.calmQ (by repeat calm_step) fun u4 tr4 weights q4 => ?_
  refine ZKeeps.mark (WalkQuietly.list _ fun _ => by repeat quiet_step)
    (WEnds.list alone_mark (R := fun t (r : TableEvaluations) => ∀ v ∈ r.2, LoneZero t v)
      (fun q h v m => (h v m).quiet q) (fun _ => by repeat quiet_step) fun u tr' ⟨tb,mask⟩ m q => ?_)
    fun u5 tr5 rows q5 hr => ?_
  · refine WEnds.bind alone_mark (WalkQuietly.lift (Bus.masked_quiet _ _)) (WEnds.lift Ends.any)
      fun _ _ _ _ _ => ?_
    refine WEnds.bind alone_mark (Transcript.nextScalars_quiet _)
      (R := fun t xs => ∀ x ∈ xs, LoneZero t x) (fun _ _ _ run st o g => ?_) fun _ _ _ _ h => WEnds.pure h
    obtain ⟨g',ha⟩ := nextScalars_marked alone_mark _ _ _ _ run st o g
    exact ⟨g',fun v m => ⟨(scalars_offsets _).run run v m,ha v m⟩⟩
  have q05 := (((q1.trans q2).trans q3).trans q4).trans q5
  refine ZKeeps.mark (WalkQuietly.loop _ _ fun _ _ => by repeat quiet_step)
    (WEnds.loop alone_mark (R := fun t (p : Val × Nat) => LoneZero t p.1)
      (fun _ _ => by repeat quiet_step) ⟨rfl,Marked.constant 0⟩
      fun u tr' ⟨⟨tb,pt,xs⟩,i⟩ ⟨term,cur⟩ m q hterm => ?_) fun u6 tr6 ⟨term,cur⟩ q6 hterm => ?_
  · have hxs := hr _ (List.of_mem_zip (List.fst_mem_of_mem_zipIdx m)).2
    refine WEnds.bind alone_mark (by repeat quiet_step)
      (WEnds.lift (LoneZero.constraints tb fun x mx => (hxs x mx).quiet q)) fun _ _ cs q7 hcs => ?_
    refine WEnds.bind alone_mark (by repeat quiet_step) (WEnds.lift (LoneZero.dot (.inr hcs)))
      fun _ _ sm q8 hs => ?_
    refine WEnds.bind alone_mark (by repeat quiet_step) (WEnds.lift Ends.any) fun _ _ vs q9 _ => ?_
    have q09 := (((q05.trans q).trans q7).trans q8).trans q9
    refine WEnds.bind alone_mark (by repeat quiet_step)
      (WEnds.lift (LoneZero.dot (.inl fun v mv => (hf v mv).quiet q09))) fun _ _ d q10 hd => ?_
    refine WEnds.bind alone_mark (by repeat quiet_step) (WEnds.lift ((hs.quiet (q9.trans q10)).add hd))
      fun _ _ a q11 ha => ?_
    refine WEnds.bind alone_mark (by repeat quiet_step) (WEnds.lift (LoneZero.mul (.inr ha)))
      fun _ _ b q12 hb => ?_
    have q712 := ((((q7.trans q8).trans q9).trans q10).trans q11).trans q12
    exact WEnds.bind alone_mark (by repeat quiet_step) (WEnds.lift ((hterm.quiet q712).add hb))
      fun _ _ _ _ h => WEnds.pure h
  · exact ZKeeps.test (hterm.check (hc.quiet ((q4.trans q5).trans q6))) (WalkQuietly.pure _)

end

section
variable {s t : Builder} {tr : Transcript}

private def ThreeWords (v : Val) : Prop :=
  ∃ x, v = Val.fromLimbs x ∧ ∀ i : Fin 3, x[i] ≠ 0

private theorem padded_words (v : Val) (n : Nat) :
    WEnds (fun _ => True) s tr (do
      let x ← liftM v.value
      (List.range n).mapM fun k => Transcript.nextScalarOr (if k = 0 then x else 1))
      fun _ xs => xs.length = n ∧ ∀ x ∈ xs, ThreeWords x := by
  refine WEnds.bind alone_mark (WalkQuietly.lift (Val.value_quiet _)) (WEnds.lift Ends.any) fun u tr' x _ _ => ?_
  intro xs tr'' t run st o g
  obtain ⟨g',h⟩ := WEnds.list alone_mark (R := fun _ y => ThreeWords y) (fun _ h => h)
    (fun _ => Transcript.nextScalarOr_quiet _) (fun _ _ _ _ _ y t1 s1 r st1 _ g1 => by
      obtain ⟨rfl,-,-,-,e⟩ := nextScalarOr_run r st1
      refine ⟨e.trans g1,_,rfl,fun i => ?_⟩
      rw [trip_get]
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt st1.base) (Nat.le_add_right _ _)))
      _ _ _ run st o g
  exact ⟨g',by simpa using walk_mapM_length run,h⟩

private theorem product_three {xs : List Val} {p : Val} (run : (product xs).run s = some (p,t))
    (st : PinState s) (h : ∀ v ∈ xs, ThreeWords v) (cells : p.cells ≠ none) : ThreeWords p := by
  unfold product at run
  refine (Ends.fold alone_mark (R := fun _ v => v = Val.constant 1 ∨ ThreeWords v)
    (fun _ _ => Val.mul_quiet _ _) (.inl rfl) (fun u a b m q ha => ?_) _ _ run st trivial).resolve_left ?_
  · obtain ⟨y,rfl,hy⟩ := h b m
    intro v t hm stu _
    right
    rcases ha with rfl | ⟨x,rfl,hx⟩
    · obtain ⟨rfl,_⟩ := scale_one (x := y) (k := 0) hm
      exact ⟨y,rfl,hy⟩
    · simp only [Val.mul,Val.fromLimbs,Val.limbs,zero_ne_one,decide_false,decide_true,Bool.and_false,
        Bool.false_and,Bool.false_eq_true,↓reduceIte,pure_bind] at hm
      obtain ⟨d,u',hd,e⟩ := build_bind hm
      cases e
      have ext : inK x = false := by simp [inK,show x[1] ≠ 0 from hx 1]
      exact ⟨d,rfl,gate_ext hd ext (stu.size ▸ Nat.zero_lt_of_lt stu.base)⟩
  · rintro rfl; exact cells rfl

private theorem poly_plain {c r v : Val} {rest : List Val} (run : (polyEval (c :: rest) r).run s = some (v,t))
    (st : PinState s) (h : ThreeWords c) (al : AloneVal t v) : ∃ x, v.cells = some x ∧ PlainCells t x := by
  obtain ⟨x,rfl,hx⟩ := h
  obtain ⟨y,hy,ay⟩ := al
  refine ⟨y,hy,PlainCells.of_alone ay ?_⟩
  rw [polyEval_cons] at run
  obtain ⟨a,u,ha,run⟩ := build_bind run
  obtain ⟨m,w,hm,hv⟩ := build_bind run
  cases e : m.cells with
  | none =>
    obtain ⟨rfl,-⟩ := add_none_left hv e
    cases hy; exact hx
  | some z =>
    rcases Front.add_run hv e (rfl : (Val.fromLimbs x).cells = some x) with ⟨_,hn,-⟩ | ⟨-,d,hd,he⟩
    · rw [hy] at hn; cases hn
    rw [hy] at he; cases he
    have q := polyEval_quiet _ _ ha st.size
    have stw := (q.trans (Val.mul_quiet _ _ hm (q.values st.size))).state st
    have ext : inK x = false := by simp [inK,show x[1] ≠ 0 from hx 1]
    simp only [gate,StateT.run_bind,StateT.run_get,pure_bind,ext,Bool.and_false,Bool.false_eq_true,↓reduceIte] at hd
    obtain ⟨⟨out,u'⟩,free,rest⟩ := Option.bind_eq_some_iff.mp hd
    simp at rest
    obtain ⟨rfl,rfl⟩ := rest
    intro i
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (stw.size ▸ Nat.zero_lt_of_lt stw.base)
      (free_vector_range free _ (by simp)).1)

end

section
variable {old : List Word} {s₀ s : Builder} {tr : Transcript}

private theorem children_zero {values : List Val} {claim combiner : Val} {step : Nat} (ne : values ≠ [])
    (pos : 0 < step) (hr : Marked Bound s combiner) :
    ZKeeps old s₀ s tr (Universal.children values claim combiner step) := by
  unfold Universal.children
  have two : 2 ≤ 2 ^ step := Nat.pow_le_pow_right (by decide : 2 > 0) pos
  refine ZKeeps.mark (by repeat quiet_step) (R := fun _ cs => cs ≠ [] ∧
    ∀ xs ∈ cs, 2 ≤ xs.length ∧ ∀ x ∈ xs, ThreeWords x) ?_ fun u1 tr1 cs q1 ⟨ne1,hcs⟩ => ?_
  · intro cs tr' t run st o g
    have len := walk_mapM_length run
    obtain ⟨g',h⟩ := WEnds.list alone_mark (R := fun _ (xs : List Val) => xs.length = 2 ^ step ∧ ∀ x ∈ xs, ThreeWords x)
      (fun _ h => h) (fun _ => by repeat quiet_step) (fun _ _ v _ _ => padded_words v _) _ _ _ run st o g
    exact ⟨g',fun e => ne (List.length_eq_zero_iff.mp (by rw [← len,e]; rfl)),
      fun xs m => ⟨(h xs m).1 ▸ two,(h xs m).2⟩⟩
  intro y tr' t run r g z
  obtain ⟨ps,tr2,u2,hp2,k2⟩ := walk_bind run
  obtain ⟨h2,rfl⟩ := lift_run hp2
  have q2 := Quietly.list _ (fun _ => product_quiet _) h2 r.state.size
  obtain ⟨-,p,rest,d,rfl,hd,al,nz,lo,hrest⟩ := products_head h2 r.state ne1 fun xs m =>
    ⟨(hcs xs m).1,fun x mx => by obtain ⟨_,rfl,-⟩ := (hcs xs m).2 x mx; simp [Val.fromLimbs]⟩
  have hp : ThreeWords p := by
    obtain ⟨xs,tail,rfl⟩ := List.exists_cons_of_ne_nil ne1
    rw [List.mapM_cons] at h2
    obtain ⟨a,u,ha,h2⟩ := build_bind h2
    obtain ⟨as,u',-,e⟩ := build_bind h2
    cases e
    exact product_three ha r.state (hcs xs List.mem_cons_self).2 (by simp [hd])
  obtain ⟨rhs,tr3,u3,hp3,k3⟩ := walk_bind k2
  obtain ⟨h3,rfl⟩ := lift_run hp3
  have st2 := q2.state r.state
  have q3 := polyEval_quiet _ _ h3 st2.size
  have fresh := (polyEval_head_fresh h3 st2 hd al nz hrest
    fun x hx i => Nat.ne_of_lt (Nat.lt_of_lt_of_le (hr x hx i) (Nat.le_trans q1.size lo))).1
  refine ZKeeps.test (a := claim) (b := rhs) (fun ha st z => ⟨assertEq_state ha st (.inr (fresh.fresh st)),
    z.assertEq_plain ha st (.inr (poly_plain h3 st2 hp fresh))⟩) (by repeat quiet_step)
    _ _ _ k3 (r.trans (Reach.of_quiet (q2.trans q3) r.state)) g (z.quiet r.state (q2.trans q3))

private theorem layer_zero {values point : List Val} {even : Val} (ne : values ≠ []) :
    ZKeeps old s₀ s tr (Universal.layer even values point) := by
  unfold Universal.layer
  refine ZKeeps.mark Transcript.sample_quiet (sample_scaler bound_mark) fun u1 tr1 combiner q1 hr => ?_
  refine ZKeeps.calmQ (Calm.lift (polyEval_quiet _ _)) fun u2 tr2 claim q2 => ?_
  split
  · have M : Mark (fun _ => True) (fun _ _ => True) :=
      ⟨fun _ _ => trivial,fun _ _ => trivial,fun _ _ _ _ _ => trivial⟩
    refine ZKeeps.mark (switchedSumcheck_quiet _ _ _)
      (switchedSumcheck_marked M (fun _ _ => trivial) fun _ _ => ⟨fun _ _ => trivial,fun _ _ _ _ => trivial⟩)
      fun u3 tr3 ⟨x,c⟩ q3 _ => ?_
    intro p tr' t run r g z
    obtain ⟨⟨vs,y⟩,tr4,u4,h4,e⟩ := walk_bind run
    cases e
    exact children_zero ne (by decide) (hr.2.quiet bound_mark (q2.trans q3)) _ _ _ h4 r g z
  · intro _ _ _ run; simp [StateT.run_failure,Option.failure_eq_none] at run

end

section
variable {α β : Type} {old : List Word} {s₀ s : Builder} {tr : Transcript}

private theorem ZKeeps.loop {R : Builder → α → Prop} {xs : List β} {a : α} {f : β → α → Walk (ForInStep α)}
    (h : R s a) (step : ∀ u tr' x b, x ∈ xs → s.parent.size ≤ u.parent.size → R u b →
      Steps old s₀ u tr' (f x b) (fun t r => R t r.value) ∧ ZKeeps old s₀ u tr' (f x b)) :
    ZKeeps old s₀ s tr (forIn xs a f) := by
  intro x tr' t run r g z
  refine (Steps.loop (R := fun u y => R u y ∧ ZeroPins u) ⟨h,z⟩
    (fun u tr1 a' b m le ⟨hb,zu⟩ => ?_) _ _ _ run r g).2.2.2.2
  obtain ⟨hs,hz⟩ := step u tr1 a' b m le hb
  intro p tr2 v h' ru gu
  obtain ⟨rv,grow,gv,hp⟩ := hs _ _ _ h' ru gu
  exact ⟨rv,grow,gv,hp,hz _ _ _ h' ru gu zu⟩

private theorem ZKeeps.seq {f : Walk α} {g : α → Walk β} {R : Builder → α → Prop}
    (h : Steps old s₀ s tr f R ∧ ZKeeps old s₀ s tr f)
    (k : ∀ u tr' x, s.parent.size ≤ u.parent.size → R u x → ZKeeps old s₀ u tr' (g x)) :
    ZKeeps old s₀ s tr (f >>= g) := ZKeeps.bind h.1 h.2 k

private theorem switch_gkr {sel : Val} {keep : List Val × List Val} {f : Walk (List Val × List Val)}
    (hs : Marked (Fenced old s₀.parent.size) s sel) (hk : GkrState old s₀.parent.size s keep)
    (step : ∀ tr', Steps old s₀ s tr' f (GkrState old s₀.parent.size) ∧ ZKeeps old s₀ s tr' f) :
    Steps old s₀ s tr (Transcript.switched sel keep f) (GkrState old s₀.parent.size) ∧
      ZKeeps old s₀ s tr (Transcript.switched sel keep f) := by
  refine ⟨GkrState.switched hs hk fun tr' _ => (step tr').1,?_⟩
  intro p u t run r g z
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact (step tr).2 _ _ _ run r g z
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact z
  obtain ⟨y,v,c,sp,d,hr,hsp,ho,rfl⟩ := switched_run one zero run
  obtain ⟨tr',v',h,sponge,-,-,-⟩ := readIf_step hr
  obtain ⟨rc,-⟩ := (step tr').1 _ _ _ h r (sponge ▸ g)
  have zc := (step tr').2 _ _ _ h r (sponge ▸ g) z
  have qd := Mux.sponge_quiet _ _ _ hsp rc.state.size
  have q : Quiet d t := Mux.prod_quiet
    (fun _ _ => Mux.list_quiet (fun _ _ => Mux.val_quiet _ _ _) _ _)
    (fun _ _ => Mux.list_quiet (fun _ _ => Mux.val_quiet _ _ _) _ _) _ _ ho (qd.values rc.state.size)
  exact zc.quiet rc.state (qd.trans q)

private theorem gkr_zero {slots : GkrSlots} (he : Marked (Fenced old s₀.parent.size) s slots.even)
    (ha : Marks (Fenced old s₀.parent.size) s slots.active) :
    ZKeeps old s₀ s tr (Universal.verifyGkrGrandProducts slots) := by
  unfold Universal.verifyGkrGrandProducts
  have M := fenced_mark old s₀.parent.size
  refine ZKeeps.bind (Steps.fence Transcript.nextScalar_quiet (nextScalar_marked M)) (ZKeeps.calm Calm.nextScalar)
    fun u1 tr1 shared le1 hsh => ?_
  refine ZKeeps.bind (Steps.fence Transcript.nextScalar_quiet (nextScalar_marked M)) (ZKeeps.calm Calm.nextScalar)
    fun u2 tr2 count le2 hct => ?_
  have hv : Marks (Fenced old s₀.parent.size) u2 [shared,shared,count] :=
    List.forall_mem_cons.mpr ⟨hsh.fenced_grow le2,
      List.forall_mem_cons.mpr ⟨hsh.fenced_grow le2,by simpa using hct⟩⟩
  refine ZKeeps.bind (Steps.fence Transcript.sample_quiet (sample_scaler M)) (ZKeeps.calm Calm.sample)
    fun u3 tr3 combiner le3 hr => ?_
  refine ZKeeps.bind (Steps.lift (BSteps.fence (polyEval_quiet _ _) (polyEval_marked M (hv.fenced_grow le3) hr.2)))
    (ZKeeps.quiet (by repeat quiet_step)) fun u4 tr4 claim le4 hc => ?_
  refine ZKeeps.bind (Steps.lift (BSteps.fence (Val.add_quiet _ _) (Ends.add M (Marked.constant 1)
    (he.fenced_grow (by omega))))) (ZKeeps.quiet (by repeat quiet_step)) fun u5 tr5 odd le5 hodd => ?_
  have child (step : Nat) (pos : 0 < step) {u : Builder} (le : u5.parent.size ≤ u.parent.size) (tr' : Transcript) :
      let f := Universal.children [shared,shared,count] claim combiner step
      Steps old s₀ u tr' f (GkrState old s₀.parent.size) ∧ ZKeeps old s₀ u tr' f := by
    have hru := hr.2.fenced_grow (t := u) (by omega)
    refine ⟨(childrenU_steps (by simp) pos (hc.fenced_grow (by omega)) hru).mono fun _ _ h =>
      ⟨h.1,fun e => by rw [e] at h; simp at h,h.2.2⟩,children_zero (by simp) pos (fun x hx => (hru x hx).2)⟩
  have zeros {u : Builder} : Marks (Fenced old s₀.parent.size) u [.constant 0,.constant 0] :=
    Marks.constants 2 0
  refine ZKeeps.seq (switch_gkr hodd ⟨hv.fenced_grow (by omega),by simp,zeros⟩
    (child 1 (by decide) (Nat.le_refl _))) fun u6 tr6 root le6 hroot => ?_
  refine ZKeeps.seq (switch_gkr (he.fenced_grow (by omega)) hroot (child 2 (by decide) le6))
    fun u7 tr7 ⟨values,point⟩ le7 hp => ?_
  have each (u : Builder) (tr' : Transcript) (a : Val) (p : List Val × List Val) (m : a ∈ slots.active)
      (le : u7.parent.size ≤ u.parent.size) (h : GkrState old s₀.parent.size u p) :=
    switch_gkr (tr := tr') (keep := (p.1,p.2 ++ [.constant 0,.constant 0])) (f := Universal.layer slots.even p.1 p.2)
      ((ha a m).fenced_grow (t := u) (by omega))
      ⟨h.1,h.2.1,fun v mv => (List.mem_append.mp mv).elim (h.2.2 v) (zeros v)⟩
      fun _ => ⟨(layerU_steps h.2.1 (he.fenced_grow (by omega)) h.1 h.2.2).mono fun _ _ h' =>
        ⟨h'.1,fun e => h.2.1 (List.length_eq_zero_iff.mp (h'.2.1 ▸ e ▸ rfl)),h'.2.2⟩,layer_zero h.2.1⟩
  intro y tr' t run r g z
  obtain ⟨final,tr8,u8,h8,e⟩ := walk_bind run
  cases e
  refine ZKeeps.loop (R := GkrState old s₀.parent.size) hp (fun u tr' a p m le h => ?_) _ _ _ h8 r g z
  obtain ⟨hs,hz⟩ := each u tr' a p m le h
  exact ⟨Steps.bind hs fun _ _ ⟨_,_⟩ _ h' => Steps.pure h',
    ZKeeps.bind hs hz fun _ _ ⟨_,_⟩ _ _ => ZKeeps.pure _⟩

end

section
variable {old : List Word} {s₀ s : Builder} {tr : Transcript}

private theorem gkr_count {slots : GkrSlots} {p : Val × List Val × List Val} {tr' : Transcript} {t : Builder}
    (run : ((Universal.verifyGkrGrandProducts slots).run tr).run s = some ((p,tr'),t)) : p.1.cells ≠ none := by
  unfold Universal.verifyGkrGrandProducts at run
  obtain ⟨_,_,_,-,run⟩ := walk_bind run
  obtain ⟨count,_,_,hc,run⟩ := walk_bind run
  iterate 4 obtain ⟨_,_,_,-,run⟩ := walk_bind run
  obtain ⟨⟨_,_⟩,_,_,-,run⟩ := walk_bind run
  obtain ⟨_,_,_,-,e⟩ := walk_bind run
  cases e
  exact Option.isSome_iff_ne_none.mp (nextScalar_wire.run hc).1

private theorem assertNonzero_zero {a : Val} (h : a.cells ≠ none) : ZBKeeps old s₀ s a.assertNonzero := by
  intro _ t run r z
  unfold Val.assertNonzero at run
  obtain ⟨_,_,read,rest⟩ := build_bind run
  cases read
  obtain ⟨inv,u,hi,run⟩ := build_bind rest
  obtain ⟨v,w,hm,ha⟩ := build_bind run
  have q := Val.free_quiet _ hi r.state.size
  have st := q.state r.state
  have qw := q.trans (Val.mul_quiet _ _ hm st.size)
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨⟨y,hy,-⟩,-,off⟩ := free_cells hi r.state
  obtain ⟨d,hd,al,lo,-⟩ := mul_gate hm st hx hy
  refine (z.quiet r.state qw).assertEq ha (qw.state r.state) ?_
  simp only [ZeroSafe,hd,Val.constant]
  exact zeroSafe_alone_constant al (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt st.base) lo))
    (qw.state r.state) (by rw [Front.mul_offset_zero hm st (.inr off)]; decide)

private theorem read_lone : WEnds (fun _ => True) s tr Transcript.nextScalar LoneZero := by
  intro v tr' t run st o g
  obtain ⟨g',hm⟩ := nextScalar_marked alone_mark _ _ _ run st o g
  exact ⟨g',(nextScalar_wire.run run).2,hm⟩

private theorem share_lone {share : Val} (h : LoneZero s share) :
    WEnds (fun _ => True) s tr (sumcheck share 3 (List.replicate LeanVM.Protocol.Verifier.busBits none))
      fun t p => LoneZero t p.2 := by
  intro p tr' t run st o g
  have he : ∀ e ∈ List.replicate LeanVM.Protocol.Verifier.busBits (none : Option Val),
      ∀ v, e = some v → Marked AloneCells s v := by
    intro e m v ev; rw [(List.mem_replicate.mp m).2] at ev; cases ev
  obtain ⟨g',-,hm⟩ := sumcheck_marked alone_mark h.2 he _ _ _ run st o g
  exact ⟨g',(sumcheck_zero_offsets _ _ _ h.1).run run,hm⟩

private theorem bus_zero (l : LeanVM.Protocol.Verifier.Layout) (counts : Counts) (placements : Placements)
    (rows : List (List Val)) (input : Digest) (hd : Marks (Fenced old s₀.parent.size) s counts.stacking.depth.entries) :
    ZKeeps old s₀ s tr (Universal.verifyBusBalance l counts placements rows input) := by
  unfold Universal.verifyBusBalance
  dsimp only
  refine ZKeeps.bind (Steps.calm (Calm.list fun _ => Calm.sample)) (ZKeeps.quiet (Transcript.samples_quiet _))
    fun u1 tr1 weights le1 _ => ?_
  refine ZKeeps.bind (Steps.calm Calm.sample) (ZKeeps.calm Calm.sample) fun u2 tr2 beta le2 _ => ?_
  refine ZKeeps.bind (Steps.lift (BSteps.fence (GkrSlots.new_quiet _)
    (GkrSlots.new_marked (fenced_mark old _) (hd.fenced_grow (Nat.le_trans le1 le2)))))
    (ZKeeps.quiet (by repeat quiet_step)) fun u3 tr3 slots le3 hs => ?_
  refine ZKeeps.bind ((gkrU_steps hs.1 hs.2).with (R' := fun _ p => p.1.cells ≠ none)
    fun _ _ _ run _ _ => gkr_count run) (gkr_zero hs.1 hs.2) fun u4 tr4 ⟨count,point,trees⟩ _ ⟨_,hc⟩ => ?_
  refine ZKeeps.bind (Steps.lift (BSteps.guarded (assertNonzero_guarded count)))
    (ZKeeps.lift (assertNonzero_zero hc)) fun u5 tr5 _ _ _ => ?_
  refine ZKeeps.calm_bind (Calm.lift (OneHot.mask_quiet _)) fun _ _ mask => ?_
  refine ZKeeps.calm_bind (Calm.lift (Bus.masked_quiet _ _)) fun _ _ m => ?_
  refine ZKeeps.calm_bind (Calm.nextScalars _) fun _ _ mem => ?_
  refine ZKeeps.calm_bind Calm.nextScalar fun _ _ mf => ?_
  refine ZKeeps.calm_bind Calm.nextScalar fun _ _ bf => ?_
  refine ZKeeps.calm_bind (Calm.lift (indexMle_quiet _)) fun _ _ mi => ?_
  refine ZKeeps.calm_bind (Calm.lift (indexMle_quiet _)) fun _ _ bi => ?_
  refine ZKeeps.mark Transcript.nextScalar_quiet read_lone fun _ _ share _ h => ?_
  refine ZKeeps.mark (sumcheck_quiet _ _ _) (share_lone h) fun _ _ ⟨slots',target⟩ _ ht => ?_
  refine ZKeeps.mark Transcript.nextScalar_quiet read_lone fun _ _ value q1 hv => ?_
  refine ZKeeps.calmQ (Calm.lift (eqKernel_quiet _)) fun _ _ ek q2 => ?_
  refine ZKeeps.calmQ (Calm.lift (dot_quiet _ _)) fun _ _ d q3 => ?_
  refine ZKeeps.mark (by repeat quiet_step) (WEnds.lift (LoneZero.mul (.inr (hv.quiet (q2.trans q3)))))
    fun _ _ rhs q4 h => ?_
  exact ZKeeps.test ((ht.quiet (((q1.trans q2).trans q3).trans q4)).check h)
    (by repeat (first | quiet_step | exact Placements.busSelectors_quiet _ _ _))

end

/-- Bus balance and table sumcheck preserve the class of word 0 through a continuation that does so
on the fenced point and rows. -/
theorem busTablesU_zero {old : List Word} {s₀ s : Builder} {tr : Transcript} (l : LeanVM.Protocol.Verifier.Layout)
    (counts : Counts) (placements : Placements)
    (rows : List (List Val)) (input : Digest) {β : Type} {k : BusResult → List TableEvaluations → Walk β} {R : Builder → β → Prop}
    (len : counts.heights.length ≤ LeanVM.Protocol.Verifier.tables.length)
    (hdepth : Marks (Fenced old s₀.parent.size) s counts.stacking.depth.entries)
    (hh : ∀ h ∈ counts.heights, Marks (Fenced old s₀.parent.size) s h.entries)
    (hd : ∀ h ∈ counts.heights, OneHot.Distinct h)
    (hk : ∀ u tr' bus ev, s.parent.size ≤ u.parent.size → Marks (Fenced old s₀.parent.size) u bus.point →
      (∀ r ∈ ev, Marks (Fenced old s₀.parent.size) u r.1 ∧ Marks (Fenced old s₀.parent.size) u r.2) →
      Steps old s₀ u tr' (k bus ev) R)
    (hkz : ∀ u tr' bus ev, s.parent.size ≤ u.parent.size → Marks (Fenced old s₀.parent.size) u bus.point →
      (∀ r ∈ ev, Marks (Fenced old s₀.parent.size) u r.1 ∧ Marks (Fenced old s₀.parent.size) u r.2) →
      ZKeeps old s₀ u tr' (k bus ev)) :
    ZKeeps old s₀ s tr (do
      let bus ← verifyBusBalance l counts placements rows input
      let fp ← powers (← Transcript.sample) LeanVM.Protocol.Verifier.nTrees
      let ev ← Universal.tableSumcheck LeanVM.Protocol.Verifier.tables counts bus.forms fp bus.point (← dot fp
                                                                                                       bus.totals)
      k bus ev) := by
  let part : Walk (BusResult × List TableEvaluations) := do
    let bus ← verifyBusBalance l counts placements rows input
    let fp ← powers (← Transcript.sample) LeanVM.Protocol.Verifier.nTrees
    let ev ← Universal.tableSumcheck LeanVM.Protocol.Verifier.tables counts bus.forms fp bus.point (← dot fp
                                                                                                     bus.totals)
    return (bus,ev)
  have steps : Steps old s₀ s tr part (fun u p => ∀ tr',
      Steps old s₀ u tr' (k p.1 p.2) R ∧ ZKeeps old s₀ u tr' (k p.1 p.2)) :=
    busTablesU_steps l counts placements rows input (k := fun bus ev => pure (bus,ev)) len hdepth hh hd
      fun u _ bus ev le hpt hev => Steps.pure fun tr' =>
        ⟨hk u tr' bus ev le hpt hev,hkz u tr' bus ev le hpt hev⟩
  suffices h : ZKeeps old s₀ s tr (part >>= fun p => k p.1 p.2) by
    simpa only [part,bind_assoc,pure_bind,List.splitAt_eq] using h
  refine ZKeeps.bind steps ?_ fun _ tr' _ _ h => (h tr').2
  unfold part
  refine ZKeeps.bind (busU_steps l counts placements rows input hdepth) (bus_zero l counts placements rows input hdepth)
    fun _ _ bus _ _ => ?_
  simp only [List.splitAt_eq]
  refine ZKeeps.mark Transcript.sample_quiet (R := LoneZero) ?_ fun _ _ base _ hb => ?_
  · intro v tr' t run st o g
    obtain ⟨g',h⟩ := sample_scaler alone_mark _ _ _ run st o g
    exact ⟨g',(sample_run run st.size g).1,h.2⟩
  refine ZKeeps.mark (WalkQuietly.lift (powers_quiet _ _)) (WEnds.lift (hb.powers _))
    fun u _ xi _ all => ?_
  have ncPos : 1 ≤ (LeanVM.Protocol.Verifier.tables.map (·.nConstraints)).sum := by decide
  have fp : ∀ v ∈ xi.drop (LeanVM.Protocol.Verifier.tables.map (·.nConstraints)).sum, LoneZero u v :=
    fun v m => all v (List.mem_of_mem_drop (i := (LeanVM.Protocol.Verifier.tables.map (·.nConstraints)).sum - 1)
      (by simpa only [List.drop_drop,Nat.add_sub_of_le ncPos] using m))
  refine ZKeeps.mark (WalkQuietly.lift (dot_quiet _ _)) (WEnds.lift (LoneZero.dot (.inl fp)))
    fun _ _ target q ht => ?_
  intro p tr' t run r g z
  obtain ⟨ev,tr1,u1,h,e⟩ := walk_bind run
  cases e
  exact table_zero _ counts bus.forms _ bus.point target (fun v m => (fp v m).quiet q) ht _ _ _ h r g z

end VerifierCircuit.Count
