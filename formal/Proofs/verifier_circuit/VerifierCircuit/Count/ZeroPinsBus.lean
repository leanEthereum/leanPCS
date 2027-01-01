module

public import VerifierCircuit.Count.ZeroPinsSteps
public import VerifierCircuit.Count.ZeroPinsFull
public import VerifierCircuit.Proof.AsmUBase
public import VerifierCircuit.Proof.FinishWhirUProductRecorded
public import VerifierCircuit.Proof.ComposePinsUWalk
import Batteries.Control.Lemmas

/-! # The class of word 0 through the bus and table checks

The first product gives the GKR evaluation three fresh limbs. The table check joins only alone words
and word 0.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal Proof Proof.Pins Proof.Pins.Front
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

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

/-- The table sumcheck at positive heights keeps `ZeroPins`. Its last round is active, so its claim is three new alone
words, and the check of the terminal against it keeps the class of word 0. -/
private theorem table_zero (tables : List LeanVM.Protocol.Verifier.Table) (counts : Counts)
    (forms : Array (Array SymForm)) (fp point : List Val) (target : Val)
    (len : counts.heights.length = tables.length) (pos : Positive counts)
    (hh : ∀ h ∈ counts.heights, Marks (Fenced old s₀.parent.size) s h.entries) (ht : Marked Bound s target) :
    ZKeeps old s₀ s tr (Universal.tableSumcheck tables counts forms fp point target) := by
  rw [table_split]
  intro y tr' t run r g z
  obtain ⟨⟨below,active⟩,tr2,u2,hs,k⟩ := walk_bind run
  obtain ⟨h,rfl⟩ := lift_run hs
  obtain ⟨r2,le,q2,_,ha,rest,first⟩ := select_marked counts _ len pos hh _ _ h r
  dsimp only at ha first k
  unfold tableAfter at k
  obtain ⟨⟨challenges,claim⟩,tr3,u3,h3,k⟩ := walk_bind k
  have fresh := switchedSumcheck_full h3 r2.state g (sel := Val.constant 1)
    (by simp [first]) (Ne.symm constant_one_ne_zero) (ht.quiet bound_mark q2) (by
      intro p m
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
      exact ⟨fun x hx => (ha a (List.mem_reverse.mp ma) x hx).2,fun _ e => by cases e⟩)
  have q3 := switchedSumcheck_quiet _ _ _ _ h3 r2.state.size
  obtain ⟨weights,tr4,u4,h4,k⟩ := walk_bind k
  have q4 := (by repeat quiet_step : WalkQuietly _) tr3 h4 (q3.values r2.state.size)
  obtain ⟨rows,tr5,u5,h5,k⟩ := walk_bind k
  have q5 := (by repeat quiet_step : WalkQuietly _) tr4 h5 ((q3.trans q4).values r2.state.size)
  obtain ⟨term,tr6,u6,h6,k⟩ := walk_bind k
  have q6 := (by repeat quiet_step : WalkQuietly _) tr5 h6 (((q3.trans q4).trans q5).values r2.state.size)
  obtain ⟨_,tr7,u7,h7,k⟩ := walk_bind k
  cases k
  have q := (q4.trans q5).trans q6
  have qa := (q2.trans q3).trans q
  exact assertEq_full (lift_run h7).1 (z.quiet r.state qa) (qa.state r.state)
    (.inr ((fresh.quiet q).full (Nat.lt_trans Nat.zero_lt_one r2.state.base)))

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

/-- The bus balance of a range keeps `ZeroPins`. The GKR joins only alone words, the count has cells, so its nonzero
check keeps the class of word 0, and the rest of the balance performs no join. -/
theorem bus_zero (l : LeanVM.Protocol.Verifier.Layout) (counts : Counts) (placements : Placements)
    (rows : List (List Val)) (input : Digest) (hd : Marks (Fenced old s₀.parent.size) s counts.stacking.depth.entries) :
    ZKeeps old s₀ s tr (Universal.verifyBusBalance l counts placements rows input) := by
  unfold Universal.verifyBusBalance
  dsimp only
  refine ZKeeps.bind (Steps.calm (Calm.list fun _ => Calm.sample)) (ZKeeps.quiet (Transcript.samples_quiet _))
    fun u0 tr0 slotPoint le0 _ => ?_
  refine ZKeeps.bind (Steps.calm (Calm.lift (eqKernel_quiet _)))
    (ZKeeps.quiet (by repeat quiet_step)) fun u1 tr1 weights le1 _ => ?_
  refine ZKeeps.bind (Steps.calm Calm.sample) (ZKeeps.calm Calm.sample) fun u2 tr2 beta le2 _ => ?_
  refine ZKeeps.bind (Steps.lift (BSteps.fence (GkrSlots.new_quiet _)
    (GkrSlots.new_marked (fenced_mark old _) (hd.fenced_grow (by omega)))))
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
  exact ZKeeps.quiet (by repeat (first | quiet_step | exact Placements.busSelectors_quiet _ _ _))

end

/-- Bus balance and table sumcheck preserve the class of word 0 through a continuation that does so
on the fenced point and rows. -/
theorem busTablesU_zero {old : List Word} {s₀ s : Builder} {tr : Transcript} (counts : Counts)
    (balance : Walk BusResult) (hbus : Steps old s₀ s tr balance (BusMarks old s₀.parent.size))
    (zbus : ZKeeps old s₀ s tr balance)
    {β : Type} {k : BusResult → List TableEvaluations → Walk β}
    (len : counts.heights.length = LeanVM.Protocol.Verifier.tables.length) (pos : Positive counts)
    (hh : ∀ h ∈ counts.heights, Marks (Fenced old s₀.parent.size) s h.entries)
    (hkz : ∀ u tr' bus ev, s.parent.size ≤ u.parent.size → Marks (Fenced old s₀.parent.size) u bus.point →
      (∀ r ∈ ev, Marks (Fenced old s₀.parent.size) u r.1 ∧ Marks (Fenced old s₀.parent.size) u r.2) →
      ZKeeps old s₀ u tr' (k bus ev)) :
    ZKeeps old s₀ s tr (do
      let bus ← balance
      let fp ← powers (← Transcript.sample) LeanVM.Protocol.Verifier.nTrees
      let ev ← Universal.tableSumcheck LeanVM.Protocol.Verifier.tables counts bus.forms fp bus.point
        (← dot fp bus.totals)
      k bus ev) := by
  have F := fenced_mark old s₀.parent.size
  refine ZKeeps.bind hbus zbus fun u1 tr1 bus le1 ⟨hpt,hgrid,htot⟩ => ?_
  refine ZKeeps.bind (Steps.fence Transcript.sample_quiet (sample_scaler F))
    (ZKeeps.calm Calm.sample) fun u2 tr2 beta le2 hbeta => ?_
  refine ZKeeps.bind (Steps.lift (BSteps.fence (powers_quiet _ _) (powers_marked F hbeta.2 _)))
    (ZKeeps.quiet (by repeat quiet_step)) fun u3 tr3 fp le3 hfp => ?_
  refine ZKeeps.bind (Steps.lift (BSteps.fence (dot_quiet _ _)
    (dot_marked F hfp (htot.fenced_grow (le2.trans le3)))))
    (ZKeeps.quiet (by repeat quiet_step)) fun u4 tr4 target le4 ht => ?_
  have hg : ∀ o ∈ counts.heights, Marks (Fenced old s₀.parent.size) u4 o.entries :=
    fun o m => (hh o m).fenced_grow (by omega)
  have le : u1.parent.size ≤ u4.parent.size := by omega
  exact ZKeeps.bind (tableU_steps _ counts bus.forms len pos hg (hpt.fenced_grow le)
    (hgrid.grow le) (hfp.fenced_grow le4) ht)
    (table_zero _ counts bus.forms fp bus.point target len pos hg (fun x hx => (ht x hx).2))
    fun u tr' ev le5 hev => hkz u tr' bus ev (by omega) (hpt.fenced_grow (by omega)) hev

end VerifierCircuit.Count
