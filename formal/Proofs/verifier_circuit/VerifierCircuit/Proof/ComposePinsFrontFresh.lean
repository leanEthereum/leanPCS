module

public import VerifierCircuit.Proof.ComposePinsFrontValues
import LeanPcs.Field
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

section
variable {ok : Builder → Prop} {G : Builder → Ext → Prop} {s t : Builder} {tr : Transcript}

theorem roundPoly_marked (M : Mark ok G) {count : Nat} {claim : Val} {eq : Option Val} (hc : Marked G s claim)
    (he : ∀ r, eq = some r → Marked G s r) :
    WEnds ok s tr (Transcript.sumcheckRoundPoly count claim eq) fun t cs => Marks G t cs := by
  unfold Transcript.sumcheckRoundPoly
  cases eq with
  | none =>
    refine WEnds.bind M Transcript.nextScalar_quiet (nextScalar_marked M) fun u tr1 c q hc' => ?_
    refine WEnds.bind M (Transcript.nextScalars_quiet _) (nextScalars_marked M _) fun u2 tr2 tail q2 ht => ?_
    refine WEnds.bind M (by repeat quiet_step) (WEnds.lift (sum_marked M ht)) fun u3 tr3 sm q3 hs => ?_
    refine WEnds.bind M (by repeat quiet_step) (WEnds.lift (Ends.add M (hc.quiet M ((q.trans q2).trans q3)) hs))
      fun u4 tr4 d q4 hd => WEnds.pure ?_
    intro v m
    simp only [List.mem_cons] at m
    rcases m with rfl | rfl | m
    · exact ((hc'.quiet M q2).quiet M q3).quiet M q4
    · exact hd
    · exact ((ht v m).quiet M q3).quiet M q4
  | some r =>
    refine WEnds.bind M (Transcript.nextScalars_quiet _) (nextScalars_marked M _) fun u2 tr2 tail q2 ht => ?_
    refine WEnds.bind M (by repeat quiet_step) (WEnds.lift (sum_marked M ht)) fun u3 tr3 sm q3 hs => ?_
    refine WEnds.bind M (by repeat quiet_step) (WEnds.lift (Ends.mul M ((he r rfl).quiet M (q2.trans q3)) hs))
      fun u4 tr4 d q4 hd => ?_
    refine WEnds.bind M (by repeat quiet_step)
      (WEnds.lift (Ends.add M (hc.quiet M ((q2.trans q3).trans q4)) hd)) fun u5 tr5 e q5 he' => WEnds.pure ?_
    intro v m
    simp only [List.mem_cons] at m
    rcases m with rfl | m
    · exact he'
    · exact (((ht v m).quiet M q3).quiet M q4).quiet M q5

theorem sumcheck_marked (M : Mark ok G) {claim : Val} {count : Nat} {eqs : List (Option Val)}
    (hc : Marked G s claim) (he : ∀ e ∈ eqs, ∀ r, e = some r → Marked G s r) :
    WEnds ok s tr (sumcheck claim count eqs) fun t p => Marks G t p.1 ∧ Marked G t p.2 := by
  unfold sumcheck
  refine WEnds.bind M (by repeat quiet_step)
    (WEnds.loop M (R := fun t (p : Val × Array Val) => Marked G t p.1 ∧ Marks G t p.2.toList)
      (fun _ _ => by repeat quiet_step) ⟨hc,fun _ h => by simp at h⟩ fun u tr1 e ⟨cl,pt⟩ m q hp => ?_)
    fun u2 tr2 p q2 hp => WEnds.pure ⟨hp.2,hp.1⟩
  refine WEnds.bind M (Transcript.sumcheckRoundPoly_quiet _ _ _)
    (roundPoly_marked M hp.1 fun r hr => (he e m r hr).quiet M q) fun u3 tr3 cs q3 hcs => ?_
  refine WEnds.bind M Transcript.sample_quiet (sample_scaler M) fun u4 tr4 r q4 hr => ?_
  refine WEnds.bind M (by repeat quiet_step) (WEnds.lift (polyEval_marked M (hcs.quiet M q4) hr.2))
    fun u5 tr5 x q5 hx => WEnds.pure ?_
  exact ⟨hx,((hp.2.quiet M ((q3.trans q4).trans q5))).push (hr.2.quiet M q5)⟩

/-- A sum with an alone value whose cells differ from the other side is alone, with the same cells or new cells. -/
theorem add_alone_right {a b v : Val} (run : (a.add b).run s = some (v,t)) (st : PinState s) {y : Ext}
    (hb : b.cells = some y) (al : AloneCells s y) (ha : ∀ x, a.cells = some x → x ≠ y) :
    AloneVal t v ∧ (v.cells = some y ∨ NewVal s.parent.size v) := by
  cases hac : a.cells with
  | none => obtain ⟨rfl,rfl⟩ := add_none_left run hac; exact ⟨⟨y,hb,al⟩,.inl hb⟩
  | some x =>
    rcases add_run run hac hb with ⟨e,_⟩ | ⟨_,d,hd,h⟩
    · exact absurd e (ha x hac)
    · obtain ⟨al',nw⟩ := gate_alone hd st
      exact ⟨⟨d,h,al'⟩,.inr fun z hz => by rw [h] at hz; cases hz; exact nw⟩

theorem add_alone_left {a b v : Val} (run : (a.add b).run s = some (v,t)) (st : PinState s) {y : Ext}
    (ha : a.cells = some y) (al : AloneCells s y) (hb : ∀ x, b.cells = some x → x ≠ y) :
    AloneVal t v ∧ (v.cells = some y ∨ NewVal s.parent.size v) := by
  cases hbc : b.cells with
  | none => obtain ⟨rfl,rfl⟩ := add_none_right run hbc; exact ⟨⟨y,ha,al⟩,.inl ha⟩
  | some x =>
    rcases add_run run ha hbc with ⟨e,_⟩ | ⟨_,d,hd,h⟩
    · exact absurd e.symm (hb x hbc)
    · obtain ⟨al',nw⟩ := gate_alone hd st
      exact ⟨⟨d,h,al'⟩,.inr fun z hz => by rw [h] at hz; cases hz; exact nw⟩

/-- Cells that avoid the first limb of `y` differ from `y`. -/
theorem Off.ne {y x : Ext} {b : Builder} (h : Off (· ≠ y[0]) b x) : x ≠ y := fun e => h 0 (by subst e; rfl)

theorem polyEval_cons (c : Val) (rest : List Val) (r : Val) :
    polyEval (c :: rest) r = (do let a ← polyEval rest r; let m ← a.mul r; m.add c) := by
  simp [polyEval,List.foldlM_append]

theorem AloneCells.ne_zero_bound {b : Builder} {y : Ext} (al : AloneCells b y) (nz : y[0] ≠ 0) : y[0] < b.parent.size :=
  ((al 0).resolve_left nz).1.bound

/-- A polynomial evaluation whose constant coefficient is alone and differs from all other inputs is alone. -/
theorem polyEval_head_fresh {c : Val} {rest : List Val} {r v : Val}
    (run : (polyEval (c :: rest) r).run s = some (v,t)) (st : PinState s) {y : Ext} (hc : c.cells = some y)
    (al : AloneCells s y) (nz : y[0] ≠ 0) (hrest : Marks (Off (· ≠ y[0])) s rest)
    (hr : Marked (Off (· ≠ y[0])) s r) : AloneVal t v ∧ (v.cells = some y ∨ NewVal s.parent.size v) := by
  rw [polyEval_cons] at run
  obtain ⟨a,u1,h1,run⟩ := build_bind run
  obtain ⟨m,u2,h2,h3⟩ := build_bind run
  have M := off_mark (· ≠ y[0])
  have o : Up (· ≠ y[0]) s := ⟨Ne.symm nz,fun w hw e => by have := AloneCells.ne_zero_bound al nz; word_omega⟩
  have q1 := polyEval_quiet _ _ h1 st.size
  have q2 := Val.mul_quiet _ _ h2 (q1.values st.size)
  have ha := polyEval_marked M hrest hr _ _ h1 st o
  have hm := mul_marked M h2 (q1.state st) (M.ok_quiet q1 o) ha (hr.quiet M q1)
  obtain ⟨al',hv⟩ := add_alone_right h3 ((q1.trans q2).state st) hc (al.quiet (q1.trans q2))
    fun x hx => Off.ne (hm x hx)
  exact ⟨al',hv.imp_right fun h => h.mono (Nat.le_trans q1.size q2.size)⟩

theorem AloneCells.bound {b : Builder} {y : Ext} (al : AloneCells b y) (st : PinState b) : Bound b y := fun i =>
  (al i).elim (fun z => z ▸ Nat.lt_trans Nat.zero_lt_one st.base) fun h => h.1.bound

/-- A round without an equality factor ends with an alone claim of new cells. -/
theorem round_fresh {claim : Val} {count : Nat} {tr1 tr2 : Transcript} {s1 s2 : Builder} {cs : List Val} {r v : Val}
    (h1 : ((Transcript.sumcheckRoundPoly count claim none).run tr).run s = some ((cs,tr1),s1))
    (h2 : (Transcript.sample.run tr1).run s1 = some ((r,tr2),s2))
    (h3 : (polyEval cs r).run s2 = some (v,t)) (st : PinState s) (g : tr.sponge.ground = none)
    (hb : Marked Bound s claim) :
    tr2.sponge.ground = none ∧ AloneVal t v ∧ NewVal s.parent.size v := by
  unfold Transcript.sumcheckRoundPoly at h1
  obtain ⟨c,tc,sc,hc,k1⟩ := walk_bind h1
  obtain ⟨rfl,big,al,qc,gc⟩ := nextScalar_run hc st
  have stc := qc.state st
  set m := s.parent.size with hm
  have M := off_mark (· ≠ m)
  have two := st.base
  have o : Up (· ≠ m) sc := ⟨by show 0 ≠ m; omega,fun w hw => by show w ≠ m; omega⟩
  obtain ⟨tail,tt,stt,ht,k2⟩ := walk_bind k1
  have qt := Transcript.nextScalars_quiet _ tc ht stc.size
  obtain ⟨gt,htail⟩ := nextScalars_marked M _ _ _ _ ht stc o (gc.trans g)
  obtain ⟨sm,ts,sts,hs0,k3⟩ := walk_bind k2
  obtain ⟨hs,rfl⟩ := lift_run hs0
  have qs := sum_quiet _ hs (qt.values stc.size)
  have hsm := sum_marked M htail _ _ hs (qt.state stc) (M.ok_quiet qt o)
  obtain ⟨d,td,std,hd0,k4⟩ := walk_bind k3
  obtain ⟨hd,rfl⟩ := lift_run hd0
  have qd := Val.add_quiet _ _ hd (qs.values (qt.values stc.size))
  have hclaim : Marked (Off (· ≠ m)) sts claim := fun x hx i e => by
    have := hb x hx i; rw [e] at this; exact Nat.lt_irrefl _ this
  have hdm := add_marked M hd ((qt.trans qs).state stc) (M.ok_quiet (qt.trans qs) o) hclaim hsm
  cases k4
  have q1 := ((qc.trans qt).trans qs).trans qd
  have qr := Transcript.sample_quiet _ h2 (q1.values st.size)
  obtain ⟨gr,hr⟩ := sample_scaler M _ _ _ h2 (q1.state st) (M.ok_quiet ((qt.trans qs).trans qd) o) gt
  have hrest : Marks (Off (· ≠ m)) s2 (d :: tail) := by
    intro x mx
    rcases List.mem_cons.mp mx with rfl | mx
    · exact hdm.quiet M qr
    · exact ((((htail x mx).quiet M qs).quiet M qd).quiet M qr)
  obtain ⟨al',hv⟩ := polyEval_head_fresh h3 (qr.state (q1.state st)) rfl (al.quiet ((qt.trans qs).trans qd |>.trans qr))
    (by show m ≠ 0; omega) hrest hr.2
  refine ⟨gr,al',?_⟩
  rcases hv with hv | hv
  · intro x hx i; rw [hv] at hx; cases hx
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp [trip]
  · exact hv.mono (q1.trans qr).size

theorem AloneVal.marked {v : Val} (h : AloneVal s v) (st : PinState s) : Marked Bound s v := fun x hx => by
  obtain ⟨y,hy,al⟩ := h; rw [hy] at hx; cases hx; exact AloneCells.bound al st

/-- A sumcheck with at least one round and no equality factor ends with an alone claim of new cells. -/
theorem sumcheck_fresh {claim : Val} {count n : Nat} {tr' : Transcript} {pt : List Val} {v : Val}
    (run : ((sumcheck claim count (List.replicate n none)).run tr).run s = some (((pt,v),tr'),t))
    (st : PinState s) (g : tr.sponge.ground = none) (hn : 0 < n) (hb : Marked Bound s claim) :
    AloneVal t v ∧ NewVal s.parent.size v := by
  unfold sumcheck at run
  obtain ⟨⟨c',p'⟩,tr1,s1,hloop,k⟩ := walk_bind run
  cases k
  clear run
  generalize (#[] : Array Val) = point at hloop
  induction n generalizing claim point tr s with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ,List.forIn_cons] at hloop
    obtain ⟨step,tr2,s2,hb1,k1⟩ := walk_bind hloop
    obtain ⟨cs,tr3,s3,hcs,k2⟩ := walk_bind hb1
    obtain ⟨r,tr4,s4,hr,k3⟩ := walk_bind k2
    obtain ⟨x,tr5,s5,hx0,k4⟩ := walk_bind k3
    obtain ⟨hx,rfl⟩ := lift_run hx0
    cases k4
    obtain ⟨gr,al,nw⟩ := round_fresh hcs hr hx st g hb
    have q1 := Transcript.sumcheckRoundPoly_quiet _ _ _ tr hcs st.size
    have q2 := Transcript.sample_quiet _ hr (q1.values st.size)
    have q := (q1.trans q2).trans (polyEval_quiet _ _ hx (q2.values (q1.values st.size)))
    have st5 := q.state st
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · cases k1; exact ⟨al,nw⟩
    · obtain ⟨al',nw'⟩ := ih st5 gr pos (AloneVal.marked al st5) _ k1
      exact ⟨al',nw'.mono q.size⟩

/-- A new alone gate output whose first limb is new. -/
def GateOut (n : Nat) (t : Builder) (v : Val) : Prop :=
  ∃ d, v.cells = some d ∧ AloneCells t d ∧ n ≤ d[0] ∧ ∀ i : Fin 3, d[i] = 0 ∨ n ≤ d[i]

theorem GateOut.quiet {n : Nat} {v : Val} (h : GateOut n s v) (q : Quiet s t) : GateOut n t v :=
  let ⟨d,hd,al,lo,nw⟩ := h; ⟨d,hd,al.quiet q,lo,nw⟩

theorem GateOut.mono {m n : Nat} {v : Val} (h : GateOut n s v) (le : m ≤ n) : GateOut m s v :=
  let ⟨d,hd,al,lo,nw⟩ := h; ⟨d,hd,al,Nat.le_trans le lo,fun i => (nw i).imp_right (Nat.le_trans le)⟩

theorem mul_gate {a b v : Val} (run : (a.mul b).run s = some (v,t)) (st : PinState s) {x y : Ext}
    (ha : a.cells = some x) (hb : b.cells = some y) : GateOut s.parent.size t v := by
  obtain ⟨u,p,q,r,d,qu,hd,rfl⟩ := mul_run run ha hb st.size
  obtain ⟨_,nw,lo,_⟩ := gate_cells hd (qu.state st)
  exact ⟨d,rfl,(gate_alone hd (qu.state st)).1,Nat.le_trans qu.size lo,
    fun i => (nw i).imp_right (Nat.le_trans qu.size)⟩

/-- A product of at least two values with cells is a new alone gate output. -/
theorem product_gate {xs : List Val} {v : Val} (run : (product xs).run s = some (v,t)) (st : PinState s)
    (two : 2 ≤ xs.length) (hc : ∀ x ∈ xs, x.cells ≠ none) : GateOut s.parent.size t v := by
  match xs, two with
  | x0 :: x1 :: rest, _ =>
    unfold product at run
    rw [List.foldlM_cons] at run
    obtain ⟨a1,u1,h1,k1⟩ := build_bind run
    obtain ⟨c0,hc0⟩ := Option.ne_none_iff_exists'.mp (hc x0 (by simp))
    obtain ⟨c1,hc1⟩ := Option.ne_none_iff_exists'.mp (hc x1 (by simp))
    rcases mul_none_left h1 rfl with ⟨h,_⟩ | ⟨y,hy,hs⟩
    · rw [hc0] at h; cases h
    obtain ⟨rfl,e⟩ := scale_one hs
    rw [e,List.foldlM_cons] at k1
    obtain ⟨a2,u2,h2,run⟩ := build_bind k1
    have g2 := mul_gate h2 st rfl hc1
    have q2 := Val.mul_quiet _ _ h2 st.size
    refine Ends.fold alone_mark (R := fun u a => GateOut s.parent.size u a ∧ Quiet s u) (fun _ _ => Val.mul_quiet _ _)
      ⟨g2,q2⟩ (fun u3 a x m q3 ha => ?_) _ _ run (q2.state st) trivial |>.1
    intro b u4 run' st3 _
    obtain ⟨d,hd,_,_,_⟩ := ha.1
    obtain ⟨cx,hcx⟩ := Option.ne_none_iff_exists'.mp (hc x (by simp [m]))
    obtain ⟨d',hd',al',lo',nw'⟩ := mul_gate run' st3 hd hcx
    have q4 := Val.mul_quiet _ _ run' st3.size
    have le := ha.2.size
    exact ⟨⟨d',hd',al',Nat.le_trans le lo',fun i => (nw' i).imp_right (Nat.le_trans le)⟩,ha.2.trans q4⟩

/-- In a list of products, the first is a new alone gate output and the others avoid its first limb. -/
theorem products_head {xss : List (List Val)} {ps : List Val} (run : (xss.mapM product).run s = some (ps,t))
    (st : PinState s) (ne : xss ≠ []) (h : ∀ xs ∈ xss, 2 ≤ xs.length ∧ ∀ x ∈ xs, x.cells ≠ none) :
    (∀ p ∈ ps, GateOut s.parent.size t p) ∧ ∃ p rest d, ps = p :: rest ∧ p.cells = some d ∧ AloneCells t d ∧
      d[0] ≠ 0 ∧ s.parent.size ≤ d[0] ∧ Marks (Off (· ≠ d[0])) t rest := by
  obtain ⟨xs,xss',rfl⟩ := List.exists_cons_of_ne_nil ne
  rw [List.mapM_cons] at run
  obtain ⟨p,u,hp,run⟩ := build_bind run
  obtain ⟨rest,u2,hr,run⟩ := build_bind run
  cases run
  have qp := product_quiet _ hp st.size
  have qr := Quietly.list _ (fun _ => product_quiet _) hr (qp.values st.size)
  have stu := qp.state st
  obtain ⟨d,hd,al,lo,nw⟩ := product_gate hp st (h xs (by simp)).1 (h xs (by simp)).2
  have two := st.base
  have nz : d[0] ≠ 0 := by word_omega
  have lt := AloneCells.ne_zero_bound al nz
  have hrest := Ends.list alone_mark (R := fun t v => GateOut u.parent.size t v) (fun q h => h.quiet q)
    (fun _ => product_quiet _) (fun u' xs' m q' _ _ run' st' _ =>
      (product_gate run' st' (h xs' (by simp [m])).1 (h xs' (by simp [m])).2).mono q'.size) _ _ hr stu trivial
  refine ⟨fun p' m => ?_,p,rest,d,rfl,hd,al.quiet qr,nz,lo,fun v m x hx i => ?_⟩
  · rcases List.mem_cons.mp m with rfl | m
    · exact GateOut.quiet ⟨d,hd,al,lo,nw⟩ qr
    · exact (hrest p' m).mono qp.size
  · obtain ⟨d',hd',_,_,nw'⟩ := hrest v m
    rw [hd'] at hx; cases hx
    rcases nw' i with z | big
    · rw [z]; exact Ne.symm nz
    · intro e; rw [e] at big; word_omega

end

end VerifierCircuit.Proof.Pins.Front
