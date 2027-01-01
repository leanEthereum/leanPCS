module

public import VerifierCircuit.Proof.ComposePinsUBus
public import VerifierCircuit.Proof.ComposePinsUTableRound

/-! # Pins of the table sumcheck of a range

The table sumcheck reads the masks of the heights and runs the switched sumcheck, which performs no join. Its check of
the terminal has an alone side. With a round it is the claim of the last round, and with no round each cell is alone,
as in `table_steps`. The bus balance and the table sumcheck of the walk keep the reach and give a fenced bus point and
fenced rows.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open Spec.Field Spec.VerifierCircuit Spec.VerifierCircuit.Universal

section
variable {s : Builder}

/-- The masked point has marked cells where the point and the mask have. -/
theorem Bus.masked_marked {ok : Builder → Prop} {G : Builder → Ext → Prop} (M : Mark ok G) {point mask : List Val}
    (hp : Marks G s point) (hm : Marks G s mask) :
    Ends ok s (Bus.masked point mask) fun t vs => Marks G t vs := by
  unfold Bus.masked
  exact Ends.list M (fun q h => h.quiet M q) (fun _ => Val.mul_quiet _ _) fun u ⟨p,m⟩ mem q =>
    Ends.mul M ((hp p (List.of_mem_zip mem).1).quiet M q) ((hm m (List.of_mem_zip mem).2).quiet M q)

end

/-- Fenced cells that are alone when `p` holds. -/
abbrev TableU (old : List Word) (n : Nat) (p : Prop) : Builder → Ext → Prop :=
  fun s x => Fenced old n s x ∧ (p → AloneCells s x)

/-- `TableU` is a mark. -/
theorem tableU_mark (old : List Word) (n : Nat) (p : Prop) :
    Mark (fun s => FencedOk old n s ∧ True) (TableU old n p) :=
  (fenced_mark old n).and (alone_mark.imp p)

section
variable {old : List Word} {n : Nat} {p : Prop} {s : Builder} {v : Val}

/-- Fenced cells are `TableU` cells where `p` fails. -/
theorem Marked.tableU (h : Marked (Fenced old n) s v) (np : ¬p) : Marked (TableU old n p) s v :=
  fun x hx => ⟨h x hx,fun hp => absurd hp np⟩

/-- `TableU` cells are fenced. -/
theorem Marked.ofTable (h : Marked (TableU old n p) s v) : Marked (Fenced old n) s v := fun x hx => (h x hx).1

end

section
variable {old : List Word} {s₀ s : Builder} {tr : Transcript}

/-- The table sumcheck of a range keeps the reach from `s₀` and gives fenced rows. With a round, the last round is
not switched off, so the claim is alone and new. With no round, each cell of the terminal and the claim is alone.
There is at most one height for each table (`len`). Else a height past the tables can make the round count positive
while the selector of round 0 is the constant 0. The entries of each height after the first have cells, no two the
same (`hd`). Else an entry of a mask can be the constant 0, and so can the selector of round 0. In both cases the last
claim is not new. -/
theorem tableU_steps (tables : List Spec.Verifier.Table) (counts : Counts) (busForms : Array (Array SymForm))
    {cp fp eqPoint : List Val} {target : Val} (len : counts.heights.length ≤ tables.length)
    (hh : ∀ h ∈ counts.heights, Marks (Fenced old s₀.parent.size) s h.entries)
    (hd : ∀ h ∈ counts.heights, OneHot.Distinct h) (hp : Marks (Fenced old s₀.parent.size) s eqPoint)
    (hcp : Marks (TableU old s₀.parent.size ((counts.heights.map OneHot.high).foldl max 0 = 0)) s cp)
    (hfp : ∀ v ∈ fp, Scaler (TableU old s₀.parent.size ((counts.heights.map OneHot.high).foldl max 0 = 0)) s v)
    (ht : Marked (TableU old s₀.parent.size ((counts.heights.map OneHot.high).foldl max 0 = 0)) s target) :
    Steps old s₀ s tr (Universal.tableSumcheck tables counts busForms cp fp eqPoint target) fun t rows =>
      ∀ r ∈ rows, Marks (Fenced old s₀.parent.size) t r.1 ∧ Marks (Fenced old s₀.parent.size) t r.2 := by
  unfold Universal.tableSumcheck
  have pos_of := @foldl_max_pos (counts.heights.map OneHot.high)
  generalize List.foldl max 0 (List.map OneHot.high counts.heights) = n at hcp hfp ht pos_of ⊢
  have F := fenced_mark old s₀.parent.size
  have T := tableU_mark old s₀.parent.size (n = 0)
  have o : ∀ u : Builder, s₀.parent.size ≤ u.parent.size → FencedOk old s₀.parent.size u ∧ True :=
    fun u le => ⟨fencedOk old u le,trivial⟩
  refine Steps.bind (Steps.lift (BSteps.with (BSteps.markQ (Quietly.list _ fun _ => OneHot.mask_quiet _) (fencedOk old)
      (Ends.list F (fun q h => h.quiet F q) (fun _ => OneHot.mask_quiet _) fun u h m q =>
        OneHot.mask_marked F ((hh h m).quiet F q)))
      fun below t run st => mapM_index run (fun _ => OneHot.mask_quiet _) st fun h m u y w le st' run' =>
        OneHot.mask_cells run' st' (fun v mv x hx i => Nat.lt_of_lt_of_le ((hh h m v mv x hx).2 i) le) (hd h m)))
    fun u1 tr1 below le1 ⟨⟨q1,hb⟩,lb,hbi⟩ => ?_
  have hb1 : ∀ m ∈ below, Marks (Fenced old s₀.parent.size) u1 m := hb
  -- The selector of round 0 is not the constant 0 when there is a round.
  have first (u : Builder) (st : PinState u) (pos : 0 < n) (a : Val) (w : Builder)
      (run : (if ((List.range tables.length).map fun x => below[x]!.getD 0 (.constant 0)).contains (.constant 1) = true
        then pure (Val.constant 1) else do
          let fs ← ((List.range tables.length).map fun x => below[x]!.getD 0 (.constant 0)).mapM (Val.constant 1).add
          let p ← product fs
          (Val.constant 1).add p : Build Val).run u = some (a,w)) : a ≠ .constant 0 := by
    refine roundSelector_ne run st (fun x m => ?_) ?_
    · obtain ⟨i,-,rfl⟩ := List.mem_map.mp m
      rcases getD_cases (ms := below) i 0 with e | ⟨mk,mm,mx⟩
      · exact .inl e
      · obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mm
        exact .inr ((hbi j (lb ▸ hj) hj).2 _ mx)
    · obtain ⟨h,mh,ph⟩ := pos_of pos
      obtain ⟨o',mo,rfl⟩ := List.mem_map.mp mh
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mo
      have hl := (hbi i hi (lb.symm ▸ hi)).1
      have hpos : 0 < below[i].length := by unfold OneHot.high at ph; omega
      refine ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_of_lt_of_le hi len),rfl⟩,?_⟩
      rw [getElem!_pos below i (lb.symm ▸ hi),List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hpos,Option.getD_some]
      rcases (hbi i hi (lb.symm ▸ hi)).2 _ (List.getElem_mem hpos) with e | e
      · rw [e]; exact Ne.symm constant_one_ne_zero
      · intro z; rw [z] at e; exact e rfl
  refine Steps.bind (Steps.lift (BSteps.with (BSteps.markQ (Quietly.list _ fun _ => by
      dsimp only; split <;> repeat quiet_step) (fencedOk old)
      (Ends.list F (R := fun t v => Marked (Fenced old s₀.parent.size) t v) (fun q h => h.quiet F q)
        (fun _ => by dsimp only; split <;> repeat quiet_step) fun u k _ q => ?_))
      (R' := fun _ active => active.length = n ∧ (0 < n → ∃ a rest, active = a :: rest ∧ a ≠ .constant 0))
      fun active t run st => ⟨by simpa using build_mapM_length run,fun pos => ?_⟩))
    fun u2 tr2 active le2 ⟨⟨q2,ha⟩,la,hfirst⟩ => ?_
  · dsimp only
    split
    · exact Ends.pure (Marked.constant 1)
    refine Ends.bind F (Quietly.list _ fun _ => Val.add_quiet _ _) (Ends.list F
      (R := fun t v => Marked (Fenced old s₀.parent.size) t v) (fun q h => h.quiet F q)
      (fun _ => Val.add_quiet _ _) fun u' x mx q' => Ends.add F (Marked.constant 1) ?_) fun u3 fs q3 hfs =>
        Ends.bind F (product_quiet _) (product_marked F hfs) fun u4 p q4 hp => Ends.add F (Marked.constant 1) hp
    obtain ⟨i,-,rfl⟩ := List.mem_map.mp mx
    exact Marks.getD (fun m mm => (hb1 m mm).quiet F (q.trans q')) i k
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp pos)
    rw [List.range_succ_eq_map,List.mapM_cons] at run
    obtain ⟨a,w,h0,run⟩ := build_bind run
    obtain ⟨rest,w',_,h3⟩ := build_bind run
    cases h3
    exact ⟨a,rest,rfl,first _ st pos a w h0⟩
  have hr : ∀ r ∈ active.reverse.map (·, none), Marked (TableU old s₀.parent.size (n = 0)) u2 r.1 ∧
      ∀ e, r.2 = some e → Marked (TableU old s₀.parent.size (n = 0)) u2 e := by
    intro r m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    refine ⟨(ha a (List.mem_reverse.mp ma)).tableU fun h0 => ?_,fun e he => by cases he⟩
    rw [h0,List.length_eq_zero_iff] at la
    rw [la] at ma; exact List.not_mem_nil ma
  refine Steps.bind ((Steps.markQ (switchedSumcheck_quiet _ _ _) o (switchedSumcheck_marked T
      (ht.quiet T (q1.trans q2)) hr)).with (R' := fun t x => 0 < n → GateOut u2.parent.size t x.2)
        fun x tr' t run st g pos => ?_)
    fun u3 tr3 ⟨challenges,claim⟩ le3 ⟨⟨q3,hch,hcl⟩,fresh⟩ => ?_
  · obtain ⟨a,rest,rfl,nz⟩ := hfirst pos
    exact switchedSumcheck_fresh run st g (by simp) nz (fun z hz => ((ht.quiet T (q1.trans q2)) z hz).1.2)
      fun r m => ⟨fun z hz => ((hr r m).1 z hz).1.2,fun e he z hz => ((hr r m).2 e he z hz).1.2⟩
  dsimp only at hch hcl fresh ⊢
  refine Steps.bind (Steps.markQ (WalkQuietly.loop _ _ fun _ _ => by repeat quiet_step) o
      (WEnds.loop T (R := fun t (w : Array Val) => Marks (TableU old s₀.parent.size (n = 0)) t w.toList)
        (fun _ _ => by repeat quiet_step)
        (fun v hv => by rw [Array.toList_replicate] at hv; exact Marks.constants _ _ v hv)
        fun u tr' ⟨⟨x,a⟩,k⟩ w m q hw => ?_)) fun u4 tr4 weights le4 ⟨q4,hw4⟩ => ?_
  · have mx := List.of_mem_zip (List.fst_mem_of_mem_zipIdx m)
    have np : ¬n = 0 := fun h0 => by
      rw [h0,List.length_eq_zero_iff] at la; rw [la] at mx; exact List.not_mem_nil mx.2
    have le : u1.parent.size ≤ u.parent.size := by have := q.size; omega
    have hx := (hch x (List.mem_reverse.mp mx.1)).quiet T q
    have hk : Marked (TableU old s₀.parent.size (n = 0)) u eqPoint[k]! :=
      ((hp.get k).fenced_grow (by omega)).tableU np
    have hav : Marked (TableU old s₀.parent.size (n = 0)) u a :=
      ((ha a mx.2).fenced_grow (by have := q.size; omega)).tableU np
    dsimp only
    refine WEnds.bind T (WalkQuietly.lift (Val.add_quiet _ _)) (WEnds.lift (Ends.add T (Marked.constant 1) hk))
      fun u5 tr5 e1 q5 he1 => ?_
    refine WEnds.bind T (WalkQuietly.lift (Val.add_quiet _ _)) (WEnds.lift (Ends.add T he1 (hx.quiet T q5)))
      fun u6 tr6 eq q6 heq => ?_
    refine WEnds.bind T (WalkQuietly.lift (Val.add_quiet _ _))
      (WEnds.lift (Ends.add T (hx.quiet T (q5.trans q6)) (Marked.constant 1))) fun u7 tr7 o1 q7 ho1 => ?_
    refine WEnds.bind T (WalkQuietly.lift (Val.add_quiet _ _))
      (WEnds.lift (Ends.add T ho1 (hav.quiet T ((q5.trans q6).trans q7)))) fun u8 tr8 outside q8 hout => ?_
    have q58 := ((q5.trans q6).trans q7).trans q8
    refine WEnds.bind T (WalkQuietly.loop _ _ fun _ _ => by repeat quiet_step)
      (WEnds.loop T (R := fun t (w : Array Val) => Marks (TableU old s₀.parent.size (n = 0)) t w.toList)
        (fun _ _ => by repeat quiet_step) (hw.quiet T q58) fun u9 tr9 tb w9 _ q9 hw9 => ?_)
      fun u10 tr10 w' q10 hw10 => WEnds.pure hw10
    have hin : Marked (TableU old s₀.parent.size (n = 0)) u9 (below[tb]!.getD k (.constant 0)) :=
      (Marks.getD (fun mk mm => (hb1 mk mm).fenced_grow (by have := q58.size; have := q9.size; omega)) tb k).tableU np
    refine WEnds.bind T (WalkQuietly.lift (mux_quiet _ _ _)) (WEnds.lift (mux_marked T hin
      (heq.quiet T (((q7.trans q8).trans q9))) (hout.quiet T q9))) fun u11 tr11 mv q11 hmv => ?_
    exact WEnds.bind T (WalkQuietly.lift (Val.mul_quiet _ _)) (WEnds.lift (Ends.mul T ((hw9.quiet T q11).array tb) hmv))
      fun u12 tr12 v q12 hv => WEnds.pure (Marks.set (hw9.quiet T (q11.trans q12)) hv tb)
  refine Steps.bind (Steps.markQ (WalkQuietly.list _ fun _ => (by repeat calm_step : Calm _).quiet) o
      (WEnds.list T (R := fun t (r : List Val × List Val) =>
          Marks (Fenced old s₀.parent.size) t r.1 ∧ Marks (TableU old s₀.parent.size (n = 0)) t r.2)
        (fun q h => ⟨h.1.quiet F q,h.2.quiet T q⟩) (fun _ => (by repeat calm_step : Calm _).quiet)
        fun u tr' ⟨tb,mask⟩ m q => ?_)) fun u5 tr5 rows le5 ⟨q5,hrows⟩ => ?_
  · have hpt : Marks (Fenced old s₀.parent.size) u challenges.reverse := fun v mv =>
      ((hch v (List.mem_reverse.mp mv)).ofTable).quiet F (q4.trans q)
    have hmask : Marks (Fenced old s₀.parent.size) u mask :=
      (hb1 mask (List.of_mem_zip m).2).fenced_grow (by have := q.size; omega)
    dsimp only
    refine WEnds.bind T (WalkQuietly.lift (Bus.masked_quiet _ _))
      (WEnds.lift fun x t run st o' => Bus.masked_marked F hpt hmask x t run st o'.1) fun u' tr'' pt q' hpt' => ?_
    exact WEnds.bind T (Transcript.nextScalars_quiet _) (nextScalars_marked T _) fun u'' _ xs q'' hxs =>
      WEnds.pure ⟨hpt'.quiet F q'',hxs⟩
  refine Steps.bind (Steps.markQ (WalkQuietly.loop _ _ fun _ _ => (by repeat calm_step : Calm _).quiet) o
      (WEnds.loop T (R := fun t (p : Val × Nat) => Marked (TableU old s₀.parent.size (n = 0)) t p.1)
        (fun _ _ => (by repeat calm_step : Calm _).quiet) (Marked.constant 0)
        fun u tr' ⟨⟨tb,fst,xs⟩,i⟩ ⟨term,cur⟩ m q hterm => ?_)) fun u6 tr6 ⟨term,cur⟩ le6 ⟨q6,hterm6⟩ => ?_
  · have hxs : Marks (TableU old s₀.parent.size (n = 0)) u xs :=
      ((hrows _ (List.of_mem_zip (List.fst_mem_of_mem_zipIdx m)).2).2).quiet T q
    have qu : Quiet s u := ((((q1.trans q2).trans q3).trans q4).trans q5).trans q
    dsimp only
    refine WEnds.bind T (WalkQuietly.lift (constraints_quiet _ _)) (WEnds.lift (constraints_marked T tb hxs))
      fun u7 tr7 cs q7 hcs => ?_
    refine WEnds.bind T (WalkQuietly.lift (dot_quiet _ _)) (WEnds.lift (dot_marked T (fun v mv =>
      (hcp v (List.mem_of_mem_drop (List.mem_of_mem_take mv))).quiet T (qu.trans q7)) hcs)) fun u8 tr8 sm q8 hsm => ?_
    refine WEnds.bind T (WalkQuietly.lift (Quietly.list _ fun _ => SymForm.evaluate_quiet _ _))
      (WEnds.lift Ends.any) fun u9 tr9 vs q9 _ => ?_
    refine WEnds.bind T (WalkQuietly.lift (dot_quiet _ _)) (WEnds.lift (dot_scaled T fun v mv =>
      (hfp v mv).quiet T (((qu.trans q7).trans q8).trans q9))) fun u10 tr10 d q10 hd' => ?_
    refine WEnds.bind T (WalkQuietly.lift (Val.add_quiet _ _))
      (WEnds.lift (Ends.add T (hsm.quiet T (q9.trans q10)) hd')) fun u11 tr11 a q11 ha' => ?_
    refine WEnds.bind T (WalkQuietly.lift (Val.mul_quiet _ _)) (WEnds.lift (Ends.mul T
      ((hw4.quiet T (q5.trans q)).array i |>.quiet T ((((q7.trans q8).trans q9).trans q10).trans q11)) ha'))
      fun u12 tr12 b q12 hb' => ?_
    exact WEnds.bind T (WalkQuietly.lift (Val.add_quiet _ _)) (WEnds.lift (Ends.add T
      (hterm.quiet T (((((q7.trans q8).trans q9).trans q10).trans q11).trans q12)) hb')) fun u13 tr13 c q13 hc =>
        WEnds.pure hc
  dsimp only at hterm6 ⊢
  have qa : Quiet u3 u6 := (q4.trans q5).trans q6
  refine Steps.bind (Steps.lift (assert_fenced ?_ hterm6.ofTable (hcl.quiet T qa).ofTable)) fun u7 tr7 _ le7 _ => ?_
  · rcases Nat.eq_zero_or_pos n with rfl | pos
    · cases e1 : term.cells with
      | some z => exact .inl ⟨z,e1,(hterm6 z e1).2 rfl⟩
      | none =>
        cases e2 : claim.cells with
        | some z => exact .inr (.inl ⟨z,e2,((hcl.quiet T qa) z e2).2 rfl⟩)
        | none => exact .inr (.inr ⟨rfl,rfl⟩)
    · exact .inr (.inl ((fresh pos).alone.quiet qa))
  exact Steps.pure fun r mr => ⟨fun v mv => (((hrows r mr).1 v mv).quiet F q6).fenced_grow le7,
    fun v mv => (((hrows r mr).2 v mv).quiet T q6).ofTable.fenced_grow le7⟩

/-- The bus balance and the table sumcheck of the walk keep the reach from `s₀`. The steps after them see a fenced bus
point and fenced rows. The hypotheses `len` and `hd` are those of `tableU_steps`. -/
theorem busTablesU_steps (l : Spec.Verifier.Layout) (counts : Counts) (placements : Placements)
    (rows : List (List Val)) {β : Type} {k : BusResult → List TableEvaluations → Walk β} {R : Builder → β → Prop}
    (len : counts.heights.length ≤ Spec.Verifier.tables.length)
    (hdepth : Marks (Fenced old s₀.parent.size) s counts.stacking.depth.entries)
    (hh : ∀ h ∈ counts.heights, Marks (Fenced old s₀.parent.size) s h.entries)
    (hd : ∀ h ∈ counts.heights, OneHot.Distinct h)
    (hk : ∀ u tr' bus ev, s.parent.size ≤ u.parent.size → Marks (Fenced old s₀.parent.size) u bus.point →
      (∀ r ∈ ev, Marks (Fenced old s₀.parent.size) u r.1 ∧ Marks (Fenced old s₀.parent.size) u r.2) →
      Steps old s₀ u tr' (k bus ev) R) :
    Steps old s₀ s tr (do
      let bus ← verifyBusBalance l counts placements rows
      let nc := (Spec.Verifier.tables.map (·.nConstraints)).sum
      let xi ← powers (← Transcript.sample) (nc + 3)
      let (cp, fp) := xi.splitAt nc
      let ev ← Universal.tableSumcheck Spec.Verifier.tables counts bus.forms cp fp bus.point (← dot fp bus.totals)
      k bus ev) R := by
  have T := tableU_mark old s₀.parent.size ((counts.heights.map OneHot.high).foldl max 0 = 0)
  have o : ∀ u : Builder, s₀.parent.size ≤ u.parent.size → FencedOk old s₀.parent.size u ∧ True :=
    fun u le => ⟨fencedOk old u le,trivial⟩
  refine Steps.bind (busU_steps l counts placements rows hdepth) fun u1 tr1 bus le1 hpt => ?_
  simp only [List.splitAt_eq]
  refine Steps.bind (Steps.markQ Transcript.sample_quiet o (sample_scaler T)) fun u2 tr2 beta le2 ⟨q2,hbeta⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.markQ (powers_quiet _ _) o (powers_scalers T hbeta _)))
    fun u3 tr3 xi le3 ⟨q3,all,tail⟩ => ?_
  have ncPos : 1 ≤ (Spec.Verifier.tables.map (·.nConstraints)).sum := by decide
  have fp : ∀ v ∈ xi.drop (Spec.Verifier.tables.map (·.nConstraints)).sum,
      Scaler (TableU old s₀.parent.size ((counts.heights.map OneHot.high).foldl max 0 = 0)) u3 v := fun v hv =>
    tail v (List.mem_of_mem_drop (i := (Spec.Verifier.tables.map (·.nConstraints)).sum - 1)
      (by simpa only [List.drop_drop,Nat.add_sub_of_le ncPos] using hv))
  refine Steps.bind (Steps.lift (BSteps.markQ (dot_quiet _ _) o (dot_scaled T fp))) fun u4 tr4 target le4 ⟨q4,ht⟩ => ?_
  refine Steps.bind (tableU_steps _ counts bus.forms len
    (fun h m => (hh h m).fenced_grow (by omega)) hd (hpt.fenced_grow (by omega))
    (fun v m => (all v (List.mem_of_mem_take m)).quiet T q4) (fun v m => (fp v m).quiet T q4) ht)
    fun u5 tr5 ev le5 hev => hk u5 tr5 bus ev (by omega) (hpt.fenced_grow (by omega)) hev

end

end VerifierCircuit.Proof.Pins.Front
