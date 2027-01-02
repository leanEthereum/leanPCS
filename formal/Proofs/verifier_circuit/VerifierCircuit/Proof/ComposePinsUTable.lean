module

public import VerifierCircuit.Proof.ComposePinsUForms
public import VerifierCircuit.Proof.ComposePinsUTableRound
public import VerifierCircuit.Proof.BusTableUCells
public import VerifierCircuit.Proof.SizesUClass
public import VerifierCircuit.Proof.FinishUAddressesStack

/-! # Pins of the table sumcheck of a range

The table sumcheck reads the masks of the heights and runs the switched sumcheck, which performs no join. A positive
height makes the last round active (`positive_of_layout`), so its claim is alone and new, and the check of the terminal
keeps the reach. The bus balance and the table sumcheck of the walk give a fenced bus point and fenced rows.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (Table)

/-- A table height with a positive low height and an entry. The real layout has one at Keccak. -/
def Positive (counts : Counts) : Prop := ∃ o ∈ counts.heights, 0 < o.low ∧ 0 < o.entries.length

theorem positive_of_layout {r : Universal.Range} {l : LeanVM.Protocol.Verifier.Layout} {code : List K}
    {s t : Builder} {tr tr' : Transcript} {counts : Counts} {rows : List (List Val)}
    (hr : r.layout code = some l)
    (run : ((Universal.readAnnounced l r).run tr).run s = some (((counts,rows),tr'),t)) :
    counts.heights.length = LeanVM.Protocol.Verifier.tables.length ∧ Positive counts := by
  have floor : 0 < r.low.tableLogHeights[LeanVM.Protocol.Verifier.opKeccak]! :=
    lt_of_lt_of_le (by decide) ((range_window hr).2.2.2.2 LeanVM.Protocol.Verifier.opKeccak (by decide)).1
  have ho := (readAnnouncedU_heights l r).run run
  exact ⟨by simpa using ho.length_eq.symm,ho.positive (t := LeanVM.Protocol.Verifier.opKeccak) (by decide) floor⟩


section
variable {old : List Word} {s₀ s : Builder} {tr : Transcript}

theorem select_marked (counts : Counts) (count : Nat)
    (len : counts.heights.length = count) (pos : Positive counts)
    (hh : ∀ h ∈ counts.heights, Marks (Fenced old s₀.parent.size) s h.entries) :
    BSteps old s₀ s (tableSelectors counts.heights count ((counts.heights.map OneHot.high).foldl max 0))
      fun t r => Quiet s t ∧ (∀ m ∈ r.1, Marks (Fenced old s₀.parent.size) t m) ∧
        Marks (Fenced old s₀.parent.size) t r.2 ∧ ∃ rest, r.2 = Val.constant 1 :: rest := by
  obtain ⟨o,ho,lo,ne⟩ := pos
  have hn : 0 < (counts.heights.map OneHot.high).foldl max 0 :=
    (lt_foldl_max _ 0 0).mpr (.inr ⟨o.high, List.mem_map_of_mem ho, by unfold OneHot.high; omega⟩)
  have F := fenced_mark old s₀.parent.size
  intro x t run r
  have first := (selectors_first _ _ _ hn len ⟨o,ho,lo⟩).run run
  suffices h : BSteps old s₀ s (tableSelectors counts.heights count ((counts.heights.map OneHot.high).foldl max 0))
      fun u z => Quiet s u ∧ (∀ m ∈ z.1, Marks (Fenced old s₀.parent.size) u m) ∧
        Marks (Fenced old s₀.parent.size) u z.2 by
    obtain ⟨rt,le,q,hb,ha⟩ := h x t run r
    exact ⟨rt,le,q,hb,ha,first⟩
  unfold tableSelectors
  refine BSteps.bind (BSteps.markQ (Quietly.list _ fun _ => OneHot.mask_quiet _) (fencedOk old)
      (Ends.list F (fun q h => h.quiet F q) (fun _ => OneHot.mask_quiet _) fun u h m q =>
        OneHot.mask_marked F ((hh h m).quiet F q))) fun u1 below le1 ⟨q1,hb⟩ => ?_
  have hb1 : ∀ m ∈ below, Marks (Fenced old s₀.parent.size) u1 m := hb
  refine BSteps.bind (BSteps.markQ
    (Quietly.list _ fun _ => by unfold activeCell; dsimp only; split <;> repeat quiet_step)
    (fencedOk old) (Ends.list F (R := fun t v => Marked (Fenced old s₀.parent.size) t v) (fun q h => h.quiet F q)
      (fun _ => by unfold activeCell; dsimp only; split <;> repeat quiet_step) fun u k _ q => ?_))
    fun u2 active le2 ⟨q2,ha⟩ => BSteps.pure ⟨q1.trans q2, fun m mm => (hb1 m mm).quiet F q2, ha⟩
  unfold activeCell
  dsimp only
  split
  · exact Ends.pure (Marked.constant 1)
  refine Ends.bind F (Quietly.list _ fun _ => Val.add_quiet _ _) (Ends.list F
      (R := fun t v => Marked (Fenced old s₀.parent.size) t v) (fun q h => h.quiet F q)
      (fun _ => Val.add_quiet _ _) fun u' x mx q' => Ends.add F (Marked.constant 1) ?_) fun u3 fs q3 hfs =>
        Ends.bind F (product_quiet _) (product_marked F hfs) fun u4 p q4 hp => Ends.add F (Marked.constant 1) hp
  obtain ⟨i,-,rfl⟩ := List.mem_map.mp mx
  exact Marks.getD (fun m mm => (hb1 m mm).quiet F (q.trans q')) i k

def tableAfter (tables : List Table) (busForms : Array (Array SymForm))
    (formPowers equalityPoint : List Val) (target : Val) (below : List (List Val)) (active : List Val) :
    Walk (List TableEvaluations) := do
  let inside := fun (table k : Nat) => below[table]!.getD k (.constant 0)
  let (challenges, claim) ← switchedSumcheck target 4 (active.reverse.map (·, none))
  let point := challenges.reverse
  let mut weights := Array.replicate tables.length (Val.constant 1)
  for ((challenge, active), k) in (point.zip active).zipIdx do
    let equality ← (← (Val.constant 1).add equalityPoint[k]!).add challenge
    let outside ← (← challenge.add (.constant 1)).add active
    for table in List.range tables.length do
      weights := weights.set! table (← weights[table]!.mul (← mux (inside table k) equality outside))
  let rows ← (tables.zip below).mapM fun (table, mask) => do
    let point ← Bus.masked point mask
    return (point, ← Transcript.nextScalars table.width)
  let mut terminal := Val.constant 0
  for ((_, xs), i) in rows.zipIdx do
    let vs ← liftM (busForms[i]!.toList.mapM (·.evaluate xs))
    terminal ← terminal.add (← weights[i]!.mul (← dot formPowers vs))
  terminal.assertEq claim
  return rows

theorem table_split (tables : List Table) (counts : Counts) (busForms : Array (Array SymForm))
    (fp eqPoint : List Val) (target : Val) :
    Universal.tableSumcheck tables counts busForms fp eqPoint target = (do
      let (below, active) ← liftM (tableSelectors counts.heights tables.length
        ((counts.heights.map OneHot.high).foldl max 0))
      tableAfter tables busForms fp eqPoint target below active) := by
  unfold Universal.tableSumcheck tableSelectors activeCell tableAfter
  simp only [liftM_bind, liftM_pure, bind_assoc, pure_bind]

theorem tableU_steps (tables : List Table) (counts : Counts) (busForms : Array (Array SymForm))
    {fp eqPoint : List Val} {target : Val} (len : counts.heights.length = tables.length)
    (pos : Positive counts)
    (hh : ∀ h ∈ counts.heights, Marks (Fenced old s₀.parent.size) s h.entries)
    (hp : Marks (Fenced old s₀.parent.size) s eqPoint)
    (hg : GridMarked (Fenced old s₀.parent.size) s busForms)
    (hfp : Marks (Fenced old s₀.parent.size) s fp)
    (ht : Marked (Fenced old s₀.parent.size) s target) :
    Steps old s₀ s tr (Universal.tableSumcheck tables counts busForms fp eqPoint target) fun t rows =>
      ∀ r ∈ rows, Marks (Fenced old s₀.parent.size) t r.1 ∧ Marks (Fenced old s₀.parent.size) t r.2 := by
  rw [table_split]
  have F := fenced_mark old s₀.parent.size
  refine Steps.bind (Steps.lift (select_marked counts _ len pos hh))
    fun u2 tr2 ⟨below,active⟩ le2 ⟨q2,hb1,ha,rest,first⟩ => ?_
  dsimp only at hb1 ha first
  unfold tableAfter
  have hr : ∀ r ∈ active.reverse.map (·, none), Marked (Fenced old s₀.parent.size) u2 r.1 ∧
      ∀ e, r.2 = some e → Marked (Fenced old s₀.parent.size) u2 e := by
    intro r m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    exact ⟨ha a (List.mem_reverse.mp ma),fun _ e => by cases e⟩
  refine Steps.bind ((Steps.markQ (switchedSumcheck_quiet _ _ _) (fencedOk old) (switchedSumcheck_marked F
      (ht.quiet F q2) hr)).with (R' := fun t x => GateOut u2.parent.size t x.2)
        fun x tr' t run st g => ?_)
    fun u3 tr3 ⟨challenges,claim⟩ le3 ⟨⟨q3,hch,hcl⟩,fresh⟩ => ?_
  · exact switchedSumcheck_fresh run st g (sel := Val.constant 1) (by simp [first]) (Ne.symm constant_one_ne_zero)
      (fun z hz => ((ht.quiet F q2) z hz).2)
      fun r m => ⟨fun z hz => ((hr r m).1 z hz).2,fun e he z hz => ((hr r m).2 e he z hz).2⟩
  dsimp only at hch hcl fresh ⊢
  refine Steps.bind (Steps.markQ (WalkQuietly.loop _ _ fun _ _ => by repeat quiet_step) (fencedOk old)
      (WEnds.loop F (R := fun t (w : Array Val) => Marks (Fenced old s₀.parent.size) t w.toList)
        (fun _ _ => by repeat quiet_step)
        (fun v hv => by rw [Array.toList_replicate] at hv; exact Marks.constants _ _ v hv)
        fun u tr' ⟨⟨x,a⟩,k⟩ w m q hw => ?_)) fun u4 tr4 weights le4 ⟨q4,hw4⟩ => ?_
  · have mx := List.of_mem_zip (List.fst_mem_of_mem_zipIdx m)
    have hx := (hch x (List.mem_reverse.mp mx.1)).quiet F q
    have hk : Marked (Fenced old s₀.parent.size) u eqPoint[k]! :=
      (hp.get k).quiet F ((q2.trans q3).trans q)
    have hav : Marked (Fenced old s₀.parent.size) u a :=
      (ha a mx.2).quiet F (q3.trans q)
    dsimp only
    refine WEnds.bind F (WalkQuietly.lift (Val.add_quiet _ _)) (WEnds.lift (Ends.add F (Marked.constant 1) hk))
      fun u5 tr5 e1 q5 he1 => ?_
    refine WEnds.bind F (WalkQuietly.lift (Val.add_quiet _ _)) (WEnds.lift (Ends.add F he1 (hx.quiet F q5)))
      fun u6 tr6 eq q6 heq => ?_
    refine WEnds.bind F (WalkQuietly.lift (Val.add_quiet _ _))
      (WEnds.lift (Ends.add F (hx.quiet F (q5.trans q6)) (Marked.constant 1))) fun u7 tr7 o1 q7 ho1 => ?_
    refine WEnds.bind F (WalkQuietly.lift (Val.add_quiet _ _))
      (WEnds.lift (Ends.add F ho1 (hav.quiet F ((q5.trans q6).trans q7)))) fun u8 tr8 outside q8 hout => ?_
    have q58 := ((q5.trans q6).trans q7).trans q8
    refine WEnds.bind F (WalkQuietly.loop _ _ fun _ _ => by repeat quiet_step)
      (WEnds.loop F (R := fun t (w : Array Val) => Marks (Fenced old s₀.parent.size) t w.toList)
        (fun _ _ => by repeat quiet_step) (hw.quiet F q58) fun u9 tr9 tb w9 _ q9 hw9 => ?_)
      fun u10 tr10 w' q10 hw10 => WEnds.pure hw10
    have hin : Marked (Fenced old s₀.parent.size) u9 (below[tb]!.getD k (.constant 0)) :=
      (Marks.getD (fun mk mm => (hb1 mk mm).quiet F (((q3.trans q).trans q58).trans q9)) tb k)
    refine WEnds.bind F (WalkQuietly.lift (mux_quiet _ _ _)) (WEnds.lift (mux_marked F hin
      (heq.quiet F (((q7.trans q8).trans q9))) (hout.quiet F q9))) fun u11 tr11 mv q11 hmv => ?_
    exact WEnds.bind F (WalkQuietly.lift (Val.mul_quiet _ _)) (WEnds.lift (Ends.mul F ((hw9.quiet F q11).array tb) hmv))
      fun u12 tr12 v q12 hv => WEnds.pure (Marks.set (hw9.quiet F (q11.trans q12)) hv tb)
  refine Steps.bind (Steps.markQ (WalkQuietly.list _ fun _ => (by repeat calm_step : Calm _).quiet) (fencedOk old)
      (WEnds.list F (R := fun t (r : List Val × List Val) =>
          Marks (Fenced old s₀.parent.size) t r.1 ∧ Marks (Fenced old s₀.parent.size) t r.2)
        (fun q h => ⟨h.1.quiet F q,h.2.quiet F q⟩) (fun _ => (by repeat calm_step : Calm _).quiet)
        fun u tr' ⟨tb,mask⟩ m q => ?_)) fun u5 tr5 rows le5 ⟨q5,hrows⟩ => ?_
  · have hpt : Marks (Fenced old s₀.parent.size) u challenges.reverse := fun v mv =>
      ((hch v (List.mem_reverse.mp mv))).quiet F (q4.trans q)
    have hmask : Marks (Fenced old s₀.parent.size) u mask :=
      (hb1 mask (List.of_mem_zip m).2).quiet F ((q3.trans q4).trans q)
    dsimp only
    refine WEnds.bind F (WalkQuietly.lift (Bus.masked_quiet _ _))
      (WEnds.lift (Bus.masked_marked F hpt hmask)) fun u' tr'' pt q' hpt' => ?_
    exact WEnds.bind F (Transcript.nextScalars_quiet _) (nextScalars_marked F _) fun u'' _ xs q'' hxs =>
      WEnds.pure ⟨hpt'.quiet F q'',hxs⟩
  refine Steps.bind (Steps.markQ (WalkQuietly.loop _ _ fun _ _ => (by repeat calm_step : Calm _).quiet) (fencedOk old)
      (WEnds.loop F (R := fun t v => Marked (Fenced old s₀.parent.size) t v)
        (fun _ _ => (by repeat calm_step : Calm _).quiet) (Marked.constant 0)
        fun u tr' ⟨⟨_,xs⟩,i⟩ term m q hterm => ?_)) fun u6 tr6 term le6 ⟨q6,hterm6⟩ => ?_
  · have hxs : Marks (Fenced old s₀.parent.size) u xs :=
      ((hrows _ (List.fst_mem_of_mem_zipIdx m)).2).quiet F q
    have qu : Quiet s u := (((q2.trans q3).trans q4).trans q5).trans q
    refine WEnds.bind F (WalkQuietly.lift (Quietly.list _ fun _ => SymForm.evaluate_quiet _ _))
      (WEnds.lift (Ends.list F (R := fun t v => Marked (Fenced old s₀.parent.size) t v)
        (fun q' h => h.quiet F q') (fun _ => SymForm.evaluate_quiet _ _)
        fun u' f mf q' => SymForm.evaluate_marked F ((hg.row i f mf).quiet F (qu.trans q')) (hxs.quiet F q')))
      fun u9 tr9 vs q9 hvs => ?_
    refine WEnds.bind F (WalkQuietly.lift (dot_quiet _ _))
      (WEnds.lift (dot_marked F (hfp.quiet F (qu.trans q9)) hvs)) fun u10 tr10 d q10 hd => ?_
    refine WEnds.bind F (WalkQuietly.lift (Val.mul_quiet _ _)) (WEnds.lift (Ends.mul F
      ((hw4.array i).quiet F (((q5.trans q).trans q9).trans q10)) hd)) fun u12 tr12 b q12 hb => ?_
    exact WEnds.bind F (WalkQuietly.lift (Val.add_quiet _ _)) (WEnds.lift (Ends.add F
      (hterm.quiet F ((q9.trans q10).trans q12)) hb)) fun u13 tr13 c q13 hc => WEnds.pure hc
  have qa : Quiet u3 u6 := (q4.trans q5).trans q6
  refine Steps.bind (Steps.lift (assert_fenced (.inr (.inl (fresh.alone.quiet qa))) hterm6 (hcl.quiet F qa)))
    fun u7 tr7 _ le7 _ => ?_
  exact Steps.pure fun r mr => ⟨((hrows r mr).1.quiet F q6).fenced_grow le7,
    ((hrows r mr).2.quiet F q6).fenced_grow le7⟩

theorem busTablesU_steps (counts : Counts) (balance : Walk BusResult)
    (hbus : Steps old s₀ s tr balance (BusMarks old s₀.parent.size))
    {β : Type} {k : BusResult → List TableEvaluations → Walk β} {R : Builder → β → Prop}
    (len : counts.heights.length = LeanVM.Protocol.Verifier.tables.length) (pos : Positive counts)
    (hh : ∀ h ∈ counts.heights, Marks (Fenced old s₀.parent.size) s h.entries)
    (hk : ∀ u tr' bus ev, s.parent.size ≤ u.parent.size → Marks (Fenced old s₀.parent.size) u bus.point →
      (∀ r ∈ ev, Marks (Fenced old s₀.parent.size) u r.1 ∧ Marks (Fenced old s₀.parent.size) u r.2) →
      Steps old s₀ u tr' (k bus ev) R) :
    Steps old s₀ s tr (do
      let bus ← balance
      let fp ← powers (← Transcript.sample) LeanVM.Protocol.Verifier.nTrees
      let ev ← Universal.tableSumcheck LeanVM.Protocol.Verifier.tables counts bus.forms fp bus.point
        (← dot fp bus.totals)
      k bus ev) R := by
  have F := fenced_mark old s₀.parent.size
  refine Steps.bind hbus fun u1 tr1 bus le1 ⟨hpt,hgrid,htot⟩ => ?_
  refine Steps.bind (Steps.markQ Transcript.sample_quiet (fencedOk old) (sample_scaler F))
    fun u2 tr2 beta le2 ⟨q2,hbeta⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.markQ (powers_quiet _ _) (fencedOk old) (powers_marked F hbeta.2 _)))
    fun u3 tr3 fp le3 ⟨q3,hfp⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.markQ (dot_quiet _ _) (fencedOk old)
    (dot_marked F hfp (htot.quiet F (q2.trans q3))))) fun u4 tr4 target le4 ⟨q4,ht⟩ => ?_
  have q := (q2.trans q3).trans q4
  refine Steps.bind (tableU_steps _ counts bus.forms len pos
    (fun h m => (hh h m).fenced_grow (by omega)) (hpt.quiet F q)
    (hgrid.quiet F q) (hfp.quiet F q4) ht)
    fun u5 tr5 ev le5 hev => hk u5 tr5 bus ev (by omega) (hpt.fenced_grow (by omega)) hev

end

end VerifierCircuit.Proof.Pins.Front
