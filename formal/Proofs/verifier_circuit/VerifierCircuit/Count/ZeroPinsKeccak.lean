module

public import VerifierCircuit.Count.ZeroPinsSteps
public import VerifierCircuit.Proof.AsmUBase
public import VerifierCircuit.Proof.FinishWhirUProductRecorded
public import VerifierCircuit.Proof.ComposePinsUWalk
import Batteries.Control.Lemmas

/-! # The copy class of word 0 in the Keccak reduction

Each check compares its result with a claim on three separate nonzero words. The first claim and the next
layer's claim start with a transcript scalar. The local and slot sumchecks end with an active round.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal Proof Proof.Pins
open Proof.Pins.Front
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

section
variable {s t : Builder} {tr : Transcript}

private def NonzeroLimbs (v : Val) : Prop := ∀ x, v.cells = some x → ∀ i : Fin 3, x[i] ≠ 0

private theorem add_three {n : Nat} {a b v : Val} (pos : 0 < n) (st : PinState s)
    (run : (a.add b).run s = some (v,t)) (read : a.cells = some (trip n) ∨ b.cells = some (trip n)) :
    NonzeroLimbs v := by
  intro x hx i
  have keep (e : some x = some (trip n)) : x[i] ≠ 0 := by
    rw [Option.some.inj e,trip_get]; word_omega
  cases ha : a.cells with
  | none =>
    obtain ⟨rfl,_⟩ := add_none_left run ha
    exact keep (hx.symm.trans (read.resolve_left (by simp [ha])))
  | some p =>
    cases hb : b.cells with
    | none =>
      obtain ⟨rfl,_⟩ := add_none_right run hb
      exact keep (hx.symm.trans (read.resolve_right (by simp [hb])))
    | some q =>
      rcases add_run run ha hb with ⟨_,h,_⟩ | ⟨_,d,hd,h⟩
      · rw [h] at hx; cases hx
      rw [h] at hx; cases hx
      have ext : (inK p && inK oneExt && inK q) = false := by
        simp only [ha,hb,Option.some.injEq] at read
        rcases read with rfl | rfl <;> simp [inK,trip]
      simp only [gate,StateT.run_bind,StateT.run_get,pure_bind,ext,Bool.false_eq_true,↓reduceIte] at hd
      obtain ⟨⟨_,_⟩,alloc,done⟩ := Option.bind_eq_some_iff.mp hd
      cases done
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (st.size ▸ Nat.lt_trans Nat.zero_lt_one st.base)
        (free_vector_range alloc _ (by simp)).1)

private theorem bindQuiet {α β : Type} {f : Walk α} {k : α → Walk β}
    {P : Builder → α → Prop} {R : Builder → β → Prop} (qf : WalkQuietly f)
    (hf : WEnds (fun _ => True) s tr f P)
    (hk : ∀ u tr' x, Quiet s u → P u x → WEnds ZeroPins u tr' (k x) R) :
    WEnds ZeroPins s tr (f >>= k) R := by
  intro y tr' t run st z g
  obtain ⟨x,tr1,u,h1,h2⟩ := walk_bind run
  have q := qf tr h1 st.size
  obtain ⟨g1,hx⟩ := hf _ _ _ h1 st trivial g
  exact hk u tr1 x q hx _ _ _ h2 (q.state st) (z.quiet st q) g1

private theorem readCheck {α β : Type} {n : Nat} {f : List Val → Build α} {k : List Val → α → Walk β}
    {R : Builder → β → Prop} {target : Val} (value : α → Val) (qf : ∀ xs, Quietly (f xs))
    (al : AloneVal s target) (nz : NonzeroLimbs target)
    (hk : ∀ u tr' xs a, s.parent.size ≤ u.parent.size → Marks Bound u xs →
      (0 < n → ∃ m, 0 < m ∧ xs[0]! = Front.three m) → WEnds ZeroPins u tr' (k xs a) R) :
    WEnds ZeroPins s tr (do
      let xs ← Transcript.nextScalars n
      let a ← f xs
      (value a).assertEq target
      k xs a) R := by
  intro y tr' t run st z g
  obtain ⟨xs,tr1,s1,h1,k1⟩ := walk_bind run
  obtain ⟨a,tr2,s2,h2,k2⟩ := walk_bind k1
  obtain ⟨⟨⟩,tr3,s3,h3,k3⟩ := walk_bind k2
  obtain ⟨r2,e2⟩ := lift_run h2
  obtain ⟨r3,e3⟩ := lift_run h3
  subst tr3 tr2
  obtain ⟨ns,rfl,len,_,bounds,q1,eq⟩ := nextScalars_run h1 st
  have q2 := qf _ r2 (q1.values st.size)
  have q := q1.trans q2
  have st2 := q.state st
  have st3 := assertEq_state r3 st2 (.inr ((al.quiet q).fresh st2))
  obtain ⟨x,hx,ax⟩ := al.quiet q
  have z3 := ZeroPins.assertEq_plain r3 (z.quiet st q) st2 (.inr ⟨x,hx,PlainCells.of_alone ax (nz x hx)⟩)
  have le := assertEq_size r3 st2
  refine hk s3 tr1 _ a (q.size.trans le) ?_ ?_ _ _ _ k3 st3 z3 (eq.trans g)
  · have h := (nextScalars_marked bound_mark n _ _ _ h1 st trivial g).2
    exact fun v m => ((h v m).quiet bound_mark q2).bound_grow le
  · intro pos
    have h : 0 < ns.length := by simpa [len] using pos
    rw [getElem!_pos _ _ (by simpa using h),List.getElem_map]
    exact ⟨_,Nat.lt_of_lt_of_le (Nat.lt_trans Nat.zero_lt_one st.base) (bounds _ (List.getElem_mem h)).1,rfl⟩

private theorem lastRound {v : Val} {n : Nat} (hc : Marked Bound s v) :
    WEnds (fun _ => True) s tr (sumcheckRound n v none) fun t p =>
      AloneVal t p.2 ∧ NonzeroLimbs p.2 := by
  intro p tr' t run st _ g
  obtain ⟨cs,tr1,s1,h1,k1⟩ := walk_bind run
  obtain ⟨r,tr2,s2,h2,k2⟩ := walk_bind k1
  obtain ⟨y,tr3,s3,h3,k3⟩ := walk_bind k2
  cases k3
  obtain ⟨hpoly,rfl⟩ := lift_run h3
  obtain ⟨g',al,_⟩ := round_fresh h1 h2 hpoly st g hc
  refine ⟨g',al,?_⟩
  have q1 := Transcript.sumcheckRoundPoly_quiet _ _ _ tr h1 st.size
  have st2 := (Transcript.sample_quiet _ h2 (q1.values st.size)).state (q1.state st)
  unfold Transcript.sumcheckRoundPoly at h1
  obtain ⟨c,_,_,read,k⟩ := walk_bind h1
  obtain ⟨rfl,_⟩ := nextScalar_run read st
  iterate 3 obtain ⟨_,_,_,_,k⟩ := walk_bind k
  cases k
  rw [polyEval_cons] at hpoly
  obtain ⟨a,u,ha,rest⟩ := build_bind hpoly
  obtain ⟨m,w,hm,add⟩ := build_bind rest
  have qa := polyEval_quiet _ _ ha st2.size
  have qm := Val.mul_quiet _ _ hm (qa.values st2.size)
  exact add_three (Nat.lt_trans Nat.zero_lt_one st.base) ((qa.trans qm).state st2) add (.inr rfl)

private theorem targetWords {v : Val} {count : Nat} {sels : List Val}
    (hv : Marked Bound s v) (hs : Marks Bound s sels) (last : sels.getLast? = some (.constant 1)) :
    WEnds (fun _ => True) s tr (switchedSumcheck v count (sels.map fun sel => (sel,none))) fun t p =>
      AloneVal t p.2 ∧ NonzeroLimbs p.2 := by
  obtain ⟨init,rfl⟩ := List.getLast?_eq_some_iff.mp last
  rw [List.map_append,switchedSumcheck_append]
  refine WEnds.bind bound_mark (switchedSumcheck_quiet _ _ _) (switchedSumcheck_marked bound_mark hv ?_)
    fun u tr' ⟨pt,x⟩ _ hx => ?_
  · intro r mr
    obtain ⟨sel,m,rfl⟩ := List.mem_map.mp mr
    exact ⟨hs sel (List.mem_append_left _ m),fun _ e => by cases e⟩
  simp only [List.map_cons,List.map_nil,switchedSumcheck_cons,switched_one,switchedSumcheck_nil,pure_bind,bind_assoc]
  exact WEnds.bind bound_mark (by unfold sumcheckRound; repeat quiet_step) (lastRound hx.2)
    fun _ _ ⟨_,_⟩ _ h => WEnds.pure h

private theorem localTarget {v : Val} (hv : Marked Bound s v) :
    WEnds (fun _ => True) s tr (sumcheck v 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun t p =>
      AloneVal t p.2 ∧ NonzeroLimbs p.2 := by
  rw [← switchedSumcheck_ones,List.map_replicate]
  have h := targetWords (tr := tr) (count := 4) hv (Marks.constants LeanVM.Protocol.Verifier.keccakLocalBits 1) (by
                                                                                                                  decide)
  rw [List.map_replicate] at h
  exact h

private theorem outputWords {mu pt ts lp lanes slices : List Val} {beta : Val}
    (h : ∃ n, 0 < n ∧ ts[0]! = Front.three n) :
    Ends (fun _ => True) s (layerOutput mu pt ts lp lanes slices beta) fun _ c => NonzeroLimbs c.value := by
  obtain ⟨n,pos,e⟩ := h
  unfold layerOutput
  rw [e]
  refine Ends.bind bound_mark (by unfold nextLanes layerCombine; repeat quiet_step) Ends.any fun _ _ _ _ => ?_
  refine Ends.bind bound_mark (R := fun _ v => NonzeroLimbs v) (by unfold layerCombine; repeat quiet_step)
    ?_ fun _ _ _ hv => Ends.pure hv
  unfold layerCombine
  iterate 3
    refine Ends.bind bound_mark (by first | apply Val.mul_quiet | apply Val.add_quiet) Ends.any fun _ _ _ _ => ?_
  exact fun _ _ run st _ => add_three pos st run (.inl rfl)

private theorem localCheck (ws : KeccakGkr.Weights) (mu pt lp : List Val) (k : Val) {target : Val}
    (al : AloneVal s target) (nz : NonzeroLimbs target) :
    WEnds ZeroPins s tr (localLayerWalk ws mu pt lp k target) fun t c => ZeroPins t ∧ NonzeroLimbs c.value := by
  unfold localLayerWalk
  refine readCheck LayerLocal.value (fun _ => by unfold localCells chiCells; repeat quiet_step) al nz
    fun _ _ ts a _ _ ht => ?_
  refine bindQuiet Transcript.sample_quiet (sample_scaler bound_mark) fun u' tr'' beta _ _ => ?_
  apply WEnds.lift
  intro c t run st z
  have q : Quietly (layerOutput mu pt ts lp a.lanes a.slices beta) := by
    unfold layerOutput nextLanes layerCombine; repeat quiet_step
  exact ⟨z.quiet st (q run st.size),outputWords (ht (by decide)) _ _ run st trivial⟩

private theorem layerZero (height : OneHot) (h step : Nat) {c : KeccakGkr.Claim}
    (hh : Marks Bound s height.entries) (hp : Marks Bound s c.point)
    (al : AloneVal s c.value) (nz : NonzeroLimbs c.value) :
    WEnds ZeroPins s tr (Universal.KeccakGkr.verifyLayer height h step c) fun t c' =>
      ZeroPins t ∧ NonzeroLimbs c'.value := by
  rw [verifyLayerU_grouped]
  unfold groupedLayerU switchedRoundLayer
  refine readCheck id (fun _ => by unfold layerHead projectionCells iotaCells; repeat quiet_step) al nz
    fun _ _ _ _ le hprod _ => ?_
  refine bindQuiet Transcript.sample_quiet (sample_scaler bound_mark) fun u1 _ r q1 hr => ?_
  refine bindQuiet (by repeat quiet_step) (WEnds.lift (layerPoint_marked bound_mark hr.2)) fun u2 _ p q2 hpt => ?_
  refine bindQuiet (by repeat quiet_step) (WEnds.lift Ends.any) fun u3 _ mu q3 _ => ?_
  refine bindQuiet (by repeat quiet_step) (WEnds.lift Ends.any) fun u4 _ k q4 _ => ?_
  have q := (q1.trans q2).trans (q3.trans q4)
  refine bindQuiet (by repeat quiet_step) (WEnds.lift (polyEval_marked bound_mark (hprod.quiet bound_mark q)
    (hpt.quiet bound_mark (q3.trans q4)))) fun u5 _ start q5 hs => ?_
  have le5 := le.trans (q.trans q5).size
  refine bindQuiet (by repeat quiet_step) (WEnds.lift (KeccakGkr.activeRounds_marked bound_mark
    (fun v m => (hh v m).bound_grow le5) _ _)) fun u6 _ sels q6 ⟨hsel,_⟩ => ?_
  refine bindQuiet (switchedSumcheck_quiet _ _ _) (switchedSumcheck_marked bound_mark
    (hs.quiet bound_mark q6) ?_) fun _ _ ⟨pt,v⟩ _ hv => ?_
  · intro r mr
    obtain ⟨m1,m2⟩ := List.of_mem_zip mr
    refine ⟨hsel _ m1,fun x hx => ?_⟩
    obtain ⟨p,mp,e⟩ := List.mem_map.mp (hx ▸ m2)
    cases Option.some.inj e
    exact (hp _ mp).bound_grow (le5.trans q6.size)
  exact bindQuiet (sumcheck_quiet _ _ _) (localTarget hv.2) fun _ _ ⟨lp,_⟩ _ ⟨al',nz'⟩ =>
    localCheck _ _ _ _ _ al' nz'

private theorem slotZero (height : OneHot) (h : Nat) (c first : KeccakGkr.Claim) (inst ins : List Val)
    {committed iv : Val} (hh : Marks Bound s height.entries) (hc : Marked Bound s c.value)
    (hcm : Marked Bound s committed) (hiv : Marked Bound s iv) :
    WEnds ZeroPins s tr (slotWalkU height h c first inst ins committed iv) fun t _ => ZeroPins t := by
  unfold slotWalkU
  refine bindQuiet Transcript.sample_quiet (sample_scaler bound_mark) fun u1 _ gamma q1 hg => ?_
  refine bindQuiet (P := fun t v => Marked Bound t v) (by unfold layerCombine; repeat quiet_step)
    ?_ fun u2 _ v q2 hv => ?_
  · simp only [layerCombine,liftM_bind]
    exact combine_marked bound_mark hg.2 (hc.quiet bound_mark q1) (hcm.quiet bound_mark q1) (hiv.quiet bound_mark q1)
  refine bindQuiet (by repeat quiet_step) (WEnds.lift (KeccakGkr.activeRounds_marked bound_mark
    (hh.quiet bound_mark (q1.trans q2)) _ _)) fun _ _ sels q3 ⟨hsel,mask,e⟩ => ?_
  refine bindQuiet (switchedSumcheck_quiet _ _ _) (targetWords (hv.quiet bound_mark q3) hsel ?_)
    fun _ _ ⟨pt,target⟩ _ ⟨al,nz⟩ => ?_
  · rw [e,List.getLast?_append,List.getLast?_replicate]; rfl
  refine readCheck id (fun _ => by unfold sliceTerminal sliceProducts sliceTerm; repeat quiet_step) al nz
    fun _ _ _ _ _ _ _ => ?_
  rintro _ _ _ ⟨⟩ _ z g
  exact ⟨g,z⟩

private theorem firstClaim {old : List Word} {n : Nat} {u : Builder} {tr' : Transcript}
    {inst out segment : List Val} {ov committed : Val} {c : KeccakGkr.Claim}
    (hi : Marks (Fenced old n) s inst) (ho : Marks (Fenced old n) s out)
    (hs : Marks (Fenced old n) s segment) (hov : Marked (Fenced old n) s ov)
    (st : PinState s) (o : FencedOk old n s) (g : tr.sponge.ground = none)
    (read : (Transcript.nextScalar.run tr).run s = some ((committed,tr'),u))
    (run : (firstCells inst out segment ov committed).run u = some (c,t)) :
    tr'.sponge.ground = none ∧ Quiet s t ∧ Marked Bound t committed ∧ ClaimOkU old n t c ∧ NonzeroLimbs c.value := by
  have F := fenced_mark old n
  obtain ⟨g',cm⟩ := nextScalar_marked F _ _ _ read st o g
  obtain ⟨rfl,big,al,q,_⟩ := nextScalar_run read st
  have M := F.and (off_mark (· ≠ s.parent.size))
  have up : Up (· ≠ s.parent.size) u := by
    have := st.base
    exact ⟨by word_omega,fun w hw => by word_omega⟩
  have off {v : Val} (hv : Marked (Fenced old n) s v) :
      Marked (fun u x => Fenced old n u x ∧ Off (· ≠ s.parent.size) u x) u v :=
    fun x hx => ⟨F.quiet q (hv x hx),fun i => Nat.ne_of_lt ((hv x hx).2 i)⟩
  obtain ⟨seg,u1,h1,k1⟩ := build_bind run
  obtain ⟨sv,u2,h2,k2⟩ := build_bind k1
  obtain ⟨v,u3,h3,k3⟩ := build_bind k2
  obtain ⟨mu,u4,h4,done⟩ := build_bind k3
  cases done
  have st0 := q.state st
  have o0 := F.ok_quiet q o
  have q1 := eqKernel_quiet _ h1 st0.size
  have q2 := Val.mul_quiet _ _ h2 (q1.values st0.size)
  have q12 := q1.trans q2
  have q3 := Val.add_quiet _ _ h3 (q12.values st0.size)
  have q03 := q.trans (q12.trans q3)
  have q4 := eqKernel_quiet _ h4 (q03.values st.size)
  have hseg := eqKernel_marked M (fun v m => off (hs v m)) _ _ h1 st0 ⟨o0,up⟩
  have hsv := mul_marked M h2 (q1.state st0) (M.ok_quiet q1 ⟨o0,up⟩) (hseg.get _) ((off hov).quiet M q1)
  have st2 := q12.state st0
  have av := (add_alone_left h3 st2 rfl (al.quiet q12) fun x hx =>
    Off.ne (y := trip s.parent.size) (hsv.right x hx)).1
  have hv := add_marked F h3 st2 (F.ok_quiet q12 o0) (cm.quiet F q12) hsv.left
  have q04 := q03.trans q4
  refine ⟨g',q04,cm.right.quiet bound_mark ((q12.trans q3).trans q4),
    ⟨av.quiet q4,hv.quiet F q4,?_,?_,ho.quiet F q04⟩,add_three (Nat.lt_trans Nat.zero_lt_one st.base) st2 h3 (.inl rfl)⟩
  · exact eqKernel_marked F (fun x m => (hi x (List.mem_of_mem_take m)).quiet F q03)
      _ _ h4 (q03.state st) (F.ok_quiet q03 o)
  · intro x m
    rcases List.mem_append.mp m with m | m
    · exact (hi _ (List.mem_of_mem_drop m)).quiet F q04
    · exact (hs _ m).quiet F q04

end

/-- The Keccak reduction preserves the copy class invariant of word 0 for fenced inputs and height entries. -/
theorem keccakU_zero {old : List Word} {s₀ s : Builder} {tr : Transcript} (height : OneHot) (h : Nat)
    {inst out inputs : List Val} {ov iv : Val}
    (hh : Marks (Fenced old s₀.parent.size) s height.entries) (hi : Marks (Fenced old s₀.parent.size) s inst)
    (ho : Marks (Fenced old s₀.parent.size) s out) (hov : Marked (Fenced old s₀.parent.size) s ov)
    (hiv : Marked (Fenced old s₀.parent.size) s iv) :
    ZKeeps old s₀ s tr (Universal.KeccakGkr.verifyKeccak height h inst out ov inputs iv) := by
  rw [verifyKeccakU_grouped]
  unfold groupedKeccakU
  refine ZKeeps.bind (Steps.calm (Calm.guard _)) (ZKeeps.calm (Calm.guard _)) fun u tr0 _ _ q0 => ?_
  intro result tr' t run r g z
  obtain ⟨segment,tr1,s1,h1,k1⟩ := walk_bind run
  obtain ⟨committed,tr2,s2,h2,k2⟩ := walk_bind k1
  obtain ⟨first,tr3,s3,h3,k3⟩ := walk_bind k2
  obtain ⟨c,tr4,s4,h4,k4⟩ := walk_bind k3
  have F := fenced_mark old s₀.parent.size
  have q1 := Transcript.samples_quiet _ tr0 h1 r.state.size
  have o := fencedOk old u r.size
  obtain ⟨g1,hseg⟩ := samples_scaler F _ _ _ _ h1 r.state o g
  obtain ⟨hf,rfl⟩ := lift_run h3
  have q01 := q0.trans q1
  obtain ⟨g3,q13,hcm,hfirst,nz⟩ := firstClaim (hi.quiet F q01) (ho.quiet F q01) (fun v m => (hseg v m).2)
    (hov.quiet F q01) (q1.state r.state) (F.ok_quiet q1 o) g1 h2 hf
  have q := q1.trans q13
  have hh3 := hh.quiet F (q0.trans q)
  have layers : Steps old s₀ s3 tr3
      ((List.range LeanVM.Protocol.Verifier.keccakDepth).foldlM
        (fun c step => Universal.KeccakGkr.verifyLayer height h step c) first)
      (fun t c => ClaimOkU old s₀.parent.size t c ∧ ZeroPins t ∧ NonzeroLimbs c.value) := by
    refine Steps.fold ⟨hfirst,z.quiet r.state q,nz⟩ fun b trb claim step _ le ⟨hc,zb,nzb⟩ => ?_
    have hb := hh3.fenced_grow le
    exact (keccakLayerU_steps height h step hb hc).with fun _ _ _ run st g =>
      (layerZero height h step (fun v m => (hb v m).right)
        (fun v m => (hc.2.2.2.1 v m).right) hc.1 nzb _ _ _ run st zb g).2
  obtain ⟨r4,le4,g4,hc,z4,_⟩ := layers _ _ _ h4 (r.trans (Reach.of_quiet q r.state)) g3
  exact (slotZero height h c first inst inputs (fun v m => (hh3 v m).right.bound_grow le4) hc.2.1.right
    (hcm.bound_grow le4) (hiv.right.bound_grow ((q0.trans q).size.trans le4)) _ _ _ k4 r4.state z4 g4).2

end VerifierCircuit.Count
