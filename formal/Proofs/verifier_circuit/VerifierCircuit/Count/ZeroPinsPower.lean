module

public import VerifierCircuit.Count.ZeroPinsPlacements
import VerifierCircuit.Proof.FinishWhirUFinalRound
import VerifierCircuit.Proof.LeafClaimsRecords
import VerifierCircuit.Proof.SizesUAnnouncedClaimsStack
import VerifierCircuit.Proof.SizesUStackingRuns
import LeanPcs.Field
import Batteries.Control.Lemmas
import Mathlib.Data.List.SplitBy

/-! # The powers of the blocks checked by placements

The one-hot entries, masks and span powers stay in the base field. Each first limb is inherited
from an input or allocated by a gate. The three layouts keep this property for every block.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal Proof Proof.Pins Proof.Pins.Front
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private abbrev BaseList (vs : List Val) := ∀ v ∈ vs, PlacementPower v

section
variable {s : Builder} {a b v : Val}

private theorem PlacementPower.inK (h : PlacementPower v) : LeafClaims.InK v := by
  obtain ⟨⟨k,e⟩,cells⟩ := h
  exact ⟨fun d hd => (cells d hd).2,by rw [e]; exact ⟨rfl,rfl⟩⟩

private theorem of_inK (h : LeafClaims.InK v) (lo : ∀ d, v.cells = some d → d[0] ≠ 0) :
    PlacementPower v := by
  refine ⟨⟨v.offset.c0,?_⟩,fun d hd => ⟨lo d hd,h.1 d hd⟩⟩
  have ⟨h1,h2⟩ := h.2
  rw [← show (⟨v.offset.c0,v.offset.c1,v.offset.c2⟩ : E) = v.offset from rfl,h1,h2]
  rfl

private theorem base_zero : PlacementPower (.constant 0) := ⟨⟨0,rfl⟩,fun _ h => nomatch h⟩

private theorem base_one : PlacementPower (.constant 1) := ⟨⟨1,rfl⟩,fun _ h => nomatch h⟩

private theorem new_first {d : Ext} (ps : PinState s) (le : s.values.size ≤ d[0]) : d[0] ≠ 0 :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_trans Nat.zero_lt_one ps.base) (ps.size.le.trans le))

private theorem base_add (ha : PlacementPower a) (hb : PlacementPower b) :
    Ends (fun _ => True) s (a.add b) (fun _ => PlacementPower) := by
  intro v t run ps _
  refine of_inK ((ha.inK.add hb.inK).run ps.zero run).2 fun d hd => ?_
  rcases add_cases run with ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,_,_,_,_,_,e,_,le,_⟩
  · exact (ha.2 d (e.symm.trans hd)).1
  · exact (hb.2 d (e.symm.trans hd)).1
  · rw [e] at hd; cases hd
  · rw [e] at hd; cases hd; exact new_first ps le

private theorem base_mul (ha : PlacementPower a) (hb : PlacementPower b) :
    Ends (fun _ => True) s (a.mul b) (fun _ => PlacementPower) := by
  intro v t run ps _
  refine of_inK ((ha.inK.mul hb.inK).run ps.zero run).2 fun d hd => ?_
  rcases mul_cases run with ⟨e,_⟩ | ⟨_,_,e⟩ | ⟨_,_,e⟩ | ⟨_,e,le,_⟩
  · rw [e] at hd; cases hd
  · exact (ha.2 d (e.symm.trans hd)).1
  · exact (hb.2 d (e.symm.trans hd)).1
  · rw [e] at hd; cases hd; exact new_first ps le

private theorem base_mux (ha : PlacementPower a) (hb : PlacementPower b) :
    Ends (fun _ => True) s (mux a b (.constant 1)) (fun _ => PlacementPower) := by
  unfold mux
  split
  · exact Ends.pure hb
  split
  · exact Ends.pure base_one
  exact Ends.bind bound_mark (Val.add_quiet _ _) (base_add hb base_one) fun _ _ _ hd =>
    Ends.bind bound_mark (Val.mul_quiet _ _) (base_mul ha hd) fun _ _ _ hp => base_add hp base_one

private theorem base_mask {o : OneHot} (ho : BaseList o.entries) :
    Ends (fun _ => True) s o.mask (fun _ => BaseList) := by
  unfold OneHot.mask
  refine Ends.bind bound_mark (by repeat quiet_step)
    (Ends.fold bound_mark (R := fun _ (p : List Val × Val) => BaseList p.1 ∧ PlacementPower p.2)
      (fun _ _ => by repeat quiet_step) ⟨by simp [BaseList],base_zero⟩ fun _ ⟨mask,above⟩ x m _ h => ?_)
    fun _ ⟨mask,_⟩ _ h => Ends.pure fun v mv => ?_
  · have hx := ho x (List.mem_of_mem_drop (List.mem_reverse.mp m))
    refine Ends.bind bound_mark (Val.add_quiet _ _) (base_add h.2 hx) fun _ _ _ hw =>
      Ends.pure ⟨fun v mv => ?_,hw⟩
    rcases List.mem_cons.mp mv with rfl | m
    · exact hw
    · exact h.1 v m
  · rcases List.mem_append.mp mv with m | m
    · rw [List.eq_of_mem_replicate m]; exact base_one
    · exact h.1 v m

private theorem base_select {o : OneHot} {vs : List Val} (ho : BaseList o.entries) (hv : BaseList vs) :
    Ends (fun _ => True) s (o.select vs) (fun _ => PlacementPower) := by
  unfold OneHot.select
  refine Ends.bind bound_mark (Quietly.guard _) (Ends.guard _) fun _ _ _ _ => ?_
  cases vs with
  | nil => intro _ _ run; simp [Option.failure_eq_none] at run
  | cons first rest =>
  dsimp only
  split
  · exact Ends.pure (hv first List.mem_cons_self)
  refine Ends.bind bound_mark (by repeat first | apply OneHot.addTo_quiet | quiet_step)
    (Ends.fold bound_mark (R := fun _ (d : List (Val × Val)) => ∀ p ∈ d, PlacementPower p.1 ∧ PlacementPower p.2)
      (fun _ _ => OneHot.addTo_quiet _ _ _) (by simp) fun _ d ⟨entry,value⟩ m _ hd => ?_)
    fun _ d _ hd => ?_
  · intro d' t run ps _
    have he := ho entry (List.of_mem_zip m).1
    have hw := hv value (List.of_mem_zip m).2
    rcases addTo_cases run with ⟨_,rfl,_⟩ | ⟨pre,w,rest,w',rfl,hadd,rfl⟩
    · simpa only [List.forall_mem_append,List.forall_mem_singleton] using And.intro hd (And.intro hw he)
    · simp only [List.forall_mem_append,List.forall_mem_cons] at hd ⊢
      exact ⟨hd.1,⟨hw,base_add hd.2.1.2 he _ _ hadd ps trivial⟩,hd.2.2⟩
  · refine Ends.fold bound_mark (fun _ _ => by repeat quiet_step) base_zero fun _ _ ⟨x,y⟩ m _ ha => ?_
    have h := hd _ (List.mem_filter.mp m).1
    exact Ends.bind bound_mark (Val.mul_quiet _ _) (base_mul h.2 h.1) fun _ _ _ hp => base_add ha hp

private theorem base_power {o : OneHot} (ho : BaseList o.entries) (n : Nat) :
    Ends (fun _ => True) s (Universal.power o n) (fun _ => PlacementPower) := by
  refine base_select ho fun v m => ?_
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact ⟨⟨_,(LeanVM.Parameters.ofK_pow g _).symm⟩,fun _ h => nomatch h⟩

end

attribute [local instance] lexOrd

private def BaseKappa (k : Kappa) : Prop :=
  BaseList k.oneHot.entries ∧ BaseList k.mask ∧ PlacementPower k.step

private def BaseOrder (o : Order) : Prop :=
  (∀ (a : Source) k, o.kappas[a]? = some k → BaseKappa k) ∧
    ∀ (c : Source × Source) v, o.compared[c]? = some v → PlacementPower v

section
variable {s₀ s : Builder} {o : Order}

private theorem base_order {memory : OneHot} {heights : List OneHot} (sources : Std.TreeSet Source)
    (hm : BaseList memory.entries) (hh : ∀ h ∈ heights, BaseList h.entries) :
    BSteps [] s₀ s (Order.new memory heights sources) (fun _ => BaseOrder) := by
  unfold Order.new
  dsimp only
  refine BSteps.bind (BSteps.list (R := fun _ (p : Source × Kappa) => BaseKappa p.2) (fun _ h => h)
    fun _ ⟨source,offset⟩ _ _ => ?_) fun _ _ _ hk => BSteps.pure ⟨fun _ _ e => ?mem,fun _ _ e => by simp at e⟩
  case mem =>
    obtain ⟨_,m⟩ := ofList_mem e
    exact hk _ m
  dsimp only
  refine BSteps.bind (R := fun _ (h : OneHot) => BaseList h.entries) ?_ fun _ _ _ ho => ?_
  · split
    · intro x t run r
      obtain ⟨r',le,_⟩ := oneHot_steps _ _ _ _ _ run r
      refine ⟨r',le,fun v m => ?_⟩
      rw [oneHot_single run,List.mem_singleton] at m
      exact m ▸ base_one
    · split
      · rintro _ _ ⟨⟩ r
        exact ⟨r,Nat.le_refl _,hm⟩
      · intro x t run r
        obtain ⟨h,_,get,ret⟩ := build_bind run
        obtain ⟨e,rfl⟩ := option_run get
        cases ret
        exact ⟨r,Nat.le_refl _,hh h (List.mem_of_getElem? e)⟩
  exact BSteps.bind (BSteps.quiet (OneHot.mask_quiet _) (base_mask ho) trivial) fun _ _ _ mask =>
    BSteps.bind (BSteps.quiet (OneHot.select_quiet _ _) (base_power ho 1) trivial) fun _ _ _ step =>
      BSteps.pure ⟨ho,mask,step⟩

private theorem base_lift {f : Build Val} (ho : BaseOrder o) (q : Quietly f)
    (h : Ends (fun _ => True) s f (fun _ => PlacementPower)) :
    SSteps [] s₀ s o (StateT.lift f) fun _ v p => PlacementPower v ∧ BaseOrder p :=
  SSteps.lift ((BSteps.quiet q h trivial).mono fun _ _ hv => ⟨hv,ho⟩)

private theorem base_greater (a b : Source) (ho : BaseOrder o) :
    SSteps [] s₀ s o (Order.greater a b) fun _ v p => PlacementPower v ∧ BaseOrder p := by
  unfold Order.greater
  split
  · exact SSteps.pure ⟨base_zero,ho⟩
  apply SSteps.get
  split
  next g e => exact SSteps.pure ⟨ho.2 _ _ e,ho⟩
  apply SSteps.get
  refine SSteps.bind (SSteps.lookup ho) fun _ ⟨ka,ma,sa⟩ _ _ ⟨h1,ea,_⟩ => ?_
  dsimp only
  apply SSteps.get
  refine SSteps.bind (SSteps.lookup h1) fun _ kb _ _ ⟨h2,eb,_⟩ => ?_
  refine SSteps.bind (SSteps.list (fun _ => BaseOrder) (Q := fun _ => PlacementPower) (fun _ h => h) h2
    fun _ _ _ _ _ hp => ?_) fun _ _ _ _ ⟨below,h3⟩ => ?_
  · split
    · exact SSteps.option fun _ e => ⟨(ho.1 _ _ ea).2.1 _ (List.mem_of_getElem? e),hp⟩
    · exact SSteps.pure ⟨base_zero,hp⟩
  refine SSteps.bind (base_lift h3 (OneHot.select_quiet _ _) (base_select (h1.1 _ _ eb).1 below))
    fun _ g _ _ ⟨hg,h4⟩ => ?_
  refine SSteps.bind (SSteps.modify (Q := fun _ _ => BaseOrder) ⟨h4.1,fun c v e => ?_⟩)
    fun _ _ _ _ h5 => SSteps.pure ⟨hg,h5⟩
  rw [Std.TreeMap.getElem?_insert] at e
  split at e
  · cases e; exact hg
  · exact h4.2 c v e

private theorem base_layout (kappas : List Source) (ho : BaseOrder o) :
    SSteps [] s₀ s o (Order.layOut kappas) fun _ r p => (∀ b ∈ r.1, PlacementPower b.power) ∧ BaseOrder p := by
  unfold Order.layOut
  apply SSteps.get
  dsimp only
  refine SSteps.bind (SSteps.lookup ho) fun _ _ _ _ ⟨h1,_⟩ => ?_
  refine SSteps.bind (SSteps.lookup h1) fun _ groups _ _ ⟨h2,_⟩ => ?_
  refine SSteps.bind (SSteps.list (fun _ => BaseOrder) (Q := fun _ => PlacementPower) (fun _ h => h) h2
    fun _ ⟨a,n⟩ _ _ _ hp => ?_) fun _ spans _ _ ⟨hs,h3⟩ => ?_
  · dsimp only
    refine SSteps.bind (SSteps.lookup hp) fun _ _ _ _ ⟨hp',e,_⟩ => ?_
    exact base_lift hp' (OneHot.select_quiet _ _) (base_power (ho.1 _ _ e).1 n)
  refine SSteps.bind (SSteps.loop (R := fun _ (vs : Array Val) p => BaseList vs.toList ∧ BaseOrder p)
    ⟨by simp [BaseList],h3⟩ fun _ ⟨⟨a,n⟩,i⟩ powers _ _ _ ⟨hps,h4⟩ => ?_) fun _ powers _ _ ⟨hp,h5⟩ => ?_
  · dsimp only
    refine SSteps.bind (SSteps.fold (R := fun _ start p => PlacementPower start ∧ BaseOrder p) ⟨base_one,h4⟩
      fun _ start ⟨⟨⟨b,_⟩,span⟩,j⟩ _ m _ ⟨hst,h6⟩ => ?_) fun _ start _ _ ⟨hstart,h7⟩ => ?_
    · have hspan := hs span (List.of_mem_zip (List.fst_mem_of_mem_zipIdx (List.mem_filter.mp m).1)).2
      dsimp only
      have tail {u : Builder} {p : Order} {v : Val} (hv : PlacementPower v) (h : BaseOrder p) :
          SSteps [] s₀ u p (do
            let factor ← liftM (mux v span (.constant 1))
            liftM (start.mul factor) : StateT Order Build Val) fun _ w q => PlacementPower w ∧ BaseOrder q :=
        SSteps.bind (base_lift h (mux_quiet _ _ _) (base_mux hv hspan)) fun _ _ _ _ ⟨hm,h'⟩ =>
          base_lift h' (Val.mul_quiet _ _) (base_mul hst hm)
      split
      · exact SSteps.bind (base_greater a b h6) fun _ _ _ _ ⟨hg,h⟩ =>
          SSteps.bind (base_lift h (Val.add_quiet _ _) (base_add base_one hg)) fun _ _ _ _ ⟨hv,h'⟩ => tail hv h'
      · exact SSteps.bind (base_greater b a h6) fun _ _ _ _ ⟨hv,h⟩ => tail hv h
    refine SSteps.bind (SSteps.lookup h7) fun _ k _ _ ⟨h8,e,_⟩ => ?_
    refine SSteps.bind (SSteps.range (R := fun _ (q : Array Val × Val) p =>
        BaseList q.1.toList ∧ PlacementPower q.2 ∧ BaseOrder p) _ ⟨hps,hstart,h8⟩
      fun _ _ ⟨ps,pw⟩ _ _ ⟨hps',hpw,h9⟩ => ?_) fun _ _ _ _ ⟨h,_,h'⟩ => SSteps.pure ⟨h,h'⟩
    dsimp only
    refine SSteps.bind (base_lift h9 (Val.mul_quiet _ _) (base_mul hpw (ho.1 _ k e).2.2))
      fun _ _ _ _ ⟨hn,h10⟩ => SSteps.pure ⟨?_,hn,h10⟩
    change BaseList (ps.push pw).toList
    simpa only [BaseList,Array.toList_push,List.forall_mem_append,List.forall_mem_singleton] using And.intro hps' hpw
  refine SSteps.bind (SSteps.keep h5 (BSteps.calm (product_quiet _))) fun _ _ _ _ ⟨h6,_⟩ =>
    SSteps.pure ⟨fun b m => ?_,h6⟩
  obtain ⟨⟨⟨_,power⟩,_⟩,m',rfl⟩ := List.mem_map.mp m
  exact hp power (List.of_mem_zip (List.of_mem_zip m').1).2

end

private theorem checked_base {st : Stacking} {cols : List (Option Block)}
    (source : ∀ c ∈ cols, ∀ b ∈ c, PlacementPower b.power)
    (columns : List.Forall₂ (fun x c => c = x.1 ∨ (LeanVM.Protocol.Verifier.keccakSlot x.2).isSome) cols.zipIdx
                                         st.columns)
    (push : ∀ b ∈ st.sides[0], PlacementPower b.power) (count : ∀ b ∈ st.sides[1], PlacementPower b.power) :
    ∀ r ∈ checkedRuns st, ∀ b ∈ r, PlacementPower b.power := by
  intro r hr b hb
  obtain ⟨bs,m,h⟩ := List.mem_flatMap.mp hr
  have mb : b ∈ bs := by
    rw [← List.flatten_splitBy (fun a b => a.kappa == b.kappa) bs]
    exact List.mem_flatten.mpr ⟨r,h,hb⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · rw [checkedStack,List.partition_eq_filter_filter] at mb
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp mb
    obtain ⟨⟨c,j⟩,mc,e⟩ := List.mem_filterMap.mp (List.mem_of_mem_filter m)
    obtain ⟨b,rfl,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨x,hx,eq⟩ := forall₂_getElem? columns.flip (List.mem_zipIdx_iff_getElem?.mp mc)
    rw [List.getElem?_zipIdx,Option.map_eq_some_iff] at hx
    obtain ⟨a,ha,rfl⟩ := hx
    have hit : some b = a := eq.resolve_right (by simpa using (List.mem_filter.mp m).2)
    exact source _ (List.mem_of_getElem? ha) _ hit.symm
  · exact push b mb
  · exact count b mb

/-- Each block checked by placements has a base-field power with first word different from 0
when it has cells, provided the entries of the input one-hots do. -/
theorem stackingU_base {s t : Builder} {memory : OneHot} {heights : List OneHot} {l : LeanVM.Protocol.Verifier.Layout}
    {st : Stacking} (run : (Stacking.new memory heights l).run s = some (st,t)) (ps : PinState s)
    (hm : ∀ x ∈ memory.entries, PlacementPower x) (hh : ∀ o ∈ heights, ∀ x ∈ o.entries, PlacementPower x) :
    ∀ r ∈ checkedRuns st, ∀ b ∈ r, PlacementPower b.power := by
  unfold Stacking.new at run
  dsimp only at run
  obtain ⟨_,u0,hg,run⟩ := build_bind run
  obtain ⟨_,e⟩ := guard_run hg
  subst u0
  obtain ⟨o,u,ho,run⟩ := build_bind run
  obtain ⟨r0,_,h0⟩ := base_order (s₀ := s) _ hm hh _ _ ho (Reach.refl ps)
  obtain ⟨⟨_,_⟩,_,lay,run⟩ := build_bind run
  rw [StateT.run_bind] at lay
  obtain ⟨⟨stacked,_⟩,_,h1,lay⟩ := build_bind lay
  obtain ⟨r1,_,hs,o1⟩ := base_layout _ h0 _ _ h1 r0
  rw [StateT.run_bind] at lay
  obtain ⟨⟨push,_⟩,_,h2,lay⟩ := build_bind lay
  obtain ⟨r2,_,hp,o2⟩ := base_layout _ o1 _ _ h2 r1
  rw [StateT.run_bind] at lay
  obtain ⟨⟨count,_⟩,_,h3,lay⟩ := build_bind lay
  obtain ⟨_,_,hc,_⟩ := base_layout _ o2 _ _ h3 r2
  cases lay
  obtain ⟨_,_,_,run⟩ := build_bind run
  obtain ⟨_,_,_,run⟩ := build_bind run
  obtain ⟨_,_,_,run⟩ := build_bind run
  obtain ⟨cols,_,pops,run⟩ := build_bind run
  obtain ⟨_,_,_,run⟩ := build_bind run
  obtain ⟨_,_,_,run⟩ := build_bind run
  obtain ⟨_,_,columns,ret⟩ := build_bind run
  cases ret
  refine checked_base (cols := cols) ?_ ?_ hp hc
  · obtain ⟨⟨_,_⟩,popped,e⟩ := Option.map_eq_some_iff.mp (option_run pops).1
    cases e
    exact fun c m b hb => hs _ (mapM_next _ _ _ _ popped c m b hb)
  · refine mapM_run_forall₂ (fun x _ _ _ step => ?_) _ columns
    split at step
    · rename_i b e
      cases step; exact .inl e.symm
    · rename_i e
      cases h : LeanVM.Protocol.Verifier.keccakSlot x.2 with
      | none => rw [h] at step; cases step; exact .inl e.symm
      | some _ => exact .inr rfl

/-- Counts use the checked blocks of their stacking unchanged. -/
theorem countsU_power {s t : Builder} {memory rate : OneHot} {heights : List OneHot} {l :
                                                                                       LeanVM.Protocol.Verifier.Layout}
    {c : Counts} (run : (Counts.new memory heights rate l).run s = some (c,t)) (ps : PinState s)
    (hm : ∀ x ∈ memory.entries, PlacementPower x) (hh : ∀ o ∈ heights, ∀ x ∈ o.entries, PlacementPower x) :
    ∀ r ∈ checkedRuns c.stacking, ∀ b ∈ r, PlacementPower b.power := by
  unfold Counts.new at run
  obtain ⟨_,_,h,run⟩ := build_bind run
  obtain ⟨_,_,_,run⟩ := build_bind run
  obtain ⟨_,_,_,ret⟩ := build_bind run
  cases ret
  exact stackingU_base h ps hm hh

end VerifierCircuit.Count
