module

public import VerifierCircuit.Proof.ComposePinsUCore
public import VerifierCircuit.Proof.ComposePinsUQuietPlace
public import VerifierCircuit.Proof.ComposePinsUSelectors
import LeanPcs.Field
import Batteries.Control.Lemmas

/-! # Pins of the bus GKR and the bus balance of a range

The children of a step read new alone words, so their first product is alone and the check against the claim keeps
the reach. A layer runs the switched sumcheck, which performs no join, and then the children. The root and each slot
of the GKR are switched steps whose selections keep a fenced state. The bus balance reads the bus selectors with no
join, so it returns a fenced point, fenced forms and fenced totals.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

section
variable {ok : Builder → Prop} {G : Builder → Ext → Prop} {s : Builder} {tr : Transcript}

/-- A scalar read with padding has cells. -/
theorem nextScalarOr_cells (padding : E) :
    WEnds ok s tr (Transcript.nextScalarOr padding) fun _ v => v.cells ≠ none := by
  intro v tr' t run st _ g
  obtain ⟨rfl,-,-,-,g'⟩ := nextScalarOr_run run st
  exact ⟨g'.trans g,by simp [three,Val.fromLimbs]⟩

/-- The padded reads of one tree are `n` marked values with cells. -/
theorem paddedReads_marked (M : Mark ok G) (value : Val) (n : Nat) (padding : E → Nat → E) :
    WEnds ok s tr (do let v ← liftM value.value; (List.range n).mapM fun k => Transcript.nextScalarOr (padding v k))
      fun t xs => Marks G t xs ∧ xs.length = n ∧ ∀ x ∈ xs, x.cells ≠ none := by
  refine WEnds.bind M (WalkQuietly.lift (Val.value_quiet _)) (WEnds.lift Ends.any) fun u tr' v _ _ => ?_
  intro xs tr'' t run st o g
  obtain ⟨g',h⟩ := WEnds.list M (R := fun t v => Marked G t v ∧ v.cells ≠ none) (fun q h => ⟨h.1.quiet M q,h.2⟩)
    (fun _ => Transcript.nextScalarOr_quiet _) (fun _ _ _ _ _ => WEnds.and (nextScalarOr_marked M _)
      (nextScalarOr_cells _)) _ _ _ run st o g
  exact ⟨g',fun x m => (h x m).1,by simpa using walk_mapM_length run,fun x m => (h x m).2⟩

/-- A run of `mapM` gives one output for each input. -/
theorem build_mapM_length {α β : Type} {f : α → Build β} {xs : List α} {ys : List β} {t : Builder}
    (run : (xs.mapM f).run s = some (ys,t)) : ys.length = xs.length := by
  induction xs generalizing s ys with
  | nil => cases run; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨y,u,_,k⟩ := build_bind run
    obtain ⟨zs,u2,h2,k2⟩ := build_bind k
    cases k2
    simp [ih h2]

/-- The selection of two lists has the length of the first. -/
theorem Mux.list_length {α : Type} [Mux α] {sel : Val} {on keep vs : List α} {t : Builder}
    (run : (Mux.mux on sel keep).run s = some (vs,t)) : vs.length = on.length := by
  change (do guard (on.length = keep.length); (on.zip keep).mapM fun (a, b) => Mux.mux a sel b : Build _).run s = _
    at run
  obtain ⟨_,u,hg,run⟩ := build_bind run
  have e : on.length = keep.length := by
    by_contra h; simp [h] at hg
  rw [build_mapM_length run,List.length_zip,e,Nat.min_self]

/-- The selection of two states of the GKR keeps the marks and values that are not empty. -/
theorem Mux.state_marked (M : Mark ok G) {sel : Val} {on keep : List Val × List Val} (hs : Marked G s sel)
    (ho : Marks G s on.1 ∧ on.1 ≠ [] ∧ Marks G s on.2) (hk : Marks G s keep.1 ∧ Marks G s keep.2) :
    Ends ok s (Mux.mux on sel keep) fun t p => Marks G t p.1 ∧ p.1 ≠ [] ∧ Marks G t p.2 := by
  have vals {u : Builder} {a b : List Val} (q : Quiet s u) (ha : Marks G s a) (hb : Marks G s b) :
      Ends ok u (Mux.mux a sel b) fun t vs => Marks G t vs :=
    Mux.list_ends M (P := fun t v => Marked G t v) (fun q h => h.quiet M q) (fun _ _ => Mux.val_quiet _ _ _)
      (fun _ _ _ q' hx hy => Mux.val_marked M (hs.quiet M (q.trans q')) hx hy) (ha.quiet M q) (hb.quiet M q)
  refine Ends.mono (Mux.prod_ends M (P := fun t vs => Marks G t vs ∧ vs ≠ [])
    (fun q h => ⟨h.1.quiet M q,h.2⟩) (fun _ _ => Mux.list_quiet (fun _ _ => Mux.val_quiet _ _ _) _ _)
    (fun _ _ => Mux.list_quiet (fun _ _ => Mux.val_quiet _ _ _) _ _)
    (Ends.and (vals (Quiet.refl s) ho.1 hk.1) fun vs t run _ _ => ?_) fun u q => vals q ho.2.2 hk.2) fun _ _ h =>
      ⟨h.1.1,h.1.2,h.2⟩
  intro e; rw [e] at run; exact ho.2.1 (List.length_eq_zero_iff.mp (Mux.list_length run).symm)

/-- The selections of the bus GKR are fenced where the entries of the depth are. -/
theorem GkrSlots.new_marked (M : Mark ok G) {depth : OneHot} (h : Marks G s depth.entries) :
    Ends ok s (GkrSlots.new depth) fun t g => Marked G t g.even ∧ Marks G t g.active := by
  unfold GkrSlots.new
  refine Ends.bind M (OneHot.mask_quiet _) (OneHot.mask_marked M h) fun u below q hb => ?_
  refine Ends.bind M (OneHot.select_quiet _ _) (OneHot.select_marked M (h.quiet M q) fun v m => by
    simp only [List.mem_map] at m; obtain ⟨_,_,rfl⟩ := m; exact Marked.constant _)
    fun u2 even q2 he => Ends.pure ⟨he,fun v m => ?_⟩
  simp only [List.mem_map] at m
  obtain ⟨_,_,rfl⟩ := m
  exact (hb.quiet M q2).get _

end

section
variable {old : List Word} {s₀ s : Builder} {tr : Transcript}

/-- The children of a step keep the reach from `s₀` and give fenced values and a fenced point. The products of the
children are alone, so the check against the claim keeps the reach. With no value (`ne`) there is no product, and the
check has no alone side. The step is positive (`pos`) as in each call of the walk, so each child has two reads or more
and its product is a new gate output (`products_head`). -/
theorem childrenU_steps {values : List Val} {claim combiner : Val} {step : Nat} (ne : values ≠ []) (pos : 0 < step)
    (hc : Marked (Fenced old s₀.parent.size) s claim) (hr : Marked (Fenced old s₀.parent.size) s combiner) :
    Steps old s₀ s tr (Universal.children values claim combiner step) fun t p =>
      Marks (Fenced old s₀.parent.size) t p.1 ∧ p.1.length = values.length ∧
        Marks (Fenced old s₀.parent.size) t p.2 := by
  unfold Universal.children
  have M := fenced_mark old s₀.parent.size
  have two : 2 ≤ 2 ^ step := Nat.pow_le_pow_right (by decide : 2 > 0) pos
  refine Steps.bind (Steps.with (Steps.markQ (WalkQuietly.list _ fun _ => WalkQuietly.bind
      (WalkQuietly.lift (Val.value_quiet _)) fun _ => WalkQuietly.list _ fun _ => Transcript.nextScalarOr_quiet _)
      (fencedOk old) (WEnds.list M (fun q h => ⟨h.1.quiet M q,h.2⟩)
        (fun _ => WalkQuietly.bind (WalkQuietly.lift (Val.value_quiet _)) fun _ => WalkQuietly.list _ fun _ =>
          Transcript.nextScalarOr_quiet _)
        fun _ _ value _ _ => paddedReads_marked M value (2 ^ step) fun v k => if k = 0 then v else 1))
      fun _ _ _ run _ _ => walk_mapM_length run) fun u1 tr1 children le1 ⟨⟨_,hch⟩,len⟩ => ?_
  have ne1 : children ≠ [] := by
    intro e; rw [e] at len; exact ne (List.length_eq_zero_iff.mp len.symm)
  refine Steps.bind (Steps.lift (BSteps.markQ (Quietly.list _ fun _ => product_quiet _) (fencedOk old)
    (Ends.and (fun ps t run st _ => products_head run st ne1 fun xs m => ⟨(hch xs m).2.1 ▸ two,(hch xs m).2.2⟩)
      (Ends.list M (fun q h => h.quiet M q) (fun _ => product_quiet _) fun u' xs m q' =>
        product_marked M ((hch xs m).1.quiet M q'))))) fun u2 tr2 ps le2 ⟨q2,hps,hpm⟩ => ?_
  obtain ⟨_,p0,rest,d,rfl,hd,al,nz,lo,hrest⟩ := hps
  have hr2 : Marked (Off (· ≠ d[0])) u2 combiner := fun z hz i e => by
    have := (hr z hz).2 i
    have := Nat.le_trans le1 q2.size
    rw [e] at *; word_omega
  refine Steps.bind (Steps.lift (BSteps.markQ (polyEval_quiet _ _) (fencedOk old)
    (Ends.and (polyEval_marked M hpm ((hr.fenced_grow le1).quiet M q2))
      fun v t run st _ => polyEval_head_fresh run st hd al nz hrest hr2))) fun u3 tr3 rhs le3 ⟨q3,hrhs,hfresh⟩ => ?_
  refine Steps.bind (Steps.lift (assert_fenced (.inr (.inl hfresh.1))
    (hc.fenced_grow (Nat.le_trans le1 (Nat.le_trans le2 le3))) hrhs)) fun u4 tr4 _ le4 _ => ?_
  refine Steps.bind (Steps.markQ (Transcript.samples_quiet _) (fencedOk old) (samples_scaler M _))
    fun u5 tr5 y le5 ⟨q5,hy⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.markQ (Quietly.list _ fun _ => multilinearEval_quiet _ _) (fencedOk old)
    (Ends.and (Ends.list M (fun q h => h.quiet M q) (fun _ => multilinearEval_quiet _ _) fun u' xs m q' =>
      multilinearEval_marked M (((hch xs m).1.fenced_grow (Nat.le_trans le2 (Nat.le_trans le3 le4))).quiet M
        (q5.trans q')) fun v mv => (hy v mv).2.quiet M q') fun vs t run _ _ => build_mapM_length run)))
    fun u6 tr6 vs le6 ⟨q6,hvs,len6⟩ => Steps.pure ⟨hvs,len6.trans len,?_⟩
  intro v mv
  rcases List.mem_append.mp mv with mv | mv
  · exact (hy v mv).2.quiet M q6
  · rw [List.eq_of_mem_replicate mv]; exact Marked.constant 0

/-- A layer after the root keeps the reach from `s₀` and gives fenced values and a fenced point. The values are not
empty (`ne`), as `childrenU_steps` needs. -/
theorem layerU_steps {even : Val} {values point : List Val} (ne : values ≠ [])
    (he : Marked (Fenced old s₀.parent.size) s even) (hv : Marks (Fenced old s₀.parent.size) s values)
    (hp : Marks (Fenced old s₀.parent.size) s point) :
    Steps old s₀ s tr (Universal.layer even values point) fun t p =>
      Marks (Fenced old s₀.parent.size) t p.1 ∧ p.1.length = values.length ∧
        Marks (Fenced old s₀.parent.size) t p.2 := by
  unfold Universal.layer
  have M := fenced_mark old s₀.parent.size
  refine Steps.bind (Steps.markQ Transcript.sample_quiet (fencedOk old) (sample_scaler M))
    fun u1 tr1 combiner le1 ⟨q1,hr⟩ => ?_
  refine Steps.bind (Steps.lift (BSteps.markQ (polyEval_quiet _ _) (fencedOk old)
    (polyEval_marked M (hv.quiet M q1) hr.2))) fun u2 tr2 claim le2 ⟨q2,hc⟩ => ?_
  split
  · rename_i last hl
    refine Steps.bind (Steps.markQ (switchedSumcheck_quiet _ _ _) (fencedOk old)
      (switchedSumcheck_marked M hc fun r m => ?_)) fun u3 tr3 ⟨x,claim'⟩ le3 ⟨q3,hx,hc'⟩ => ?_
    · simp only [List.mem_append,List.mem_map,List.mem_singleton] at m
      rcases m with ⟨p,mp,rfl⟩ | rfl
      · exact ⟨Marked.constant 1,fun e he => by
          cases he; exact (hp p (List.mem_of_mem_dropLast mp)).quiet M (q1.trans q2)⟩
      · exact ⟨he.quiet M (q1.trans q2),fun e h => by
          cases h; exact (hp last (List.mem_of_getLast? hl)).quiet M (q1.trans q2)⟩
    refine Steps.bind (childrenU_steps ne (by decide) hc' ((hr.2.quiet M q2).quiet M q3))
      fun u4 tr4 ⟨vs,y⟩ le4 ⟨hvs,len,hy⟩ => Steps.pure ⟨hvs,len,fun v m => ?_⟩
    rcases List.mem_append.mp m with m | m
    · exact hy v m
    · exact (hx v m).fenced_grow le4
  · intro _ _ _ run; simp [StateT.run_failure,Option.failure_eq_none] at run

/-- A fenced state of the GKR has values that are not empty and a point. -/
abbrev GkrState (old : List Word) (n : Nat) (t : Builder) (p : List Val × List Val) : Prop :=
  Marks (Fenced old n) t p.1 ∧ p.1 ≠ [] ∧ Marks (Fenced old n) t p.2

/-- A fenced state of the GKR stays fenced in a larger builder. -/
theorem GkrState.grow {n : Nat} {u v : Builder} {p : List Val × List Val} (le : u.parent.size ≤ v.parent.size)
    (h : GkrState old n u p) : GkrState old n v p :=
  ⟨h.1.fenced_grow le,h.2.1,h.2.2.fenced_grow le⟩

/-- A switched step of the GKR with a fenced selector keeps a fenced state. -/
theorem GkrState.switched {sel : Val} {keep : List Val × List Val} {step : Walk (List Val × List Val)}
    (hs : Marked (Fenced old s₀.parent.size) s sel) (hk : GkrState old s₀.parent.size s keep)
    (h : ∀ tr', tr'.sponge = tr.sponge → Steps old s₀ s tr' step (GkrState old s₀.parent.size)) :
    Steps old s₀ s tr (Transcript.switched sel keep step) (GkrState old s₀.parent.size) :=
  Steps.switched GkrState.grow hk h fun _ _ le ha => BSteps.fence
    (Mux.prod_quiet (fun _ _ => Mux.list_quiet (fun _ _ => Mux.val_quiet _ _ _) _ _)
      (fun _ _ => Mux.list_quiet (fun _ _ => Mux.val_quiet _ _ _) _ _) _ _)
    (Mux.state_marked (fenced_mark old _) (hs.fenced_grow le) ha ⟨hk.1.fenced_grow le,hk.2.2.fenced_grow le⟩)

/-- The batched GKR of a range keeps the reach from `s₀` and gives a fenced point and fenced tree values. -/
theorem gkrU_steps {slots : GkrSlots} (he : Marked (Fenced old s₀.parent.size) s slots.even)
    (ha : Marks (Fenced old s₀.parent.size) s slots.active) :
    Steps old s₀ s tr (Universal.verifyGkrGrandProducts slots) fun t p =>
      Marks (Fenced old s₀.parent.size) t p.2.1 ∧ Marks (Fenced old s₀.parent.size) t p.2.2 := by
  unfold Universal.verifyGkrGrandProducts
  have M := fenced_mark old s₀.parent.size
  refine Steps.bind (Steps.fence Transcript.nextScalar_quiet (nextScalar_marked M)) fun u1 tr1 shared le1 hsh => ?_
  refine Steps.bind (Steps.fence Transcript.nextScalar_quiet (nextScalar_marked M)) fun u2 tr2 count le2 hct => ?_
  have hv : Marks (Fenced old s₀.parent.size) u2 [shared, shared, count] := by
    intro v m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl
    · exact hsh.fenced_grow le2
    · exact hsh.fenced_grow le2
    · exact hct
  refine Steps.bind (Steps.fence Transcript.sample_quiet (sample_scaler M)) fun u3 tr3 combiner le3 hr => ?_
  refine Steps.bind (Steps.lift (BSteps.fence (polyEval_quiet _ _) (polyEval_marked M (hv.fenced_grow le3) hr.2)))
    fun u4 tr4 claim le4 hc => ?_
  have le14 := Nat.le_trans le1 (Nat.le_trans le2 (Nat.le_trans le3 le4))
  refine Steps.bind (Steps.lift (BSteps.fence (Val.add_quiet _ _) (Ends.add M (Marked.constant 1)
    (he.fenced_grow le14)))) fun u5 tr5 odd le5 hodd => ?_
  have child (step : Nat) (pos : 0 < step) {u : Builder} (le : u5.parent.size ≤ u.parent.size) (tr' : Transcript) :
      Steps old s₀ u tr' (Universal.children [shared, shared, count] claim combiner step)
        (GkrState old s₀.parent.size) :=
    (childrenU_steps (by simp) pos (hc.fenced_grow (Nat.le_trans le5 le))
      (hr.2.fenced_grow (Nat.le_trans le4 (Nat.le_trans le5 le)))).mono fun _ _ h =>
        ⟨h.1,fun e => by rw [e] at h; simp at h,h.2.2⟩
  refine Steps.bind (GkrState.switched hodd ⟨(hv.fenced_grow (Nat.le_trans le3 (Nat.le_trans le4 le5))),by simp,
    fun v m => by simp only [List.mem_cons,List.not_mem_nil,or_false] at m; rcases m with rfl | rfl <;>
      exact Marked.constant 0⟩ fun tr' _ => child 1 (by decide) (Nat.le_refl _) tr') fun u6 tr6 root le6 hroot => ?_
  refine Steps.bind (GkrState.switched (he.fenced_grow (Nat.le_trans le14 (Nat.le_trans le5 le6))) hroot
    fun tr' _ => child 2 (by decide) le6 tr') fun u7 tr7 ⟨values,point⟩ le7 hst => ?_
  have hs7 := Nat.le_trans le14 (Nat.le_trans le5 (Nat.le_trans le6 le7))
  refine Steps.bind (Steps.loop (R := GkrState old s₀.parent.size) hst fun u tr' a p m le hp => ?_)
    fun u8 tr8 final le8 hfinal => Steps.pure ⟨fun v mv => hfinal.2.2 v (List.mem_of_mem_take mv),hfinal.1⟩
  refine Steps.bind (GkrState.switched ((ha a m).fenced_grow (Nat.le_trans hs7 le))
    ⟨hp.1,hp.2.1,fun v mv => (List.mem_append.mp mv).elim (hp.2.2 v) fun mv => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mv; rcases mv with rfl | rfl <;> exact Marked.constant 0⟩
    fun tr'' _ => (layerU_steps hp.2.1 (he.fenced_grow (Nat.le_trans hs7 le)) hp.1 hp.2.2).mono fun _ _ h =>
      ⟨h.1,fun e => hp.2.1 (List.length_eq_zero_iff.mp (h.2.1 ▸ e ▸ rfl)),h.2.2⟩) fun u9 tr9 ⟨v,q⟩ le9 h9 =>
    Steps.pure h9

end

section
variable {old : List Word} {s₀ : Builder}

local notation "FV" => PV old s₀
local notation "FL" => PL old s₀
local notation "FP" => PlacementMarks (old := old) (s₀ := s₀)
local notation "FF" => (fun f s => FormMarked (Fenced old s₀.parent.size) s f)
local notation "FG" => (fun fs s => GridMarked (Fenced old s₀.parent.size) s fs)

variable {s : Builder} {tr : Transcript}

/-- The bus balance of a range keeps the reach from `s₀` and gives a fenced point, fenced forms and fenced totals. -/
theorem busU_steps (l : LeanVM.Protocol.Verifier.Layout) (counts : Counts) (placements : Placements)
    (rows : List (List Val)) (input : Digest)
    (hwIn : ∀ i : Fin 4, FV (Val.ofWord input[i]) s)
    (hd : FL counts.stacking.depth.entries s) (hmem : FL counts.memory.entries s)
    (hheights : ∀ o ∈ counts.heights, FL o.entries s)
    (hP : FP placements s) (hr : ∀ r ∈ rows, FL r s) :
    Steps old s₀ s tr (Universal.verifyBusBalance l counts placements rows input) (BusMarks old s₀.parent.size) := by
  unfold Universal.verifyBusBalance
  have M := fenced_mark old s₀.parent.size
  dsimp only
  refine Steps.bind (Steps.fence (Transcript.samples_quiet _) (samples_scaler M _)) fun u0 tr0 slots le0 hw0 => ?_
  refine Steps.bind (Steps.lift (BSteps.fence (eqKernel_quiet _)
    (eqKernel_marked M fun v m => (hw0 v m).2))) fun u1 tr1 weights le1 hw => ?_
  refine Steps.bind (Steps.fence Transcript.sample_quiet (sample_scaler M)) fun u2 tr2 beta le2 hb2 => ?_
  have hbeta := hb2.2
  refine Steps.bind (Steps.lift (BSteps.fence (GkrSlots.new_quiet _)
    (GkrSlots.new_marked M (hd.fenced_grow (by omega))))) fun u3 tr3 slots le3 hs => ?_
  refine Steps.bind (gkrU_steps hs.1 hs.2) fun u4 tr4 ⟨count,point,trees⟩ le4 ⟨hpoint,htrees⟩ => ?_
  dsimp only at hpoint htrees ⊢
  refine Steps.bind (Steps.lift (BSteps.guarded (assertNonzero_guarded count))) fun u5 tr5 _ le5 _ => ?_
  refine Steps.bind (Steps.lift (BSteps.fence (OneHot.mask_quiet _)
    (OneHot.mask_marked M (hmem.fenced_grow (by omega))))) fun u6 tr6 mask le6 hmask => ?_
  refine Steps.bind (Steps.lift (BSteps.fence (Bus.masked_quiet _ _)
    (Bus.masked_marked M (hpoint.fenced_grow (by omega)) hmask))) fun u7 tr7 m le7 hm => ?_
  refine Steps.bind (Steps.fence (Transcript.nextScalars_quiet _) (nextScalars_marked M _))
    fun u8 tr8 memory le8 hmemory => ?_
  refine Steps.bind (Steps.fence Transcript.nextScalar_quiet (nextScalar_marked M)) fun u9 tr9 mf le9 hmf => ?_
  refine Steps.bind (Steps.fence Transcript.nextScalar_quiet (nextScalar_marked M)) fun u10 tr10 bf le10 hbf => ?_
  apply (FW.liftBuild (indexMle_fenced (lg hm (by omega)))).bind
  intro mi tr11 u11 le11 hmi
  have hb : FL (point.take l.logBytecode) u11 := fun v m => vg (hpoint v (List.mem_of_mem_take m)) (by omega)
  apply (FW.liftBuild (indexMle_fenced hb)).bind
  intro bi tr12 u12 le12 hbi

  refine Steps.bind (Steps.fence Transcript.nextScalar_quiet (nextScalar_marked M)) fun u13 tr13 value le13 hvalue => ?_
  have hin : ∀ p ∈ [((input.map Val.ofWord)[0],(input.map Val.ofWord)[2]),
      ((input.map Val.ofWord)[1],(input.map Val.ofWord)[3])], FV p.1 s ∧ FV p.2 s := by
    simp only [Vector.getElem_map,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨⟨hwIn 0,hwIn 2⟩,⟨hwIn 1,hwIn 3⟩⟩
  apply (FW.liftBuild (FB.mapList _ (P := FV) (fun h z => vg h z) fun p mp d zd => ?_)).bind
  rotate_left
  · obtain ⟨a,b⟩ := p
    obtain ⟨ha,hb⟩ := hin _ mp
    apply (fadd _ _ (cn _ _) (vg (hpoint.get 0) (by omega))).bind
    intro e d1 z1 he
    apply (fmul _ _ he (vg ha (by omega))).bind
    intro left d2 z2 hl
    apply (fmul _ _ (vg (hpoint.get 0) (by omega)) (vg hb (by omega))).bind
    intro right d3 z3 hr'
    exact fadd _ _ (vg hl z3) hr'
  intro inputs tr14 u14 le14 hi
  apply (FW.liftBuild (indexMle_fenced (pt := point.take 1) (fun v m =>
    vg (hpoint v (List.mem_of_mem_take m)) (by omega)))).bind
  intro ii tr19 u19 le19 hii
  have fingerprints (pc ic mc bc : Val) {u : Transcript} {d : Builder} (zd : u19.parent.size ≤ d.parent.size)
      (hpc : FV pc d) (hic : FV ic d) (hmc : FV mc d) (hbc : FV bc d) :
      FW (old := old) (s₀ := s₀) d u (do
        let a ← liftM (dot (List.take 3 weights) [Val.constant LeanVM.Protocol.Verifier.sepState, pc, Val.constant 1])
        let j ← liftM (dot (List.take 5 weights) ([Val.constant LeanVM.Protocol.Verifier.sepMem, ii, ic] ++ inputs))
        let m ← liftM (dot (List.take 6 weights) ([Val.constant LeanVM.Protocol.Verifier.sepMem, mi, mc] ++ memory))
        let x ← liftM (dot (List.take 3 weights) [Val.constant LeanVM.Protocol.Verifier.sepBytecode, bi, bc])
        let b ← liftM (x.add value)
        pure [a, j, m, b] : Walk (List Val)) FL := by
    have take (k : Nat) {c : Builder} (zc : d.parent.size ≤ c.parent.size) : FL (weights.take k) c :=
      fun v mv => vg (hw v (List.mem_of_mem_take mv)) (by omega)
    apply (FW.liftBuild (dot_fenced (take 3 le_rfl) fun v mv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mv
      rcases mv with rfl | rfl | rfl
      · exact cn _ _
      · exact hpc
      · exact cn _ _)).bind
    intro a _ d₁ w₁ ha
    apply (FW.liftBuild (dot_fenced (take 5 w₁) fun v mv => by
      simp only [List.cons_append, List.mem_cons, List.nil_append] at mv
      rcases mv with rfl | rfl | rfl | mv
      · exact cn _ _
      · exact vg hii (by omega)
      · exact vg hic w₁
      · exact vg (hi v mv) (by omega))).bind
    intro j _ dj wj hj
    apply (FW.liftBuild (dot_fenced (take 6 (w₁.trans wj)) fun v mv => by
      simp only [List.cons_append, List.mem_cons, List.nil_append] at mv
      rcases mv with rfl | rfl | rfl | mv
      · exact cn _ _
      · exact vg hmi (by omega)
      · exact vg hmc (w₁.trans wj)
      · exact vg (hmemory v mv) (by omega))).bind
    intro mm _ d₂ w₂ hmm'
    apply (FW.liftBuild (dot_fenced (take 3 ((w₁.trans wj).trans w₂)) fun v mv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mv
      rcases mv with rfl | rfl | rfl
      · exact cn _ _
      · exact vg hbi (by omega)
      · exact vg hbc (by omega))).bind
    intro x _ d₃ w₃ hx
    apply (FW.liftBuild (fadd _ _ hx (vg hvalue (by omega)))).bind; intro y _ d₄ w₄ hy
    refine .pure fun v mv => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mv
    rcases mv with rfl | rfl | rfl | rfl
    · exact vg ha (by omega)
    · exact vg hj (by omega)
    · exact vg hmm' (by omega)
    · exact hy
  apply (FW.liftBuild (FB.mapList _ (P := FV) (fun h z => vg h z)
    fun x mx d zd => ?_)).bind
  rotate_left
  · obtain ⟨bs, h⟩ := x
    have ⟨mbs, mh⟩ := List.of_mem_zip mx
    exact (OneHot.mask_fenced (lg (hheights h mh) (by omega))).bind fun mk d₁ w₁ hmk =>
      (Bus.masked_fenced (lg hpoint (by omega)) hmk).bind fun pt d₂ w₂ hpt =>
        paddingWeight_fenced hpt (lg (hr bs mbs) (by omega))
  intro pads u₂₀ b₂₀ z₂₀ hpads
  apply (fingerprints _ _ _ _ (by omega) (cn _ _) (cn _ _) (cn _ _) (cn _ _)).bind
  intro p u₂₁ b₂₁ z₂₁ hp
  apply (fingerprints _ _ _ _ (by omega) (cn _ _) (cn _ _) (vg hmf (by omega))
    (vg hbf (by omega))).bind
  intro q u₂₂ b₂₂ z₂₂ hq
  have grid0 : FG (Array.replicate LeanVM.Protocol.Verifier.tables.length (Array.replicate 3 (∅ : SymForm))) b₂₂ := by
    intro row mrow f mf p mp
    simp only [Array.toList_replicate, List.mem_replicate] at mrow
    obtain ⟨_, rfl⟩ := mrow
    simp only [Array.toList_replicate, List.mem_replicate] at mf
    obtain ⟨_, rfl⟩ := mf
    contradiction
  apply (FW.forList _ _ _ (fun (st : Array Val × Array (Array SymForm) × Placements) d =>
    FL st.1.toList d ∧ FG st.2.1 d ∧ FP st.2.2 d)
    ⟨by simp [PL,Marks], grid0, hP.grow (by omega)⟩ ?_).bind
  · rintro ⟨totals, forms, pl⟩ u₂₃ b₂₃ z₂₃ ⟨ht, hf, _⟩
    exact .pure ⟨lg hpoint (by omega),hf,ht⟩
  rintro ⟨⟨blocks, knownForms, ws, shift⟩, side⟩ msides ⟨totals, forms, pl⟩ c u z ⟨ht, hf, hpl⟩
  have hside : FL knownForms c ∧ FL ws c ∧ FV shift c := by
    have := List.fst_mem_of_mem_zipIdx msides
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
    rcases this with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨lg hp (by omega), lg hw (by omega), vg hbeta (by omega)⟩
    · exact ⟨lg hq (by omega), lg hw (by omega), vg hbeta (by omega)⟩
    · refine ⟨fun _ h => by simp at h, fun v h => ?_, cn _ _⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h; exact cn _ _
  obtain ⟨hknown, hws, hshift⟩ := hside
  apply (FW.liftBuild (Placements.busSelectors_fenced side hpl (lg hpoint (by omega)))).bind
  rintro ⟨selectors, next⟩ u₁ c₁ w₁ ⟨hnext, hsel⟩
  have hfs : FL selectors[0] c₁ := hsel _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem (by omega)))
  have hts : FL selectors[1] c₁ := hsel _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem (by omega)))
  apply (FW.liftBuild (FB.mapList _ (P := FV) (fun h z => vg h z) fun x mx d zd =>
    fadd _ _ (vg hshift (by omega)) (vg (hknown x mx) (by omega)))).bind
  intro ks u₂ c₂ w₂ hks
  apply (FW.liftBuild (dot_fenced (lg hfs w₂) hks)).bind; intro known u₃ c₃ w₃ hkn
  apply (FW.forList _ _ _ (fun (st : Array (Array SymForm) × Val) d => FG st.1 d ∧ FV st.2 d)
    ⟨hf.grow (by omega), cn _ _⟩ ?_).bind
  · rintro ⟨forms', pad⟩ u₄ c₄ w₄ ⟨hf', hpad⟩
    apply (FW.liftBuild (sum_fenced _ fun v mv => (List.mem_append.mp mv).elim
      (fun mv => vg (hfs v mv) (by omega)) (fun mv => vg (hts v mv) (by omega)))).bind
    intro sm u₅ c₅ w₅ hsm
    apply (FW.liftBuild (fadd _ _ hsm (cn _ _))).bind; intro ones u₆ c₆ w₆ hones
    apply (FW.liftBuild (fadd _ _ (vg (Marks.get htrees _) (by omega))
      (vg hkn (by omega)))).bind
    intro y₁ u₇ c₇ w₇ hy₁
    apply (FW.liftBuild (fadd _ _ hy₁ (vg hones w₇))).bind; intro y₂ u₈ c₈ w₈ hy₂
    apply (FW.liftBuild (fadd _ _ hy₂ (vg hpad (by omega)))).bind; intro y₃ u₉ c₉ w₉ hy₃
    refine .pure ⟨fun v mv => ?_, hf'.grow (by omega), hnext.grow (by omega)⟩
    dsimp only [ForInStep.value] at mv
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at mv
    exact mv.elim (fun mv => vg (ht v mv) (by omega)) (· ▸ hy₃)
  rintro ⟨selector, block⟩ mb ⟨forms', pad⟩ d u' zd ⟨hf', hpad⟩
  have hselector : FV selector d := vg (hts selector (List.of_mem_zip mb).1) (by omega)
  apply (FW.forList _ _ _ FF (fInsert (by intro p hp; contradiction) [] _
    (vg hshift (by omega))) ?_).bind
  · intro form u₅ d₅ z₅ hform
    apply (FW.liftBuild (SymForm.addTerms_fenced ((defaultFF (hf'.row _) _).grow z₅)
      (fun p mp => hform p mp) (vg hselector z₅))).bind
    intro f u₆ d₆ z₆ hfb
    apply (FW.liftBuild (fmul _ _ (vg hselector (by omega))
      (vg (Marks.get (xs := pads) hpads _) (by omega)))).bind
    intro selected u₇ d₇ z₇ hselected
    apply (FW.liftBuild (SymForm.evaluate_fenced (hform.grow (by omega)) fun v mv => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mv; exact cn _ _)).bind
    intro ev u₈ d₈ z₈ hev
    apply (FW.liftBuild (fadd _ _ hev (cn _ _))).bind; intro e₁ u₉ d₉ z₉ he₁
    apply (FW.liftBuild (fmul _ _ (vg hselected (by omega)) he₁)).bind
    intro e₂ u₁₀ d₁₀ z₁₀ he₂
    apply (FW.liftBuild (fadd _ _ (vg hpad (by omega)) he₂)).bind
    intro e₃ u₁₁ d₁₁ z₁₁ he₃
    exact .pure ⟨gridUpdate (hf'.grow (by omega)) _ _ f (hfb.grow (by omega)), he₃⟩
  rintro ⟨coord, k⟩ _ form d' u'' zd' hform
  apply (FW.liftBuild (SymForm.addTerms_fenced hform (fun p mp => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mp; exact cn _ _) (vg (Marks.get hws k) (by omega)))).bind
  intro form' _ _ _ hform'
  exact .pure hform'


end

end VerifierCircuit.Proof.Pins.Front
