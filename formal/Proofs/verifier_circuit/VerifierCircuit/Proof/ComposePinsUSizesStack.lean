module

public import VerifierCircuit.Proof.ComposePinsUSizesOrder
public import VerifierCircuit.Proof.ComposePinsUSizesInput
import VerifierCircuit.Proof.ComposePinsUSizesSelect
import LeanPcs.Field
import LeanVM.Parameters.Generator
import Batteries.Control.Lemmas
import Mathlib.Data.List.SplitBy

/-! # Pins of the stacking

`Stacking.new` lays the blocks out from the order of the kappas. Its only check is the one of `exponentBits` in
`logSize`, which binds the bits of `T - 1` to the power `x^T * x⁻¹`. That power is a new gate output, or a constant
where `x^T` is a constant, so the check keeps the reach. The block powers and the one-hot of the bus depth are marked.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem gen_inv_ne_zero : gen⁻¹ ≠ 0 :=
  inv_ne_zero fun h => LeanVM.Parameters.g_ne_zero (LeanVM.Parameters.ofK_injective (h.trans
                                                                                      LeanVM.Parameters.ofK_zero.symm))

private theorem gen_inv_ne_one : gen⁻¹ ≠ 1 := by
  rw [Ne,inv_eq_one]
  intro h
  have g1 : g ≠ 1 := by decide
  exact g1 (LeanVM.Parameters.ofK_injective (h.trans LeanVM.Parameters.ofK_one.symm))

/-- A lifted option keeps the builder. -/
theorem Ends.option {ok : Builder → Prop} {α : Type} {s : Builder} (o : Option α) :
    Ends ok s (liftM o : Build α) fun t x => o = some x ∧ t = s :=
  fun _ _ run _ _ => option_run run

/-- The power of marked bits is marked. -/
private theorem powerOf_marked {ok : Builder → Prop} {G : Builder → Ext → Prop} {s : Builder} (M : Mark ok G)
    {bits : List Val}
    (hb : Marks G s bits) : Ends ok s (powerOf bits) fun t v => Marked G t v := by
  unfold powerOf
  refine Ends.fold M (fun _ _ => by repeat quiet_step) (Marked.constant 1) fun u p ⟨bit,k⟩ m q hp => ?_
  dsimp only
  refine Ends.bind M (Val.mul_quiet _ _) (Ends.mul M ((hb bit (List.fst_mem_of_mem_zipIdx m)).quiet M q)
    (Marked.constant _)) fun u1 x q1 hx => ?_
  refine Ends.bind M (Val.add_quiet _ _) (Ends.add M (Marked.constant 1) hx) fun u2 y q2 hy => ?_
  exact Ends.mul M ((hp.quiet M q1).quiet M q2) hy

section
variable {old : List Word} {s₀ s : Builder}

/-- Hint bits keep each alone word alone and are marked. -/
private theorem hints_steps (value start stop : Nat) :
    BSteps old s₀ s (hints value start stop) fun t bits => Reach [] s t ∧ Marks (Late s₀.parent.size) t bits := by
  intro bits t run r
  obtain ⟨rh,-,hs,rfl,-,words⟩ := hints_run run r.state
  refine ⟨r.trans (rh.weaken fun _ m => absurd m List.not_mem_nil),rh.size,rh,fun v m => ?_⟩
  rcases List.mem_append.mp m with m | m
  · rw [List.eq_of_mem_replicate m]; exact Marked.constant 0
  · obtain ⟨w,rfl,lo,hi⟩ := words v m
    exact (ofWord_late rh.state (Nat.le_trans r.size lo) hi).2

/-- The bits of `exponentBits` are marked. Its check binds them to a power that is a constant or alone. -/
private theorem exponentBits_steps {power : Val} (hp : power.cells = none ∨ AloneVal s power)
    (hm : Marked (Late s₀.parent.size) s power) (exponent start stop : Nat) :
    BSteps old s₀ s (exponentBits power exponent start stop) fun t bits => Marks (Late s₀.parent.size) t bits := by
  have M := late_mark s₀.parent.size
  unfold exponentBits
  refine BSteps.bind (BSteps.with (R' := fun _ c => power.cells = none → power = .constant c)
    (BSteps.calm (Val.value_quiet power)) fun c t run _ => ?_) fun u1 c le1 ⟨q1,hc⟩ => ?_
  · intro h
    obtain ⟨cells,k⟩ := power
    cases h
    simp [Val.value,Val.assigned] at run
    obtain ⟨rfl,-⟩ := run
    simp [Val.constant]
  split
  · refine BSteps.bind (BSteps.calm (Val.value_quiet _)) fun u2 _ le2 _ => ?_
    refine BSteps.bind (BSteps.calm (Quietly.guard _)) fun u3 _ le3 _ => ?_
    exact BSteps.pure fun v m => by obtain ⟨k,_,rfl⟩ := List.mem_map.mp m; exact Marked.constant _
  rename_i ne
  obtain ⟨x,hx,al⟩ := (hp.resolve_left fun h => ne (hc h)).quiet q1
  refine BSteps.bind (hints_steps exponent start stop) fun u2 bits le2 ⟨r2,hb⟩ => ?_
  refine BSteps.bind (BSteps.lateQ (powerOf_quiet bits) (powerOf_marked M hb)) fun u3 v le3 ⟨q3,hv⟩ => ?_
  have al3 : AloneVal u3 power :=
    ⟨x,hx,(AloneCells.reach al r2 fun _ _ m => absurd m List.not_mem_nil).quiet q3⟩
  refine BSteps.bind (assert_alone (.inr (.inl al3)) hv.touched (hm.grow (by omega)).touched) fun u4 _ le4 _ => ?_
  exact BSteps.pure (hb.grow (by omega))

/-- The one-hot and the bits of `logSize` are marked. Its check joins a new gate output or a constant. -/
theorem logSize_steps (total : Total) (floor : Nat) :
    BSteps old s₀ s (logSize total floor) fun t r =>
      Marks (Late s₀.parent.size) t r.1.entries ∧ Marks (Late s₀.parent.size) t r.2 := by
  refine BSteps.of_size fun lo => ?_
  have M := late_mark s₀.parent.size
  unfold logSize
  dsimp only
  refine BSteps.bind (BSteps.with (R' := fun t v => v.cells = none ∨ AloneVal t v ∧ Marked (Late s₀.parent.size) t v)
    (BSteps.calm (Val.mul_quiet _ _)) fun v t run st => ?_) fun u1 power le1 ⟨_,al⟩ => ?_
  · by_cases n : total.power.cells = none
    · rcases mul_none_left run n with ⟨_,rfl,_⟩ | ⟨_,hc,_⟩
      · exact .inl rfl
      · cases hc
    have g := mul_constant_gate run st n gen_inv_ne_zero gen_inv_ne_one
    refine .inr ⟨g.alone,fun y hy => ⟨fun i => (g.new y hy i).imp_right (Nat.le_trans lo),
      g.bound ((Val.mul_quiet _ _ run st.size).state st) y hy⟩⟩
  have hpower : Marked (Late s₀.parent.size) u1 power := al.elim Marked.none And.right
  refine BSteps.bind (exponentBits_steps (al.imp_right And.left) hpower _ _ _) fun u2 bits le2 hb => ?_
  refine BSteps.late (by repeat quiet_step) ?_
  refine Ends.bind M (by repeat quiet_step) (Ends.fold M (R := fun t (x : List Val × Val) =>
      Marks (Late s₀.parent.size) t x.1 ∧ Marked (Late s₀.parent.size) t x.2) (fun _ _ => by repeat quiet_step)
    ⟨fun _ m => absurd m List.not_mem_nil,Marked.constant 1⟩ fun u x k m q hx => ?_) fun u x q hx => ?_
  · obtain ⟨below,product⟩ := x
    dsimp only
    refine Ends.bind M (Quietly.option _) (Ends.option _) fun u3 a q3 ⟨e,_⟩ => ?_
    subst u3
    refine Ends.bind M (Val.add_quiet _ _) (Ends.add M (Marked.constant 1)
      ((hb a (List.mem_of_getElem? e)).quiet M q)) fun u4 b q4 hb' => ?_
    refine Ends.bind M (Val.mul_quiet _ _) (Ends.mul M (hx.2.quiet M q4) hb') fun u5 p q5 hp => ?_
    refine Ends.pure ⟨fun v m => ?_,hp⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact hp
    · exact ((hx.1 v m).quiet M q4).quiet M q5
  have hbelow : Marks (Late s₀.parent.size) u (x.1 ++ [Val.constant 1]) := fun v m => by
    rcases List.mem_append.mp m with m | m
    · exact hx.1 v m
    · rw [List.mem_singleton.mp m]; exact Marked.constant 1
  refine Ends.bind M (Quietly.option _) (Ends.option _) fun u3 first q3 ⟨e,_⟩ => ?_
  subst u3
  refine Ends.bind M (by repeat quiet_step) (Ends.list M (fun q h => h.quiet M q) (fun _ => by repeat quiet_step)
    fun u4 y m q4 => Ends.add M ((hbelow _ (List.of_mem_zip m).1).quiet M q4)
      ((hbelow _ (List.mem_of_mem_tail (List.of_mem_zip m).2)).quiet M q4)) fun u5 entries q5 he => ?_
  refine Ends.pure ⟨fun v m => ?_,(hb.quiet M q).quiet M q5⟩
  rcases List.mem_cons.mp m with rfl | m
  · exact (hbelow v (List.mem_of_mem_head? e)).quiet M q5
  · exact he v m

/-- `lanes` keeps the reach. -/
theorem lanes_steps (stack : OneHot) (bits : List Val) (total : Total) :
    BSteps old s₀ s (Universal.lanes stack bits total) fun _ _ => True := by
  unfold Universal.lanes
  dsimp only
  refine BSteps.bind (BSteps.calm (Quietly.option _)) fun _ _ _ _ => ?_
  refine BSteps.bind (BSteps.calm (Quietly.option _)) fun _ _ _ _ => ?_
  split
  · exact BSteps.mono (oneHot_steps _ _ _) fun _ _ _ => trivial
  · exact BSteps.mono (BSteps.calm (by repeat quiet_step)) fun _ _ _ => trivial

end

/-- Each block that a run of `next` over the columns hands out is a block of its start list. -/
theorem mapM_next (sources : List (Option Source)) :
    ∀ (blocks : List Block) columns rest,
      (sources.mapM fun (source : Option Source) => source.mapM fun _ => (do
        let state ← get
        match state with
        | block :: rest => do
          set rest
          pure block
        | _ => failure : StateT (List Block) Option Block)).run blocks = some (columns, rest) →
      ∀ column ∈ columns, ∀ block ∈ column, block ∈ blocks := by
  induction sources with
  | nil =>
    intro blocks columns rest run
    cases run
    simp
  | cons source sources ih =>
    intro blocks columns rest run
    rw [List.mapM_cons, StateT.run_bind] at run
    obtain ⟨⟨column, mid⟩, first, run⟩ := Option.bind_eq_some_iff.mp run
    rw [StateT.run_bind] at run
    obtain ⟨⟨columns', rest'⟩, others, run⟩ := Option.bind_eq_some_iff.mp run
    cases run
    have head : (∀ block ∈ column, block ∈ blocks) ∧ ∀ block ∈ mid, block ∈ blocks := by
      cases source with
      | none =>
        cases first
        simp
      | some _ =>
        cases blocks with
        | nil =>
          simp [Option.mapM, StateT.run_failure, Option.failure_eq_none] at first
        | cons b bs =>
          cases first
          exact ⟨by simp, fun _ h => List.mem_cons_of_mem _ h⟩
    have tail := ih mid columns' rest' others
    intro c hc block hb
    rcases List.mem_cons.mp hc with rfl | hc
    · exact head.1 _ hb
    · exact head.2 _ (tail c hc block hb)

/-- A block of a checked run is a block of a column or of the push or count side. -/
private theorem checkedRuns_mem {st : Stacking} {r : List Block} {b : Block} (hr : r ∈ checkedRuns st) (hb : b ∈ r) :
    some b ∈ st.columns ∨ b ∈ st.sides[0] ∨ b ∈ st.sides[1] := by
  simp only [checkedRuns,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at hr
  obtain ⟨l,hl,hr⟩ := hr
  have hb' : b ∈ l := by
    rw [← List.flatten_splitBy (fun a b => a.kappa == b.kappa) l]
    exact List.mem_flatten.mpr ⟨r,hr,hb⟩
  rcases hl with rfl | rfl | rfl
  · refine .inl ?_
    simp only [checkedStack,List.partition_eq_filter_filter,List.mem_map,List.mem_filter,List.mem_filterMap,
      Option.map_eq_some_iff] at hb'
    obtain ⟨_,⟨⟨⟨c,column⟩,m,b',e,ee⟩,_⟩,rfl⟩ := hb'
    cases ee
    exact e ▸ List.fst_mem_of_mem_zipIdx m
  · exact .inr (.inl hb')
  · exact .inr (.inr hb')

section
variable {old : List Word} {s₀ s : Builder}

private theorem option_steps {α : Type} (o : Option α) : BSteps old s₀ s (liftM o : Build α) fun _ a => o = some a :=
  BSteps.mono (BSteps.with (R' := fun _ a => o = some a) (BSteps.calm (Quietly.option o))
    fun _ _ run _ => (option_run run).1) fun _ _ h => h.2

/-- `Stacking.new` of one-hots with marked entries keeps the reach. The one-hot of the bus depth and the powers of the
checked blocks are marked, and each kappa has its least value below its value. -/
theorem stackingU_steps {memory : OneHot} {heights : List OneHot} (l : LeanVM.Protocol.Verifier.Layout)
    (hm : memory.low ≤ memory.value ∧ Marks (Late s₀.parent.size) s memory.entries)
    (hh : ∀ o ∈ heights, o.low ≤ o.value ∧ Marks (Late s₀.parent.size) s o.entries) :
    BSteps old s₀ s (Stacking.new memory heights l) fun t st =>
      Marks (Late s₀.parent.size) t st.depth.entries ∧
        (∀ (a : Source) (k : Kappa), st.kappas[a]? = some k → k.oneHot.low ≤ k.oneHot.value) ∧
        ∀ r ∈ checkedRuns st, ∀ b ∈ r, Marked (Late s₀.parent.size) t b.power := by
  have M := late_mark s₀.parent.size
  unfold Stacking.new
  dsimp only
  refine BSteps.bind (BSteps.calm (Quietly.guard _)) fun u1 _ le1 _ => ?_
  refine BSteps.bind (order_new_steps _ ⟨hm.1,hm.2.grow le1⟩ fun o m => ⟨(hh o m).1,(hh o m).2.grow le1⟩)
    fun u2 order le2 ⟨ho,hk⟩ => ?_
  refine BSteps.bind (SSteps.bind (Q := fun t (r : List Block × Total × List Block × Total × List Block) (p : Order) =>
      (∀ b ∈ r.1, Marked (Late s₀.parent.size) t b.power) ∧ Marked (Late s₀.parent.size) t r.2.1.power ∧
      (∀ b ∈ r.2.2.1, Marked (Late s₀.parent.size) t b.power) ∧ Marked (Late s₀.parent.size) t r.2.2.2.1.power ∧
      (∀ b ∈ r.2.2.2.2, Marked (Late s₀.parent.size) t b.power) ∧ p.kappas = order.kappas)
    (layOut_steps _ ho) fun u3 r1 p3 le3 ⟨b1,t1,h3,e3⟩ => ?_) fun u4 x le4 ⟨hs,hst,hp,hbt,hc,ek⟩ => ?_
  · exact SSteps.bind (layOut_steps _ h3) fun u5 r2 p5 le5 ⟨b2,t2,h5,e5⟩ =>
      SSteps.bind (layOut_steps _ h5) fun u6 r3 p6 le6 ⟨b3,_,_,e6⟩ =>
        SSteps.pure ⟨fun b m => (b1 b m).grow (by omega),t1.grow (by omega),fun b m => (b2 b m).grow le6,
          t2.grow le6,b3,e6.trans (e5.trans e3)⟩
  refine BSteps.bind (logSize_steps _ _) fun u5 _ le5 _ => ?_
  refine BSteps.bind (lanes_steps _ _ _) fun u6 _ le6 _ => ?_
  refine BSteps.bind (logSize_steps _ _) fun u7 depth le7 ⟨hdepth,_⟩ => ?_
  refine BSteps.bind (option_steps _) fun u8 byColumn le8 hby => ?_
  have fromStack : ∀ column ∈ byColumn, ∀ block ∈ column, block ∈ x.1.1 := by
    obtain ⟨⟨columns',rest⟩,run,e⟩ := Option.map_eq_some_iff.mp hby
    cases e
    exact mapM_next _ _ _ _ run
  refine BSteps.bind (option_steps _) fun u9 qkeccak le9 hq => ?_
  have hqk : Marked (Late s₀.parent.size) u9 qkeccak.power := by
    cases found : byColumn[LeanVM.Protocol.Verifier.qkeccak]? with
    | none => simp [found] at hq
    | some column =>
      have e : column = some qkeccak := by simpa [found] using hq
      subst e
      exact (hs _ (fromStack _ (List.mem_of_getElem? found) _ rfl)).grow (by omega)
  refine BSteps.bind (option_steps _) fun u10 height le10 hheight => ?_
  have hht := ((hh height (List.mem_of_getElem? hheight)).2.grow (show s.parent.size ≤ u10.parent.size by omega))
  refine BSteps.bind (BSteps.list (R := fun t (c : Option Block) => ∀ b ∈ c, Marked (Late s₀.parent.size) t b.power)
    (fun le h b m => (h b m).grow le) fun u11 y m le11 => ?_) fun u12 columns le12 hcolumns => ?_
  · split
    · rename_i block e
      have mem : some block ∈ byColumn := e ▸ List.fst_mem_of_mem_zipIdx m
      exact BSteps.pure fun b hb => by
        cases Option.mem_def.mp hb
        exact (hs _ (fromStack _ mem _ rfl)).grow (by omega)
    · cases LeanVM.Protocol.Verifier.keccakSlot y.2 with
      | none => exact BSteps.pure fun b hb => by cases hb
      | some slot =>
        simp only [Option.mapM,map_eq_pure_bind,bind_assoc,pure_bind]
        refine BSteps.bind (BSteps.lateQ (OneHot.select_quiet _ _) (OneHot.select_marked M (hht.grow le11)
          fun v m => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; exact Marked.constant _)) fun u13 sel le13 ⟨_,hsel⟩ => ?_
        refine BSteps.bind (BSteps.lateQ (Val.mul_quiet _ _) (Ends.mul M (hqk.grow (by omega)) hsel))
          fun u14 power le14 ⟨_,hpower⟩ => ?_
        exact BSteps.pure fun b hb => by cases Option.mem_def.mp hb; exact hpower
  refine BSteps.pure ⟨hdepth.grow (by omega),fun a k e => hk a k (ek ▸ e),fun r hr b hb => ?_⟩
  rcases checkedRuns_mem hr hb with h | h | h
  · exact hcolumns _ h b rfl
  · exact (hp b h).grow (by omega)
  · exact (hc b h).grow (by omega)

end

end VerifierCircuit.Proof.Pins.Front
