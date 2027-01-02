module

public import VerifierCircuit.Count.ZeroPinsBus
public import VerifierCircuit.Count.ZeroPinsKeccak
public import VerifierCircuit.Proof.AsmUBase
public import VerifierCircuit.Proof.FinishWhirUProductRecorded
public import VerifierCircuit.Proof.ComposePinsUWalk
import Batteries.Control.Lemmas
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.SplitBy

/-! # The class of word 0 through the placements

Candidate checks join hint words and new products to word 0. Block checks pair a new product with
a base-field power, or the constant 1 with a constant or an alone power.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal Proof Proof.Pins
open Proof.Pins.Front
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- A block power in the base field, with a nonzero first word whenever it has cells. -/
def PlacementPower (v : Val) : Prop :=
  (∃ k : K, v.offset = ofK k) ∧ ∀ d, v.cells = some d → d[0] ≠ 0 ∧ d[1] = 0 ∧ d[2] = 0

section
variable {s t : Builder} {w : Word}

/-- An allocated word whose class contains no nonzero cached constant. -/
def Clean (s : Builder) (w : Word) : Prop :=
  w < s.parent.size ∧ ∀ (k : UInt64) (i : Word), s.constants[k]? = some i →
    root s.parent i = root s.parent w → k = 0

/-- Under `ZeroPins`, word 0 is clean. -/
theorem Clean.zero (st : PinState s) (z : ZeroPins s) : Clean s 0 :=
  ⟨Nat.lt_trans Nat.zero_lt_one st.base,fun k i h e => z k i h (e.trans (root_zero_word _))⟩

/-- Cleanliness of word 0 gives `ZeroPins`. -/
theorem Clean.pins (h : Clean s 0) : ZeroPins s :=
  fun k i m e => h.2 k i m (e.trans (root_zero_word _).symm)

/-- A quiet step keeps each clean word clean. -/
theorem Clean.quiet (h : Clean s w) (st : PinState s) (q : Quiet s t) : Clean t w := by
  refine ⟨Nat.lt_of_lt_of_le h.1 q.size,fun k i m e => ?_⟩
  rw [q.root_old h.1] at e
  rcases q.pins k i m with m | ⟨lo,hi⟩
  · rw [q.root_old (st.cached k i m)] at e
    exact h.2 k i m e
  · rw [q.root_new lo hi] at e
    exact absurd (e ▸ lo) (Nat.not_le_of_lt (Nat.lt_of_le_of_lt (root_le _ w) h.1))

private theorem Clean.fresh {x : Ext} (z : ZeroPins s) (h : FreshCells s x) (i : Fin 3) :
    Clean s x[i] := by
  refine ⟨(h i).1,fun k j m e => ?_⟩
  rcases (h i).2 with h0 | ⟨pl,-⟩
  · exact z k j m (e.trans h0)
  · exact absurd e (pl k j m)

private theorem Clean.joinAll {ps : List (Word × Word)} (run : (Pins.joinAll ps).run s = some ((),t))
    (safe : ∀ p ∈ ps, Clean s p.1 ∧ Clean s p.2) (h : Clean s w) : Clean t w := by
  induction ps generalizing s with
  | nil => cases run; exact h
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    let a := root s.parent x
    let b := root s.parent y
    let u : Builder := {s with parent := s.parent.set! (max a b) (min a b)}
    have one : (join x y).run s = some ((),u) := rfl
    have rest : (Pins.joinAll ps).run u = some ((),t) := by
      simpa [Pins.joinAll,List.forIn_cons,bind_assoc,one] using run
    have step (a : Word) (ha : Clean s a) : Clean u a := by
      obtain ⟨hx,hy⟩ := safe (x,y) List.mem_cons_self
      refine ⟨by simpa [u] using ha.1,fun k i m e => ?_⟩
      by_contra ne
      have ax : root s.parent i ≠ root s.parent x := fun e => ne (hx.2 k i m e)
      have ay : root s.parent i ≠ root s.parent y := fun e => ne (hy.2 k i m e)
      have aa : root s.parent i ≠ root s.parent a := fun e => ne (ha.2 k i m e)
      rw [root_join one,root_join one] at e
      split_ifs at e <;> word_omega
    exact ih rest (fun p m => let ⟨a,b⟩ := safe p (.tail _ m); ⟨step _ a,step _ b⟩) (step w h)

private theorem Clean.limb {x : Ext} (z : ZeroPins s) (h : FreshCells s x) (m : w ∈ x.toList) :
    Clean s w := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  simpa using Clean.fresh z h ⟨i,by simpa using hi⟩

private theorem Clean.assertZero {a : Val} {x : Ext} (run : (a.assertEq (.constant 0)).run s = some ((),t))
    (st : PinState s) (z : ZeroPins s) (hx : a.cells = some x) (off : a.offset = 0)
    (safe : ∀ i ∈ x.toList, Clean s i) (h : Clean s w) : Clean t w := by
  obtain ⟨ac,k⟩ := a
  cases hx; cases off
  change (do let d ← (Val.constant (0+0)).limbs; Pins.joinAll (x.toList.zip d.toList) : Build Unit).run s = _ at run
  rw [add_zero] at run
  obtain ⟨d,u,hd,hj⟩ := build_bind run
  rw [zero_limbs st] at hd
  cases hd
  refine Clean.joinAll hj (fun p m => ⟨safe _ (List.of_mem_zip m).1,?_⟩) h
  have e : p.2 = 0 := by simpa using (List.of_mem_zip m).2
  exact e ▸ Clean.zero st z

/-- Checking a clean bit against zero under any selector preserves every clean word. -/
theorem Clean.check {sel b : Val} (run : (assertEqIf sel b (.constant 0)).run s = some ((),t))
    (st : PinState s) (z : ZeroPins s) (bit : b = .constant 0 ∨ ∃ i, b = .ofWord i ∧ Clean s i)
    (h : Clean s w) : Clean t w := by
  by_cases zero : sel = .constant 0
  · subst zero; rw [Proof.assertEqIf_zero] at run; cases run; exact h
  rcases bit with rfl | ⟨i,rfl,hi⟩
  · by_cases one : sel = .constant 1
    · subst one; rw [assertEqIf_one] at run
      exact (show t = s by simpa [Val.assertEq,Val.constant] using run.symm) ▸ h
    · simp only [assertEqIf,one,zero,↓reduceIte] at run
      have e : s = t := by simpa [Val.add,Val.constant] using run
      exact e ▸ h
  by_cases one : sel = .constant 1
  · subst one; rw [assertEqIf_one] at run
    refine Clean.assertZero run st z rfl rfl (fun j m => ?_) h
    simp only [Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false,or_self] at m
    exact m.elim (fun e => e ▸ hi) fun e => e ▸ Clean.zero st z
  simp only [assertEqIf,one,zero,↓reduceIte] at run
  obtain ⟨d,u,hd,rest⟩ := build_bind run
  obtain ⟨rfl,rfl⟩ := add_none_right hd rfl
  split at rest
  · obtain ⟨v,u1,hv,rest⟩ := build_bind rest
    obtain ⟨_,u2,hg,rest⟩ := build_bind rest
    obtain ⟨m,u3,hm,ha⟩ := build_bind rest
    have q1 := Val.value_quiet _ hv st.size
    have q := q1.trans (Quietly.guard _ hg (q1.values st.size))
    have q3 := q.trans (Val.mul_quiet _ _ hm (q.values st.size))
    obtain ⟨⟨x,hx,al⟩,-⟩ := selector_product hm (q.state st) one zero rfl
    have off := mul_offset_zero hm (q.state st) (.inr (add_zero 0))
    exact Clean.assertZero ha (q3.state st) (z.quiet st q3) hx off
      (fun _ m => Clean.limb (z.quiet st q3) (al.fresh (q3.state st)) m) (h.quiet st q3)
  · cases rest; exact h

/-- The boolean group checks preserve `ZeroPins` and leave each hint word clean. -/
theorem booleans_clean {vs : List Bool} {bs : List Val}
    (run : (booleans vs).run s = some (bs,t)) (st : PinState s) (z : ZeroPins s) :
    ZeroPins t ∧ ∀ b ∈ bs, ∃ w, b = Val.ofWord w ∧ Clean t w := by
  unfold booleans at run
  obtain ⟨ws,u,hw,run⟩ := build_bind run
  obtain ⟨_,t',loop,ret⟩ := build_bind run
  cases ret
  have q := Quietly.list _ (fun _ => Word.free_quiet _) hw st.size
  let I := fun v => PinState v ∧ Clean v 0 ∧ ∀ i ∈ ws, Clean v i
  have start : I u := by
    refine ⟨q.state st,(Clean.zero st z).quiet st q,fun i m => ?_⟩
    have frees := frees_run (vs.map fun b => if b = true then (1 : UInt64) else 0) s
    rw [List.mapM_map] at frees
    obtain ⟨rfl,hu⟩ := Prod.mk.inj (Option.some.inj (hw.symm.trans frees))
    obtain ⟨lo,hi⟩ := List.mem_range'_1.mp m
    rw [← st.size] at lo
    have al := alone_new q st lo (by rw [hu]; simpa [st.size] using hi)
      fun k m => by rw [hu] at m; exact Nat.not_le_of_lt (st.cached k i m) lo
    exact ⟨al.bound,fun k j hit e => absurd e (al.plain k j hit)⟩
  have step : ∀ g ∈ groupsOfThree ws, ∀ (i : Nat), g.getD i 0 = 0 ∨ g.getD i 0 ∈ ws := by
    intro g m i
    rw [List.getD_eq_getElem?_getD]
    cases e : g[i]? with
    | none => exact .inl rfl
    | some x => exact .inr (groups_mem m x (List.mem_of_getElem? e))
  suffices h : I t by
    obtain ⟨-,zt,clean⟩ := h
    refine ⟨zt.pins,fun b m => ?_⟩
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    exact ⟨i,rfl,clean i mi⟩
  refine loop_inv (I := I) (fun g m s1 y t1 h1 ⟨st1,z1,bits⟩ => ?_) loop start
  obtain ⟨v,s2,hm,h1⟩ := build_bind h1
  obtain ⟨sum,s3,hs,h1⟩ := build_bind h1
  obtain ⟨_,s4,ha,hp⟩ := build_bind h1
  cases hp
  have q2 := Val.mul_quiet _ _ hm st1.size
  have q3 := q2.trans (Val.add_quiet _ _ hs (q2.values st1.size))
  have st3 := q3.state st1
  have bit (i : Nat) : Clean s1 (g.getD i 0) := (step g m i).elim (fun e => by rw [e]; exact z1) (bits _)
  have fresh := add_gate hs (q2.state st1) (mul_gate hm st1 rfl rfl) (by
    intro x hx i; cases hx
    match i with
    | ⟨0,_⟩ => exact (bit 0).1
    | ⟨1,_⟩ => exact (bit 2).1
    | ⟨2,_⟩ => exact (bit 1).1)
  obtain ⟨x,hx,al⟩ := fresh.alone
  refine ⟨assertEq_state ha st3 (.inl ⟨x,hx,al.fresh st3⟩),?_⟩
  have off : sum.offset = 0 := by rw [add_offset hs,(mul_cells hm st1 rfl rfl).2.2]; exact add_zero _
  obtain ⟨ac,k⟩ := sum
  cases hx; cases off
  let r : Ext := #v[0,0,g.getD 2 0]
  change (do let d ← (Val.mk (some r) (0+0)).limbs; Pins.joinAll (x.toList.zip d.toList) : Build Unit).run s3 = _
    at ha
  obtain ⟨d,u',hd,hj⟩ := build_bind ha
  obtain ⟨rfl,rfl⟩ : r = d ∧ s3 = u' := by simpa [Val.limbs] using hd
  have keep (i) (h : Clean s1 i) : Clean t1 i := by
    refine Clean.joinAll hj (fun p m => ⟨Clean.limb (z1.pins.quiet st1 q3) (al.fresh st3)
      (List.of_mem_zip m).1,?_⟩) (h.quiet st1 q3)
    have e : p.2 = 0 ∨ p.2 = g.getD 2 0 := by simpa [r] using (List.of_mem_zip m).2
    exact (e.elim (fun e => e ▸ z1) fun e => e ▸ bit 2 : Clean s1 p.2).quiet st1 q3
  exact ⟨keep _ z1,fun i m => keep i (bits i m)⟩

end

section
variable {old : List Word} {s₀ s t : Builder} {q : Placements} {bits : List Val}

private def CleanBits (n : Nat) (s : Builder) (bs : List Val) : Prop :=
  ∀ b ∈ bs, b = .constant 0 ∨ ∃ i, b = .ofWord i ∧ n ≤ i ∧ Clean s i

private theorem CleanBits.map {n : Nat} (h : CleanBits n s bits) (f : ∀ i, Clean s i → Clean t i) :
    CleanBits n t bits := fun b m => (h b m).imp_right fun ⟨i,e,lo,c⟩ => ⟨i,e,lo,f i c⟩

private theorem hints_clean (value start stop : Nat) (z : ZeroPins s) :
    BSteps old s₀ s (hints value start stop) fun t bs =>
      Reach [] s t ∧ ZeroPins t ∧ CleanBits s₀.parent.size t bs ∧
      (2 ^ start ≤ value → ∃ b ∈ bs, b ≠ .constant 0) ∧
      (start = 0 → bs.length = stop ∧ ∀ b ∈ bs, ∃ w, b = Val.ofWord w) := by
  intro bs t run r
  obtain ⟨rh,lt,hs,e,len,words⟩ := hints_run run r.state
  refine ⟨r.trans (rh.weaken fun _ m => absurd m List.not_mem_nil),rh.size,rh,?_⟩
  unfold Universal.hints at run
  obtain ⟨_,u,hg,k⟩ := build_bind run
  obtain ⟨-,rfl⟩ := guard_run hg
  obtain ⟨vs,_,hb,ret⟩ := build_bind k
  cases ret
  obtain ⟨zt,clean⟩ := booleans_clean hb r.state z
  obtain ⟨_,fresh⟩ := booleans_reach (old := []) hb r.state
  refine ⟨zt,fun b m => ?_,(fun big => ?_),fun zero => ?_⟩
  · rcases List.mem_append.mp m with m | m
    · exact .inl (List.eq_of_mem_replicate m)
    obtain ⟨w,rfl,c⟩ := clean b m
    obtain ⟨i,eq,lo,-⟩ := fresh _ m
    have wi : w = i := by
      simpa [Val.ofWord,Val.fromLimbs] using congrArg (fun v : Val => v.cells.map (·.toList)) eq
    exact .inr ⟨w,rfl,wi ▸ Nat.le_trans r.size lo,c⟩
  · have small := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt big lt)
    obtain ⟨b,m⟩ : ∃ b, b ∈ hs := ⟨hs[0]'(by omega),List.getElem_mem _⟩
    obtain ⟨w,rfl,-⟩ := words b m
    exact ⟨_,by rw [e]; exact List.mem_append_right _ m,fun h => by cases h⟩
  · rw [e,zero,List.replicate_zero,List.nil_append]
    exact ⟨by simpa [zero] using len,fun b m => let ⟨w,h,_⟩ := words b m; ⟨w,h⟩⟩

private theorem check_bit {b sel : Val} (z : ZeroPins s) (h : CleanBits s₀.parent.size s bits) (m : b ∈ bits) :
    BSteps old s₀ s (assertEqIf sel b (.constant 0)) fun t _ => ZeroPins t ∧ CleanBits s₀.parent.size t bits := by
  intro x t run r
  have step : BSteps old s₀ s (assertEqIf sel b (.constant 0)) fun _ _ => True := by
    refine assertEqIf_bsteps (fun _ => ?_) fun _ _ => trivial
    rcases h b m with rfl | ⟨i,rfl,lo,c⟩
    · exact zero_check rfl (Marked.constant _)
    · exact zero_check rfl (ofWord_late r.state lo c.1).2
  have keep := fun i => Clean.check (w := i) run r.state z
    ((h b m).imp_right fun ⟨j,e,_,c⟩ => ⟨j,e,c⟩)
  obtain ⟨rt,le,-⟩ := step _ _ run r
  exact ⟨rt,le,(keep 0 (Clean.zero r.state z)).pins,h.map keep⟩

private theorem placeLift {α : Type} {f : Build α} {R : Builder → α → Prop} (h : BSteps old s₀ s f R) :
    SSteps old s₀ s q (StateT.lift f) fun t x _ => R t x := SSteps.lift h

private theorem candidate_zero (value start stop width : Nat) (ks : List Nat) (above : List Val) (z : ZeroPins s) :
    SSteps old s₀ s q (do
      let bs ← liftM (hints value start stop)
      forIn ks PUnit.unit fun k _ => do
        let a ← liftM above[k - width]?
        let a ← liftM ((Val.constant 1).add a)
        let b ← liftM bs[k]?
        liftM (assertEqIf a b (.constant 0))
        pure (ForInStep.yield PUnit.unit)
      pure bs : StateT Placements Build (List Val))
      fun t bs _ => ZeroPins t ∧ (∀ b ∈ bs, Bit t b) ∧ (2 ^ start ≤ value → ∃ b ∈ bs, b ≠ .constant 0) := by
  refine SSteps.bind (placeLift (hints_clean _ _ _ z)) fun u bs q' _ ⟨_,zu,h,nz,_⟩ => ?_
  refine SSteps.bind (SSteps.loop (R := fun t _ _ => ZeroPins t ∧ CleanBits s₀.parent.size t bs)
    ⟨zu,h⟩ fun v k _ _ _ _ ⟨zv,hv⟩ => ?_) fun t _ _ _ ⟨zt,ht⟩ =>
      SSteps.pure ⟨zt,fun b m => (ht b m).imp_right fun ⟨i,e,_,c⟩ => ⟨i,e,c.1⟩,nz⟩
  refine SSteps.bind (SSteps.option (R := fun t _ _ => t = v) fun _ _ => rfl) fun _ a _ _ e => ?_
  subst e
  refine SSteps.bind (placeLift (BSteps.runs (R := fun t _ => ZeroPins t ∧ CleanBits s₀.parent.size t bs)
    (Val.add_quiet _ _) fun _ _ run st _ => let q := Val.add_quiet _ _ run st.size
    ⟨zv.quiet st q,hv.map fun _ c => c.quiet st q⟩)) fun v' sel _ _ ⟨_,z',h'⟩ => ?_
  refine SSteps.bind (SSteps.option (R := fun t b _ => t = v' ∧ b ∈ bs)
    fun _ e => ⟨rfl,List.mem_of_getElem? e⟩) fun _ b _ _ ⟨e,m⟩ => ?_
  subst e
  exact SSteps.bind (placeLift (check_bit z' h' m)) fun _ _ _ _ h => SSteps.pure h

end

section
variable {old : List Word} {s₀ s t : Builder} {q : Placements} {a b v : Val}

private theorem mulByOne (run : (a.mul (.constant 1)).run s = some (v,t)) : v = a ∧ t = s := by
  obtain ⟨ac,k⟩ := a
  cases ac <;> simpa [Val.mul,Val.scale,Val.constant] using run.symm

private def PowerOffset (v : Val) : Prop := v.offset = 0 ∨ v.offset = 1

private theorem powerOffset {bs : List Val} (h : ∀ b ∈ bs, Bit s b)
    (run : (Universal.powerOf bs).run s = some (v,t)) (st : PinState s) : PowerOffset v := by
  unfold Universal.powerOf at run
  refine Ends.fold bound_mark (R := fun _ x => PowerOffset x) (fun _ _ => by repeat quiet_step)
    (.inr rfl) (fun u p x m _ hp => ?_) _ _ run st trivial
  intro y w hy su _
  obtain ⟨d,u1,hd,k⟩ := build_bind hy
  obtain ⟨f,u2,hf,hm⟩ := build_bind k
  have off : x.1.offset = 0 := by rcases h _ (List.fst_mem_of_mem_zipIdx m) with e | ⟨_,e,_⟩ <;> rw [e] <;> rfl
  have one : f.offset = 1 := by rw [add_offset hf,mul_offset_zero hd su (.inl off)]; exact add_zero _
  have q1 := Val.mul_quiet _ _ hd su.size
  have su2 := (q1.trans (Val.add_quiet _ _ hf (q1.values su.size))).state su
  obtain ⟨fc,fk⟩ := f
  cases one
  cases fc with
  | none => rw [(mulByOne hm).1]; exact hp
  | some c =>
    cases hc : p.cells with
    | some d => exact .inl (mul_cells hm su2 hc rfl).2.2
    | none =>
      rcases hp with z | e
      · exact .inl (mul_offset_zero hm su2 (.inl z))
      rcases mul_none_left hm hc with ⟨bad,_⟩ | ⟨_,_,hs⟩
      · cases bad
      rw [e] at hs
      rw [(scale_one hs).1]; exact .inr rfl

private theorem within_run (bs steps : List Val) (hb : ∀ b ∈ bs, b.offset = 0) :
    SSteps old s₀ s q (List.foldlM (fun within (x : Val × Val) => do
      let d ← liftM (x.2.add (Val.constant 1))
      let e ← liftM (x.1.mul d)
      let f ← liftM ((Val.constant 1).add e)
      liftM (within.mul f)) (Val.constant 1) (bs.zip steps) : StateT Placements Build Val)
      fun t v _ => (Quiet s t ∧ OneOr v) ∧ (bs = [] → v = .constant 1) := by
  refine BSteps.with (SSteps.fold (R := fun t v _ => Quiet s t ∧ OneOr v) ⟨Quiet.refl _,.inl rfl⟩
    fun u p x _ m _ ⟨qu,hp⟩ => ?_)
    (by intro x t run _ e; subst e; cases run; rfl)
  refine SSteps.bind (placeLift (BSteps.calm (Val.add_quiet _ _))) fun _ _ _ _ q1 => ?_
  refine SSteps.bind (placeLift (BSteps.runs (R := fun _ e => e.offset = 0) (Val.mul_quiet _ _)
    fun _ _ run st _ => mul_offset_zero run st (.inl (hb _ (List.of_mem_zip m).1)))) fun _ _ _ _ ⟨q2,h2⟩ => ?_
  refine SSteps.bind (placeLift (BSteps.runs (R := fun _ f => OneOr f) (Val.add_quiet _ _)
    fun f _ run _ _ => ?_)) fun _ _ _ _ ⟨q3,h3⟩ => ?_
  · have one : f.offset = 1 := by rw [add_offset run,h2]; exact add_zero _
    obtain ⟨c,k⟩ := f
    cases one; cases c
    · exact .inl rfl
    · exact .inr (by simp)
  exact placeLift ((BSteps.runs (R := fun _ v => OneOr v) (Val.mul_quiet _ _)
    fun _ _ run st _ => (mul_cells_or_one run st hp h3).1).mono fun _ _ ⟨q4,h4⟩ =>
      ⟨(((qu.trans q1).trans q2).trans q3).trans q4,h4⟩)

private theorem PowerOffset.upper (ha : PowerOffset a) (hb : PlacementPower b) :
    (words (a.offset + b.offset))[1] = 0 ∧ (words (a.offset + b.offset))[2] = 0 := by
  obtain ⟨k,hk⟩ := hb.1
  rcases ha with h | h <;> rw [h,hk]
  · rw [zero_add]; exact ⟨rfl,rfl⟩
  · have add : ((0 : K) + 0).lane = 0 := by rw [add_zero]; rfl
    exact ⟨add,add⟩

private theorem gate_check {n : Nat} (run : (a.assertEq b).run s = some ((),t)) (st : PinState s)
    (z : ZeroPins s) (pos : 0 < n) (fresh : GateOut n s a) (off : PowerOffset a)
    (base : PlacementPower b) (older : Marked (Off (· < n)) s b) : ZeroPins t := by
  obtain ⟨x,hx,al,lo,new⟩ := fresh
  have nz := Nat.ne_of_gt (Nat.lt_of_lt_of_le pos lo)
  refine ZeroPins.assertEq run z st ?_
  unfold ZeroSafe
  rw [hx]
  cases hy : b.cells with
  | none => exact zeroSafe_alone_constant al nz st (off.upper base)
  | some y =>
    have bound := GateOut.le_size (v := a) ⟨x,hx,al,lo,new⟩
    refine ⟨fun i => ⟨(al.fresh st i).1,Nat.lt_of_lt_of_le (older y hy i) bound⟩,fun _ => ?_,
      fun _ _ i _ => (al.fresh st i).2⟩
    intro i hi _
    by_cases h : (x.toList.zip y.toList)[i].1 = 0
    · left
      have hi3 : i < 3 := by simpa using hi
      simp only [List.getElem_zip,Vector.getElem_toList] at h ⊢
      obtain ⟨_,y1,y2⟩ := base.2 _ hy
      match i, hi3 with
      | 0, _ => exact absurd h nz
      | 1, _ => rw [h,y1]
      | 2, _ => rw [h,y2]
    · exact .inr (fresh_pairs al new (older y hy) hi h)

end

section
variable {old : List Word} {s₀ s t : Builder} {q : Placements} {low high rhs : Val}

private def Different (high low : Val) : Prop :=
  ∃ x, high.cells = some x ∧ ∀ y, low.cells = some y → y ≠ x

private theorem carry_run {i : Word} {m : Val} (run : (mux (.ofWord i) high low).run s = some (m,t))
    (st : PinState s) (diff : Different high low) (bound : Marked Bound s low) :
    GateOut s.parent.size t m ∧ m.offset = low.offset := by
  have nz : Val.ofWord i ≠ .constant 0 := by intro h; cases h
  have no : Val.ofWord i ≠ .constant 1 := by intro h; cases h
  simp only [mux,nz,no,↓reduceIte] at run
  obtain ⟨d,u,hd,k⟩ := build_bind run
  obtain ⟨p,v,hp,ha⟩ := build_bind k
  obtain ⟨x,hx,ne⟩ := diff
  obtain ⟨c,hc⟩ : ∃ c, d.cells = some c := by
    cases hy : low.cells with
    | none => rw [(add_none_right hd hy).1]; exact ⟨x,hx⟩
    | some y =>
      rcases add_run hd hx hy with ⟨e,_⟩ | ⟨_,c,_,e⟩
      · exact absurd e.symm (ne y hy)
      · exact ⟨c,e⟩
  have q1 := Val.add_quiet _ _ hd st.size
  have su := q1.state st
  have q2 := Val.mul_quiet _ _ hp su.size
  exact ⟨add_gate ha (q2.state su) ((mul_gate hp su rfl hc).mono q1.size)
    (fun y hy => bound y hy),by rw [add_offset ha,(mul_cells hp su rfl hc).2.2,zero_add]⟩

private def Checked (n : Nat) (s : Builder) (rhs lhs : Val) : Prop :=
  GateOut n s lhs ∧ PowerOffset lhs ∨ lhs = .constant 1 ∧ (rhs.cells = none ∨ AloneVal s rhs)

private theorem checked_zero {lhs : Val} (z : ZeroPins s) (pos : 0 < s₀.parent.size)
    (lhsOk : Checked s₀.parent.size s rhs lhs) (base : PlacementPower rhs)
    (older : Marked (Off (· < s₀.parent.size)) s rhs) (mark : Marked (Fenced old s₀.parent.size) s rhs) :
    BSteps old s₀ s (lhs.assertEq rhs) fun t _ => ZeroPins t := by
  intro x t run r
  rcases lhsOk with ⟨fresh,off⟩ | ⟨rfl,single⟩
  · obtain ⟨rt,le,-⟩ := assert_fenced (.inl fresh.alone) (fresh.fenced (Nat.le_refl _) r.state) mark x t run r
    exact ⟨rt,le,gate_check run r.state z pos fresh off base older⟩
  · have safe : AloneVal s (Val.constant 1) ∨ AloneVal s rhs ∨ (Val.constant 1).cells = none ∧ rhs.cells = none :=
      .inr (single.symm.imp_right fun h => ⟨rfl,h⟩)
    obtain ⟨rt,le,-⟩ := assert_fenced safe (Marked.constant 1) mark x t run r
    refine ⟨rt,le,ZeroPins.assertEq run z r.state ?_⟩
    rcases single with none | ⟨d,hd,al⟩
    · unfold ZeroSafe; rw [none]; trivial
    · unfold ZeroSafe; rw [hd]
      exact zeroSafe_alone_constant al (base.2 _ hd).1 r.state
        (PowerOffset.upper (a := .constant 1) (.inr rfl) base)

private theorem block_zero {width carried g position : Nat} {source : Source} {steps : List Val}
    (pos : 0 < s₀.parent.size) (z : ZeroPins s) (base : PlacementPower rhs)
    (older : Marked (Off (· < s₀.parent.size)) s rhs) (mark : Marked (Fenced old s₀.parent.size) s rhs)
    (off : PowerOffset low) (bound : Marked Bound s low)
    (side : carried = 1 ∧ Different high low ∨ width = 0 ∧ carried = 0 ∧ Checked s₀.parent.size s rhs low) :
    SSteps old s₀ s q (do
      let bits ← liftM (hints position 0 (width + carried))
      let within ← List.foldlM (fun within (x : Val × Val) => do
        let a ← liftM (x.2.add (Val.constant 1))
        let b ← liftM (x.1.mul a)
        let c ← liftM ((Val.constant 1).add b)
        liftM (within.mul c)) (Val.constant 1) ((List.take width bits).zip steps)
      let m ← liftM (mux (bits.getD width (Val.constant 0)) high low)
      let lhs ← liftM (m.mul within)
      liftM (lhs.assertEq rhs)
      pure (Place.grouped g source (List.take width bits) (bits.getD width (Val.constant 0))) :
        StateT Placements Build Place) fun t _ _ => ZeroPins t := by
  refine SSteps.bind (placeLift (hints_clean _ _ _ z)) fun u bs _ su ⟨r,zu,_,_,hint⟩ => ?_
  obtain ⟨len,words⟩ := hint rfl
  refine SSteps.bind (within_run _ steps (fun b m => by
    obtain ⟨i,rfl⟩ := words b (List.mem_of_mem_take m); rfl)) fun v within _ uv ⟨⟨qv,hw⟩,empty⟩ => ?_
  have zv := zu.quiet r.state qv
  have stv := qv.state r.state
  refine SSteps.bind (placeLift (BSteps.runs (R := fun t m =>
    (GateOut s₀.parent.size t m ∧ PowerOffset m) ∨ (within = .constant 1 ∧ Checked s₀.parent.size t rhs m))
    (mux_quiet _ _ _) fun m t run st le => ?_)) fun w m _ vw ⟨qw,hm⟩ => ?_
  · rcases side with ⟨rfl,diff⟩ | ⟨rfl,rfl,one⟩
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega),Option.getD_some] at run
      obtain ⟨i,hi⟩ := words _ (List.getElem_mem _)
      rw [hi] at run
      obtain ⟨g,e⟩ := carry_run run st diff (bound.bound_grow (Nat.le_trans su uv))
      exact .inl ⟨g.mono le,by unfold PowerOffset; rw [e]; exact off⟩
    · have e := List.eq_nil_of_length_eq_zero len
      rw [e,List.getD_nil,mux_zero] at run
      cases run
      refine .inr ⟨empty rfl,?_⟩
      rcases one with ⟨⟨d,hd,al,lo,nw⟩,ho⟩ | ⟨e,h⟩
      · exact .inl ⟨⟨d,hd,(Pins.Front.AloneCells.reach al r (by simp)).quiet qv,lo,nw⟩,ho⟩
      · exact .inr ⟨e,h.imp_right fun a => (Pins.Front.AloneVal.reach a r).quiet qv⟩
  refine SSteps.bind (placeLift (BSteps.runs (R := fun t lhs => Checked s₀.parent.size t rhs lhs)
    (Val.mul_quiet _ _) fun lhs t run st le => ?_)) fun t lhs _ wt ⟨qt,hl⟩ => ?_
  · rcases hw with e | ne
    · subst e
      obtain ⟨rfl,rfl⟩ := mulByOne run
      exact hm.elim .inl (·.2)
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp ne
    obtain ⟨⟨x,hx,_⟩,_⟩ := hm.resolve_right fun h => ne (h.1 ▸ rfl)
    exact .inl ⟨(mul_gate run st hx hy).mono le,.inl (mul_cells run st hx hy).2.2⟩
  exact SSteps.bind (placeLift (checked_zero (zv.quiet stv (qw.trans qt)) pos hl base
    (fun x hx => older x hx) (mark.fenced_grow (by omega)))) fun _ _ _ _ h => SSteps.pure h

end

section
variable {s₀ s : Builder} {q : Placements}

private def Powers (s : Builder) (blocks : List Block) : Prop :=
  ∀ b ∈ blocks, PlacementPower b.power ∧ Marked Bound s b.power

private theorem Powers.grow {bs : List Block} {t : Builder} (h : Powers s bs) (le : s.parent.size ≤ t.parent.size) :
    Powers t bs := fun b m => ⟨(h b m).1,(h b m).2.bound_grow le⟩

private theorem Powers.mark {bs : List Block} {b : Block} (h : Powers s bs) (m : b ∈ bs) :
    Marked (Fenced (powerWords bs) s.parent.size) s b.power := fun x hx =>
  ⟨fun i => .inr (.inl (List.mem_flatMap.mpr ⟨b,m,by rw [hx]; simp⟩)),(h b m).2 x hx⟩

private theorem group_tail {cube width carried offset : Nat} {source : Source} {step : Val} {run : List Block}
    {low high : List Val} (st : PinState s) (z : ZeroPins s) (pos : 0 < s₀.parent.size)
    (le : s₀.parent.size ≤ s.parent.size) (lowBits : ∀ b ∈ low, Bit s b) (highBits : ∀ b ∈ high, Bit s b)
    (powers : Powers s₀ run)
    (side : carried = 1 ∧ (∃ b ∈ high, b ≠ .constant 0) ∨ width = 0 ∧ carried = 0 ∧
      ∃ b, run = [b] ∧ (b.power.cells = none ∨ AloneVal s b.power)) :
    SSteps (powerWords run) s₀ s q (do
      let lowPower ← liftM (powerOf low)
      let highPower ← liftM (powerOf high)
      let steps ← List.foldlM (fun (x : List Val × Val) (_ : Nat) => do
        let d ← liftM (x.2.mul x.2)
        pure (x.1 ++ [x.2], d)) ([], step) (List.range width)
      let p ← get
      let groups ← liftM p.groups[cube]?
      let places ← (run.zip (List.range' offset run.length)).mapM fun x => do
        let bits ← liftM (hints x.2 0 (width + carried))
        let within ← List.foldlM (fun within (x : Val × Val) => do
          let a ← liftM (x.2.add (Val.constant 1))
          let b ← liftM (x.1.mul a)
          let c ← liftM ((Val.constant 1).add b)
          liftM (within.mul c)) (Val.constant 1) ((List.take width bits).zip steps.1)
        let m ← liftM (mux (bits.getD width (Val.constant 0)) highPower lowPower)
        let lhs ← liftM (m.mul within)
        liftM (lhs.assertEq x.1.power)
        pure (Place.grouped groups.length source (List.take width bits) (bits.getD width (Val.constant 0)))
      modify fun placements =>
        { placements with groups := placements.groups.setIfInBounds cube (groups ++ [⟨source,width,#v[low,high]⟩]) }
      pure places : StateT Placements Build (List Place))
      fun t _ _ => ZeroPins t := by
  refine SSteps.bind (placeLift (BSteps.runs (R := fun t v => PowerOffset v ∧ Marked Bound t v ∧
    (v = .constant 1 ∨ GateOut s.parent.size t v)) (powerOf_quiet _) fun v t h st _ => ?_))
    fun u lP _ su ⟨ql,off,bd,ol⟩ => ?_
  · obtain ⟨ql,ol,-⟩ := powerOf_run lowBits h st
    exact ⟨powerOffset lowBits h st,ol.elim (fun e => e ▸ Marked.constant _) (fun g => g.bound (ql.state st)),ol⟩
  refine SSteps.bind (placeLift (BSteps.runs (R := fun _ v => (∃ b ∈ high, b ≠ .constant 0) → Different v lP)
    (powerOf_quiet _) fun v _ h st _ nz => ?_)) fun u' hP _ su' ⟨qh,diff⟩ => ?_
  · obtain ⟨x,hx,_,lo,_⟩ := (powerOf_run (fun b m => (highBits b m).grow su) h st).2.2 nz
    exact ⟨x,hx,fun y hy => ne_of_new (bd y hy) lo⟩
  refine SSteps.bind (SSteps.fold (R := fun t _ _ => Quiet u' t) (Quiet.refl _)
    fun _ _ _ _ _ _ q => SSteps.bind (placeLift (BSteps.calm (Val.mul_quiet _ _)))
      fun _ _ _ _ q' => SSteps.pure (q.trans q')) fun v steps _ uv qs => ?_
  refine SSteps.get (SSteps.bind (SSteps.option (R := fun t _ _ => t = v) fun _ _ => rfl)
    fun t groups _ _ e => ?_)
  subst t
  have zv := z.quiet st (ql.trans (qh.trans qs))
  refine SSteps.bind (R := fun t _ _ => ZeroPins t) ?_ fun t places _ _ zt =>
    SSteps.bind (SSteps.modify (Q := fun u _ _ => ZeroPins u) zt) fun _ _ _ _ z' => SSteps.pure z'
  rcases side with ⟨rfl,nz⟩ | ⟨rfl,rfl,b,rfl,single⟩
  · refine BSteps.mono (SSteps.list (Q := fun _ _ => True) (fun t _ => ZeroPins t)
      (fun _ _ => trivial) zv (fun w x _ m vw zw => ?_)) fun _ _ h => h.2
    have mb := (List.of_mem_zip m).1
    exact BSteps.mono (block_zero pos zw (powers _ mb).1 (fun y hy => (powers _ mb).2 y hy)
      ((powers.mark mb).fenced_grow (by omega)) off (bd.bound_grow (by omega)) (.inl ⟨rfl,diff nz⟩))
      fun _ _ h => ⟨trivial,h⟩
  · have ok : Checked s₀.parent.size v b.power lP := by
      rcases ol with e | g
      · exact .inr ⟨e,single.imp_right fun a => a.quiet (ql.trans (qh.trans qs))⟩
      · exact .inl ⟨(g.quiet (qh.trans qs)).mono le,off⟩
    have m := List.mem_singleton_self b
    exact BSteps.mono (SSteps.single (block_zero pos zv (powers b m).1 (fun y hy => (powers b m).2 y hy)
      ((powers.mark m).fenced_grow (by omega)) off (bd.bound_grow (by omega)) (.inr ⟨rfl,rfl,ok⟩)))
      fun _ _ ⟨_,_,h⟩ => h

private theorem group_zero (cube : Nat) (run : List Block) (top : Nat)
    (lowValue : ∀ (a : Source) (k : Kappa), q.kappas[a]? = some k → k.oneHot.low ≤ k.oneHot.value)
    (powers : Powers s run) (single : ∀ b, run = [b] → b.power.cells = none ∨ AloneVal s b.power)
    (st : PinState s) (z : ZeroPins s) :
    SSteps (powerWords run) s s q (Placements.group cube run top) fun t _ _ => ZeroPins t := by
  unfold Placements.group
  cases run with
  | nil => exact SSteps.failure
  | cons first tail =>
  dsimp only
  refine SSteps.get (SSteps.bind (SSteps.option (R := fun u k _ => u = s ∧ k.oneHot.low ≤ k.oneHot.value)
    fun k e => ⟨rfl,lowValue _ k e⟩) fun u1 kappa _ _ ⟨e,lv⟩ => ?_)
  subst u1
  refine SSteps.get (SSteps.bind (SSteps.option (R := fun u _ _ => u = s) fun _ _ => rfl)
    fun u2 above _ _ e => ?_)
  subst u2
  refine SSteps.bind (SSteps.alone (Nat.le_refl _) fun _ _ _ => candidate_zero _ _ _ _ _ _ z)
    fun u low _ su ⟨r,zu,lb,_⟩ => ?_
  have pos := Nat.zero_lt_of_lt st.base
  split
  · refine SSteps.bind (SSteps.alone su fun _ _ _ => candidate_zero _ _ _ _ _ _ zu)
      fun v high _ uv ⟨r',zv,hb,nz⟩ => ?_
    refine group_tail r'.state zv pos (su.trans uv) (fun b m => (lb b m).grow uv) hb powers (.inl ⟨rfl,nz ?_⟩)
    rw [Nat.shiftLeft_eq]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right lv _))
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · rename_i one
    obtain rfl : tail = [] := by simpa using one
    simp only [pure_bind]
    exact group_tail r.state zu pos su lb (by simp) powers
      (.inr ⟨rfl,rfl,first,rfl,(single first rfl).imp_right fun a => Pins.Front.AloneVal.reach a r⟩)

end

section
variable {s₀ s t : Builder} {q : Placements} {run : List Block} {rest : List (List Block)}

private def Low (q : Placements) : Prop :=
  ∀ (a : Source) (k : Kappa), q.kappas[a]? = some k → k.oneHot.low ≤ k.oneHot.value

private structure Pending (s : Builder) (rs : List (List Block)) : Prop where
  zero : ZeroPins s
  powers : ∀ r ∈ rs, Powers s r
  alone : ∀ b, [b] ∈ rs → b.power.cells = none ∨ AloneVal s b.power
  apart : rs.Pairwise fun r r' => r'.length = 1 → ∀ b ∈ r, ∀ c ∈ r', Pins.Front.Apart b.power c.power

private theorem Pending.drop (h : Pending s (run :: rest)) (r : Reach (powerWords run) s t) (z : ZeroPins t) :
    Pending t rest := by
  obtain ⟨before,after⟩ := List.pairwise_cons.mp h.apart
  refine ⟨z,fun xs m => (h.powers xs (.tail _ m)).grow r.size,fun b m => ?_,after⟩
  refine (h.alone b (.tail _ m)).imp_right fun ⟨x,hx,al⟩ => ⟨x,hx,fun i => (al i).imp_right fun ⟨a,d⟩ =>
    ⟨r.alone _ a fun hw => ?_,d⟩⟩
  obtain ⟨c,mc,mw⟩ := List.mem_flatMap.mp hw
  split at mw
  · exact a.ne_zero (before [b] m rfl c mc b List.mem_cons_self _ x (by assumption) hx _ mw (by simp))
  · cases mw

private theorem Pending.keep (h : Pending s rest) (r : Reach [] s t) (z : ZeroPins t) : Pending t rest :=
  ⟨z,fun xs m => (h.powers xs m).grow r.size,
    fun b m => (h.alone b m).imp_right fun a => Pins.Front.AloneVal.reach a r,h.apart⟩

private def Ready (P : List (Option Place) → Prop) (q : Placements) := Low q ∧ P q.columns

variable {P : List (Option Place) → Prop}

private theorem grouped_zero {cube top : Nat} (low : Ready P q) (h : Pending s (run :: rest)) :
    SSteps (List.range s₀.parent.size) s₀ s q (Placements.group cube run top) fun t ps q' =>
      Ready P q' ∧ Pending t rest ∧ List.Forall₂ FixedOk run ps := by
  intro x t hr r
  have powers := h.powers run List.mem_cons_self
  have single (b : Block) (e : run = [b]) := h.alone b (e ▸ List.mem_cons_self)
  obtain ⟨rt,le,zt⟩ := group_zero cube run top low.1 powers single r.state h.zero _ _ hr (Reach.refl r.state)
  obtain ⟨-,-,low',grouped⟩ := group_steps cube run top (Nat.le_refl _) low (fun _ _ h => h) low.1
    (fun b m => powers.mark m) single _ _ hr (Reach.refl r.state)
  exact ⟨⟨rt.state,Nat.le_trans r.size le,fun _ a n => absurd (List.mem_range.mpr a.bound) n⟩,le,low',
    h.drop rt zt,grouped.imp fun _ _ ⟨_,_,_,_,e⟩ _ _ e' => by rw [e] at e'; cases e'⟩

private theorem constant_test {α : Type} (xs : List α) (power : α → Val) :
    SSteps (List.range s₀.parent.size) s₀ s q (xs.allM fun x => do
      let v ← liftM (power x).value
      pure (decide (power x = Val.constant v))) fun t c q' =>
        t = s ∧ q' = q ∧ (c = true → ∀ x ∈ xs, (power x).cells = none) := by
  induction xs with
  | nil => rw [List.allM_nil]; exact SSteps.pure ⟨rfl,rfl,by simp⟩
  | cons x xs ih =>
    rw [List.allM_cons]
    refine SSteps.bind (R := fun t c q' => t = s ∧ q' = q ∧ (c = true → (power x).cells = none))
      ?_ fun u c q' _ ⟨e,e',hc⟩ => ?_
    · intro y t run r
      cases run
      exact ⟨r,Nat.le_refl _,rfl,rfl,fun e => by rw [of_decide_eq_true e]; rfl⟩
    subst u q'
    split
    · rename_i yes
      exact BSteps.mono ih fun _ _ ⟨a,b,all⟩ => ⟨a,b,fun e y m =>
        (List.mem_cons.mp m).elim (fun eq => eq ▸ hc yes) (all e y)⟩
    · exact SSteps.pure ⟨rfl,rfl,by simp⟩

private theorem fixed_bits {v : Val} (none : v.cells = none) (i top : Nat) :
    SSteps (List.range s₀.parent.size) s₀ s q (StateT.lift (exponentBits v i 0 top)) fun t _ q' =>
      t = s ∧ q' = q := by
  refine SSteps.lift ?_
  intro bs t run r
  obtain ⟨c,k⟩ := v
  cases none
  obtain ⟨v,u,hv,k1⟩ := build_bind run
  have value : v = k ∧ u = s := by simpa [Val.value,Val.assigned] using hv.symm
  obtain ⟨rfl,rfl⟩ := value
  split at k1
  · obtain ⟨_,u,hv,k2⟩ := build_bind k1
    cases hv
    obtain ⟨_,_,hg,ret⟩ := build_bind k2
    obtain ⟨-,rfl⟩ := guard_run hg
    cases ret; exact ⟨r,Nat.le_refl _,rfl,rfl⟩
  · contradiction

private theorem run_zero {cube top : Nat} (low : Ready P q) (h : Pending s (run :: rest)) :
    SSteps (List.range s₀.parent.size) s₀ s q (do
      let c ← run.allM fun block => do
        let v ← liftM block.power.value
        pure (decide (block.power = Val.constant v))
      if c = true then run.mapM fun block => do
          let bits ← liftM (exponentBits block.power block.index 0 top)
          pure (Place.fixed bits block.kappa)
        else Placements.group cube run top)
      fun t ps q' => Ready P q' ∧ Pending t rest ∧ List.Forall₂ FixedOk run ps := by
  refine SSteps.bind (constant_test run Block.power) fun u c q' _ ⟨e,e',hc⟩ => ?_
  subst u q'
  split
  · rename_i yes
    refine BSteps.mono (SSteps.forall₂ (Q := FixedOk) (fun t q' => t = s ∧ q' = q) ⟨rfl,rfl⟩
      fun _ b _ m _ ⟨e,e'⟩ => SSteps.bind (fixed_bits (hc yes b m) _ _) fun _ _ _ _ ⟨a,b⟩ =>
        SSteps.pure ⟨fun _ _ _ => hc yes _ m,a.trans e,b.trans e'⟩) fun t p ⟨fix,et,ep⟩ => ?_
    refine ⟨ep ▸ low,et ▸ ?_,fix⟩
    exact ⟨h.zero,fun x m => h.powers _ (.tail _ m),fun b m => h.alone b (.tail _ m),
      (List.pairwise_cons.mp h.apart).2⟩
  · exact grouped_zero low h

end

section
variable {s₀ s : Builder} {q : Placements} {rest : List (List Block)}

variable {P : List (Option Place) → Prop}

private theorem runs_zero (cube top : Nat) (rs : List (List Block)) (low : Ready P q) (h : Pending s (rs ++ rest)) :
    SSteps (List.range s₀.parent.size) s₀ s q (rs.mapM fun run => do
      let c ← run.allM fun block => do
        let v ← liftM block.power.value
        pure (decide (block.power = Val.constant v))
      if c = true then run.mapM fun block => do
          let bits ← liftM (exponentBits block.power block.index 0 top)
          pure (Place.fixed bits block.kappa)
        else Placements.group cube run top)
      fun t ps q' => Ready P q' ∧ Pending t rest ∧ List.Forall₂ FixedOk rs.flatten ps.flatten := by
  induction rs generalizing s q with
  | nil => exact SSteps.pure ⟨low,h,.nil⟩
  | cons run rs ih =>
    rw [List.mapM_cons]
    refine SSteps.bind (run_zero (run := run) (rest := rs ++ rest) low h) fun _ _ _ _ ⟨lu,hu,ok⟩ => ?_
    exact SSteps.bind (ih lu hu) fun _ _ _ _ ⟨lt,ht,oks⟩ => SSteps.pure ⟨lt,ht,List.rel_append ok oks⟩

private abbrev splitRuns (bs : List Block) := bs.splitBy fun a b => a.kappa == b.kappa

private theorem place_zero (cube top : Nat) (bs : List Block) (low : Ready P q) (h : Pending s (splitRuns bs ++ rest)) :
    SSteps (List.range s₀.parent.size) s₀ s q (Placements.place cube bs top)
      fun t ps q' => Ready P q' ∧ Pending t rest ∧ List.Forall₂ FixedOk bs ps := by
  unfold Placements.place
  dsimp only
  refine SSteps.bind (runs_zero cube top _ low h) fun _ _ _ _ ⟨lt,ht,ok⟩ => SSteps.pure ⟨lt,ht,?_⟩
  rwa [List.flatten_splitBy] at ok

private theorem side_zero (cube top count : Nat) (bs : List Block) (low : Low q)
    (h : Pending s (splitRuns bs ++ rest)) :
    SSteps (List.range s₀.parent.size) s₀ s q (do
      guard (count ≤ bs.length)
      let ps ← Placements.place cube bs top
      pure #v[ps.take (bs.length - count), ps.drop (bs.length - count)])
      fun t _ q' => Low q' ∧ Pending t rest := by
  refine SSteps.bind (SSteps.guard (R := fun t _ q' => Low q' ∧ Pending t (splitRuns bs ++ rest))
    fun _ => ⟨low,h⟩) fun _ _ _ _ ⟨l,h⟩ => ?_
  exact SSteps.bind (place_zero (P := fun _ => True) cube top bs ⟨l,trivial⟩ h)
    fun _ _ _ _ ⟨lt,ht,_⟩ => SSteps.pure ⟨lt.1,ht⟩

private theorem slots_zero {slots : List (Nat × Block)} {qk : Block} {width top : Nat}
    (low : Low q) (h : Pending s rest)
    (fixed : ∀ bits k, q.columns[LeanVM.Protocol.Verifier.qkeccak]?.join = some (.fixed bits k) →
      PlacementPower qk.power ∧ qk.power.cells = none) :
    SSteps (List.range s₀.parent.size) s₀ s q (Placements.placeSlots slots qk width top)
      fun t _ q' => Low q' ∧ Pending t rest := by
  unfold Placements.placeSlots
  refine SSteps.bind (constant_test slots (·.2.power)) fun u c q' _ ⟨e,e',hc⟩ => ?_
  subst u q'
  split
  · rename_i yes
    refine SSteps.bind (SSteps.loop (R := fun t _ q' => Low q' ∧ Pending t rest) ⟨low,h⟩
      fun v x _ p m _ ⟨l,h⟩ => ?_) fun _ _ _ _ h => SSteps.pure h
    refine SSteps.bind (fixed_bits (hc yes x m) _ _) fun t _ p' _ ⟨e,e'⟩ => ?_
    subst t p'
    exact SSteps.bind (SSteps.modify (Q := fun t _ q' => Low q' ∧ Pending t rest) ⟨l,h⟩)
      fun _ _ _ _ h => SSteps.pure h
  · have grouped (g : Nat) {u : Builder} {p : Placements} (hp : Low p ∧ Pending u rest) :
        SSteps (List.range s₀.parent.size) s₀ u p (do
          for (column, block) in slots do
            let slot ← liftM (LeanVM.Protocol.Verifier.keccakSlot column)
            let window := (List.range width).map fun m => Val.constant (if slot.testBit m then 1 else 0)
            modify fun placements => { placements with
              columns := placements.columns.set column (some (.grouped g block.kappa window (.constant 0))) }
          pure () : StateT Placements Build Unit) fun t _ q' => Low q' ∧ Pending t rest := by
        refine SSteps.bind (SSteps.loop (R := fun t _ q' => Low q' ∧ Pending t rest) hp
          fun _ _ _ _ _ _ ⟨l,h⟩ => ?_) fun _ _ _ _ h => SSteps.pure h
        exact SSteps.bind (SSteps.option (R := fun t _ q' => Low q' ∧ Pending t rest) fun _ _ => ⟨l,h⟩)
          fun _ _ _ _ ⟨l,h⟩ => SSteps.bind (SSteps.modify (Q := fun t _ q' => Low q' ∧ Pending t rest) ⟨l,h⟩)
            fun _ _ _ _ h => SSteps.pure h
    refine SSteps.get (SSteps.bind (SSteps.option (R := fun t place q' =>
      t = s ∧ q' = q ∧ q.columns[LeanVM.Protocol.Verifier.qkeccak]?.join = some place)
      fun _ e => ⟨rfl,rfl,e⟩) fun t place q' _ ⟨e,e',hp⟩ => ?_)
    subst t q'
    split
    · exact SSteps.bind (SSteps.pure (R := fun t _ p => Low p ∧ Pending t rest) ⟨low,h⟩)
        fun _ g _ _ h => grouped g h
    · obtain ⟨base,n⟩ := fixed _ _ hp
      have pre : Pending s ([qk] :: rest) := by
        refine ⟨h.zero,fun r m => ?_,fun b m => ?_,List.pairwise_cons.mpr ⟨?_,h.apart⟩⟩
        · rcases List.mem_cons.mp m with rfl | m
          · intro b mb; rw [List.mem_singleton.mp mb]; exact ⟨base,Marked.none n⟩
          · exact h.powers r m
        · rcases List.mem_cons.mp m with e | m
          · simp only [List.cons.injEq] at e; rw [e.1]; exact .inl n
          · exact h.alone b m
        · intro r _ _ b m _ _ x y hx
          rw [List.mem_singleton.mp m,n] at hx; cases hx
      simp only [Functor.discard,LawfulFunctor.map_const,Function.comp_apply,map_eq_pure_bind,bind_assoc,pure_bind]
      exact SSteps.bind (grouped_zero (P := fun _ => True) ⟨low,trivial⟩ pre)
        fun _ _ _ _ ⟨⟨l,_⟩,h,_⟩ => SSteps.get (grouped _ ⟨l,h⟩)

end

private def FixedColumns (st : Stacking) (cs : List (Option Place)) : Prop :=
  ∀ (i : Nat) bits k, cs[i]? = some (some (Place.fixed bits k)) →
    ∃ b : Block, st.columns[i]? = some (some b) ∧ PlacementPower b.power ∧ b.power.cells = none

private theorem FixedColumns.set {st : Stacking} {cs : List (Option Place)} {i : Nat} {p : Place} {b : Block}
    (h : FixedColumns st cs) (hit : st.columns[i]? = some (some b)) (base : PlacementPower b.power) (ok : FixedOk b p) :
    FixedColumns st (cs.set i (some p)) := by
  intro j bits k e
  by_cases ij : i = j
  · subst j
    rw [List.getElem?_set_self'] at e
    obtain ⟨_,_,hp⟩ := Option.map_eq_some_iff.mp e
    exact ⟨b,hit,base,ok bits k (Option.some.inj hp)⟩
  · rw [List.getElem?_set_ne ij] at e
    exact h _ _ _ e

private theorem stackColumn {st : Stacking} {p : Nat × Block → Bool} {x : Nat × Block}
    (m : x ∈ ((st.columns.zipIdx.filterMap fun (b, i) => b.map (i, ·)).partition p).2) :
    st.columns[x.1]? = some (some x.2) := by
  rw [List.partition_eq_filter_filter] at m
  obtain ⟨⟨b,i⟩,mb,e⟩ := List.mem_filterMap.mp (List.mem_of_mem_filter m)
  obtain ⟨b,rfl,rfl⟩ := Option.map_eq_some_iff.mp e
  exact List.mem_zipIdx_iff_getElem?.mp mb

/-- Placements preserve the class of word 0 when each checked power is a base-field value
with a nonzero first word if it has cells. -/
theorem placementsU_zero_of_base {s₀ s : Builder} {st : Stacking} (l : LeanVM.Protocol.Verifier.Layout)
    (h : PlacementsInput (Late s₀.parent.size) s st)
    (base : ∀ r ∈ checkedRuns st, ∀ b ∈ r, PlacementPower b.power) :
    ZBKeeps [] s₀ s (Placements.new st l) := by
  intro out t run r z
  have start : Pending s (checkedRuns st) :=
    ⟨z,fun xs m b mb => ⟨base xs m b mb,fun x hx => (h.powers xs m b mb x hx).2⟩,h.alone,h.apart⟩
  have stacked : ∀ b ∈ checkedStack st, PlacementPower b.power := by
    intro b m
    rw [← List.flatten_splitBy (fun a b : Block => a.kappa == b.kappa) (checkedStack st)] at m
    obtain ⟨xs,mx,mb⟩ := List.mem_flatten.mp m
    exact base xs (List.mem_flatMap.mpr ⟨checkedStack st,List.mem_cons_self,mx⟩) b mb
  unfold Placements.new at run
  dsimp only at run
  obtain ⟨above,u,ha,k⟩ := build_bind run
  obtain ⟨res,v,hv,ret⟩ := build_bind k
  cases ret
  have qa := Quietly.list _ (fun _ => by repeat (first | apply Val.add_quiet | quiet_step)) ha r.state.size
  have init := start.keep (Reach.of_quiet qa r.state) (z.quiet r.state qa)
  simp only [checkedRuns,List.flatMap_cons,List.flatMap_nil,List.append_nil] at init
  let rest := splitRuns st.sides[0] ++ splitRuns st.sides[1]
  refine (show BSteps (List.range u.parent.size) u u _ (fun t _ => ZeroPins t) from ?_) res t hv
    (Reach.refl (qa.state r.state)) |>.2.2
  show SSteps _ _ _ _ _ fun t _ _ => ZeroPins t
  refine SSteps.bind (place_zero 0 st.stack.high (checkedStack st) (P := FixedColumns st) (rest := rest)
    ⟨h.kappas,fun i bits k e => by simp [List.getElem?_replicate] at e⟩ init)
    fun u1 ps q1 _ ⟨hq1,h1,ok⟩ => ?_
  refine SSteps.bind (SSteps.loop (R := fun t _ q => Ready (FixedColumns st) q ∧ Pending t rest)
    ⟨hq1,h1⟩ fun _ x _ _ mx _ ⟨hq,h⟩ => ?_) fun _ _ q2 _ ⟨hq2,h2⟩ => ?_
  · have m := (List.of_mem_zip mx).1
    have placed := hq.2.set (stackColumn m) (stacked _ (List.mem_map.mpr ⟨_,m,rfl⟩))
      (List.forall₂_zip (List.forall₂_map_left_iff.mp ok) mx)
    exact SSteps.bind (SSteps.modify (Q := fun t _ q => Ready (FixedColumns st) q ∧ Pending t rest)
      ⟨⟨hq.1,placed⟩,h⟩) fun _ _ _ _ h => SSteps.pure h
  refine SSteps.bind (SSteps.option (R := fun t b q => Ready (FixedColumns st) q ∧ Pending t rest ∧
    st.columns[LeanVM.Protocol.Verifier.qkeccak]?.join = some b) fun _ hit => ⟨hq2,h2,hit⟩)
    fun _ qk _ _ ⟨hq3,h3,hit⟩ => ?_
  refine SSteps.bind (slots_zero hq3.1 h3 (fun bits k e => ?_)) fun _ _ _ _ ⟨l4,h4⟩ => ?_
  · obtain ⟨b,hb,hp⟩ := hq3.2 _ bits k (Option.join_eq_some_iff.mp e)
    rw [hb] at hit
    cases hit
    exact hp
  refine SSteps.bind (side_zero 1 _ _ _ l4 h4) fun _ _ _ _ ⟨l5,h5⟩ => ?_
  exact SSteps.bind (side_zero 2 _ _ _ (rest := []) l5 (by simpa using h5))
    fun _ _ _ _ ⟨_,h6⟩ => SSteps.modify h6.zero

end VerifierCircuit.Count
