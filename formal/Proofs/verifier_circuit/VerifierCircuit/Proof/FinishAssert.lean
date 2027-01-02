module

public import VerifierCircuit.Proof.FinishGadgets
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Abel
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.Values

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

def joinAll (pairs : List (Word × Word)) : Build Unit := do
  for (x,y) in pairs do join x y

structure Joined (s t : Builder) : Prop where
  circuit : t.circuit = s.circuit
  values : t.values = s.values
  constants : t.constants = s.constants
  size : t.parent.size = s.parent.size

theorem Joined.allocated {s t : Builder} (j : Joined s t) (hs : Allocated s) : Allocated t := by
  rcases j with ⟨_,v,c,n⟩
  exact ⟨n.trans (hs.size.trans (congrArg Array.size v.symm)), by simpa [v] using hs.base,
    by simpa [v] using hs.zero, by simpa [v] using hs.one, fun k i h => by simpa [v] using hs.pin k i (c ▸ h)⟩

theorem run_joins (pairs : List (Word × Word)) (s : Builder)
    (bound : ∀ e ∈ pairs, e.1 < s.parent.size ∧ e.2 < s.parent.size) :
    ∃ t, (joinAll pairs).run s = some ((),t) ∧ Joined s t ∧
      ∀ w, Copies t.parent w ↔ Copies s.parent w ∧ ∀ e ∈ pairs, w e.1 = w e.2 := by
  induction pairs generalizing s with
  | nil => exact ⟨s,rfl,⟨rfl,rfl,rfl,rfl⟩,fun _ => by simp⟩
  | cons pair pairs ih =>
    obtain ⟨x,y⟩ := pair
    let a := root s.parent x
    let b := root s.parent y
    let u : Builder := { s with parent := s.parent.set! (max a b) (min a b) }
    have he : (join x y).run s = some ((),u) := rfl
    have hu := join_size he
    have bounds := bound (x,y) (by simp)
    obtain ⟨t,hr,hj,hw⟩ := ih u (fun e hm => hu ▸ bound e (List.mem_cons_of_mem _ hm))
    refine ⟨t,?_,⟨hj.circuit,hj.values,hj.constants,hj.size.trans hu⟩,?_⟩
    · simpa [joinAll,List.forIn_cons, bind_assoc, he] using hr
    · intro w
      rw [hw, join_iff w bounds.1 bounds.2 he]
      simp only [List.forall_mem_cons, and_assoc]

private def joinExt (l r : Ext) := joinAll (l.toList.zip r.toList)

private theorem zip_ext (l r : Ext) (w : Word → UInt64) :
    (∀ e ∈ l.toList.zip r.toList, w e.1 = w e.2) ↔ readExt w l = readExt w r := by
  have three (x : Ext) : x.toList = [x[0],x[1],x[2]] := by
    have hx : x = #v[x[0],x[1],x[2]] := by
      ext i hi
      match i, hi with
      | 0, _ | 1, _ | 2, _ => rfl
    exact congrArg Vector.toList hx
  simp [three,List.zip,readExt,E.ext_c_iff]

private theorem run_joinExt {s : Builder} (hs : Allocated s) (l r : Ext) (hl : Bounded l s) (hr : Bounded r s) :
    ∃ t, (joinExt l r).run s = some ((),t) ∧ Joined s t ∧
      ∀ w, Copies t.parent w ↔ Copies s.parent w ∧ readExt w l = readExt w r := by
  obtain ⟨t,he,hj,hw⟩ := run_joins (l.toList.zip r.toList) s (fun e hm =>
    ⟨hs.size ▸ hl _ (List.of_mem_zip hm).1, hs.size ▸ hr _ (List.of_mem_zip hm).2⟩)
  exact ⟨t,he,hj,fun w => (hw w).trans (and_congr_right fun _ => zip_ext l r w)⟩

/-- On two offset-free vectors the recorder joins exactly the corresponding limbs. -/
theorem assertEq_limbs_copies {s b : Builder} (hs : Allocated s) {x y : Ext} (hx : Bounded x s) (hy : Bounded y s)
    (run : ((Val.fromLimbs x).assertEq (.fromLimbs y)).run s = some ((),b)) :
    ∀ w, Copies b.parent w → readExt w x = readExt w y := by
  obtain ⟨t,re,_,joined⟩ := run_joinExt hs x y hx hy
  have form : (Val.fromLimbs x).assertEq (.fromLimbs y) = joinExt x y := by
    simp [Val.assertEq,Val.fromLimbs,Val.limbs,joinExt,joinAll]
  rw [form,re] at run; cases run
  exact fun w h => ((joined w).mp h).2

/-- A successful assertion may also allocate arithmetic cells to materialize an offset. -/
structure Assertion (s t : Builder) (test : (Word → UInt64) → Prop) : Prop where
  allocated : Allocated t
  size : s.values.size ≤ t.values.size
  values : ∀ i < s.values.size, t.values[i]! = s.values[i]!
  raw_read : ∀ w, Raw w t → Raw w s
  raw_write : ∀ w, Agrees w t → Raw w s → Raw w t
  copies : ∀ w, readExt w oneExt = 1 → Raw w t → (Copies t.parent w ↔ Copies s.parent w ∧ test w)

private theorem assert_limbs {s : Builder} (hs : Allocated s) (x : Ext) (hx : Bounded x s)
    (v : Val) (hv : ValBound v s) :
    ∃ t, (do let r ← v.limbs; joinExt x r).run s = some ((),t) ∧
      Assertion s t (fun w => readExt w x = eval w v) := by
  obtain ⟨r,u,he,hu,su,hr⟩ := limbs_replay hs v hv
  obtain ⟨t,hj,j,hw⟩ := run_joinExt hu x r (hx.lift su) hr
  have raw (w : Word → UInt64) : Raw w t ↔ Raw w u := by simp [Raw,j.circuit,j.constants]
  have back (w : Word → UInt64) (h : Raw w u) : Raw w s := by
    -- Reading the gates backwards needs no assumption on the assigned one word.
    obtain ⟨cells,k⟩ := v
    cases cells with
    | none => exact ((constants_emits w _ he).mp h).1
    | some y =>
      by_cases eq : k = 0
      · simp [Val.limbs,eq] at he; obtain ⟨_,rfl⟩ := he; exact h
      · simp only [Val.limbs,ite_eq_right eq,StateT.run_bind] at he
        cases hc : ((words k).mapM Word.constant).run s with
        | none => simp [hc] at he
        | some z =>
          obtain ⟨d,b⟩ := z
          simp [hc] at he
          exact ((constants_emits w _ hc).mp (((gate_emits w _ _ _ he).mp h).1)).1
  refine ⟨t,by simp [he,hj],j.allocated hu,by simpa [j.values] using su.size,
    fun i hi => by simpa [j.values] using su.values i hi,fun w h => back w ((raw w).mp h),?_,?_⟩
  · intro w ha h
    apply (raw w).mpr (su.raw w ?_ h)
    simpa [Agrees,j.values] using ha
  · intro w ho h
    rw [hw w,su.copies w,((limbs_reads w ho v).read he ((raw w).mp h)).2]

private theorem Assertion.imp_iff {s t : Builder} {P Q : (Word → UInt64) → Prop}
    (a : Assertion s t P) (h : ∀ w, P w ↔ Q w) : Assertion s t Q :=
  { a with copies := fun w ho hr => (a.copies w ho hr).trans (and_congr_right fun _ => h w) }

/-- The only failing case is an assertion of unequal constants. Every successful run adds
    exactly the stated equality to the copy constraints after its raw gates have been read. -/
theorem assertEq_spec {s : Builder} (hs : Allocated s) (a b : Val) (ha : ValBound a s) (hb : ValBound b s) :
    match (a.assertEq b).run s with
    | none => ∀ w, eval w a ≠ eval w b
    | some (_,t) => Assertion s t (fun w => eval w a = eval w b) := by
  obtain ⟨ac,k⟩ := a
  obtain ⟨bc,l⟩ := b
  have cancel (q : E) : q + q = 0 := neg_add_cancel q
  have off (k l x y : E) : (x = y + (k+l)) ↔ x+k = y+l := by
    constructor
    · rintro rfl
      calc _ = y + l + (k + k) := by ac_rfl
           _ = y + l := by rw [cancel,add_zero]
    · intro h
      calc x = x + k + k := by rw [add_assoc,cancel,add_zero]
           _ = y + l + k := by rw [h]
           _ = _ := by ac_rfl
  cases ac <;> cases bc
  · by_cases h : k = l
    · subst l
      have run : ((Val.mk none k).assertEq ⟨none,k⟩).run s = some ((),s) := by simp [Val.assertEq,cancel]
      rw [run]
      exact ⟨hs,Nat.le_refl _,fun _ _ => rfl,fun _ => id,fun _ _ => id,fun _ _ _ => by simp⟩
    · have n : k + l ≠ 0 := fun he => h (CharTwo.add_eq_zero.mp he)
      simp [Val.assertEq,n,eval,h]
  · rename_i y
    obtain ⟨t,run,ok⟩ := assert_limbs hs y (hb _ rfl) (.constant (k+l)) (by intro _ he; contradiction)
    change (match (do let r ← (Val.constant (k+l)).limbs; joinExt y r).run s with | none => _ | some (_,_) => _) 
    rw [run]
    exact ok.imp_iff fun w => by simpa [eval,Val.constant,eq_comm,add_comm] using off l k (readExt w y) 0
  · rename_i x
    obtain ⟨t,run,ok⟩ := assert_limbs hs x (ha _ rfl) (.constant (k+l)) (by intro _ he; contradiction)
    change (match (do let r ← (Val.constant (k+l)).limbs; joinExt x r).run s with | none => _ | some (_,_) => _)
    rw [run]
    exact ok.imp_iff fun w => by simpa [eval,Val.constant] using off k l (readExt w x) 0
  · rename_i x y
    obtain ⟨t,run,ok⟩ := assert_limbs hs x (ha _ rfl) ⟨some y,k+l⟩ (fun _ he => hb _ he)
    change (match (do let r ← (Val.mk (some y) (k+l)).limbs; joinExt x r).run s with | none => _ | some (_,_) => _)
    rw [run]
    exact ok.imp_iff fun _ => off k l _ _


theorem assertEq_cells {s : Builder} (hs : Allocated s) {a : Val} (ha : ValBound a s) {d : Ext}
    (hd : Bounded d s) (l : E) :
    ∃ t, (a.assertEq ⟨some d,l⟩).run s = some ((),t) ∧ Assertion s t (fun w => eval w a = eval w ⟨some d,l⟩) := by
  obtain ⟨ac,k⟩ := a
  have hb : ValBound ⟨some d,l⟩ s := by rintro _ ⟨⟩; exact hd
  have spec := assertEq_spec hs _ _ ha hb
  suffices h : ∃ t, ((Val.mk ac k).assertEq ⟨some d,l⟩).run s = some ((),t) by
    obtain ⟨t,run⟩ := h
    exact ⟨t,run,by simpa [run] using spec⟩
  cases ac with
  | none =>
    obtain ⟨t,run,_⟩ := assert_limbs hs d hd (.constant (k+l)) (by intro _ e; contradiction)
    exact ⟨t,run⟩
  | some x =>
    obtain ⟨t,run,_⟩ := assert_limbs hs x (ha x rfl) ⟨some d,k+l⟩ (fun _ he => hb _ he)
    exact ⟨t,run⟩

def Holds (w : Word → UInt64) (s : Builder) := Raw w s ∧ Copies s.parent w

theorem assertEq_reads {s t : Builder} (hs : Allocated s) {a b : Val} (ha : ValBound a s) (hb : ValBound b s)
    (run : (a.assertEq b).run s = some ((),t)) {w : Word → UInt64} (ho : readExt w oneExt = 1)
    (ht : Holds w t) : Holds w s ∧ eval w a = eval w b := by
  have spec := assertEq_spec hs a b ha hb
  rw [run] at spec
  obtain ⟨cp,eq⟩ := (spec.copies w ho ht.1).mp ht.2
  exact ⟨⟨spec.raw_read w ht.1,cp⟩,eq⟩

theorem assertEq_replay {s : Builder} (hs : Allocated s) {a b : Val} (ha : ValBound a s) (hb : ValBound b s)
    (eq : eval (hints s) a = eval (hints s) b) :
    ∃ t, (a.assertEq b).run s = some ((),t) ∧ Assertion s t (fun w => eval w a = eval w b) := by
  have spec := assertEq_spec hs a b ha hb
  cases run : (a.assertEq b).run s with
  | none => rw [run] at spec; exact False.elim (spec _ eq)
  | some z => obtain ⟨⟨⟩,t⟩ := z; exact ⟨t,rfl,by simpa [run] using spec⟩

theorem eval_agrees {s : Builder} {a : Val} (ha : ValBound a s) {w : Word → UInt64} (hw : Agrees w s) :
    eval w a = eval (hints s) a := by
  obtain ⟨ac,k⟩ := a
  cases ac with
  | none => rfl
  | some d => exact congrArg (· + k) (read_agrees hw (ha d rfl))

private theorem base_ext {s : Builder} (hs : Allocated s) {w : Word → UInt64} (hw : Agrees w s) :
    readExt w oneExt = 1 ∧ readExt w zeroExt = 0 := by
  obtain ⟨hz,ho⟩ := base_reads hs hw
  simp [oneExt,zeroExt,readExt,hz,ho]
  exact ⟨rfl,rfl⟩

private theorem free_raw {s t : Builder} {k : E} {a : Val} {w : Word → UInt64}
    (e : (Val.free k).run s = some (a,t)) (h : Raw w t) : Raw w s := by
  simp only [Val.free,StateT.run_map] at e
  cases hf : ((words k).mapM Word.free).run s with
  | none => simp [hf] at e
  | some q =>
    obtain ⟨d,b⟩ := q
    simp [hf] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ((frees_emits w _ hf).mp h).1

theorem assertNonzero_reads {s t : Builder} (hs : Allocated s) {a : Val} (ha : ValBound a s)
    (run : a.assertNonzero.run s = some ((),t)) {w : Word → UInt64}
    (ho : readExt w oneExt = 1) (hz : readExt w zeroExt = 0) (ht : Holds w t) :
    Holds w s ∧ eval w a ≠ 0 := by
  let k := (eval (hints s) a)⁻¹
  obtain ⟨b,u,hb,hu,su,bound,_⟩ := val_free_replay hs k
  obtain ⟨v,r,hm,hr,ur,bv⟩ := mul_replay hu a b (ha.lift su) bound
  have he : (v.assertEq (.constant 1)).run r = some ((),t) := by
    simp only [Val.assertNonzero,Val.value,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at run
    change (do let (b,u) ← (Val.free k).run s; let (v,r) ← (a.mul b).run u;
               (v.assertEq (.constant 1)).run r) = _ at run
    simpa [hb,hm] using run
  obtain ⟨rr,eq⟩ := assertEq_reads hr bv (by intro _ e; contradiction) he ho ht
  obtain ⟨ru,prod⟩ := (mul_reads w ho hz a b).read hm rr.1
  refine ⟨⟨free_raw hb ru,(su.copies w).mp ((ur.copies w).mp rr.2)⟩,?_⟩
  rintro zero
  rw [prod,zero,zero_mul] at eq
  simp [eval,Val.constant] at eq

/-- Replays the inverse witness and the product assertion on nonzero honest inputs. -/
theorem assertNonzero_replay {s : Builder} (hs : Allocated s) {a : Val} (ha : ValBound a s)
    (raw : ∀ w, Agrees w s → Raw w s) (nz : eval (hints s) a ≠ 0) :
    ∃ t, a.assertNonzero.run s = some ((),t) ∧ Allocated t ∧
      ∀ w, Agrees w t → Holds w s → Holds w t := by
  let k := (eval (hints s) a)⁻¹
  obtain ⟨b,u,hb,hu,su,bound,name⟩ := val_free_replay hs k
  obtain ⟨v,r,hm,hr,ur,bv⟩ := mul_replay hu a b (ha.lift su) bound
  have self : Agrees (hints r) r := fun _ _ => rfl
  have au := ur.agrees self
  have as := su.agrees au
  have rraw : Raw (hints r) r := by
    apply ur.raw _ self (su.raw _ au ?_)
    exact raw _ as
  have product := ((mul_reads (hints r) (base_ext hr self).1 (base_ext hr self).2 a b).read hm rraw).2
  have one : eval (hints r) v = 1 := by
    rw [product, name _ au, eval_agrees ha as]
    exact mul_inv_cancel₀ nz
  obtain ⟨t,he,ok⟩ := assertEq_replay hr bv (b := .constant 1) (by intro _ e; contradiction)
    (by simpa [eval,Val.constant] using one)
  have run : a.assertNonzero.run s = some ((),t) := by
    simp only [Val.assertNonzero,Val.value,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure]
    change (do let (b,u) ← (Val.free k).run s; let (v,r) ← (a.mul b).run u;
               (v.assertEq (.constant 1)).run r) = _
    simp [hb,hm,he]
  refine ⟨t,run,ok.allocated,?_⟩
  intro w wt sw
  have wr : Agrees w r := fun i hi =>
    (wt i (Nat.lt_of_lt_of_le hi ok.size)).trans (ok.values i hi)
  have wu := ur.agrees wr
  have rawr := ur.raw w wr (su.raw w wu sw.1)
  have rawt := ok.raw_write w wt rawr
  refine ⟨rawt,(ok.copies w (base_ext hr wr).1 rawt).mpr ⟨(ur.copies w).mpr ((su.copies w).mpr sw.2),?_⟩⟩
  rw [eval_agrees bv wr,one]
  simp [eval,Val.constant]

end VerifierCircuit.Proof
