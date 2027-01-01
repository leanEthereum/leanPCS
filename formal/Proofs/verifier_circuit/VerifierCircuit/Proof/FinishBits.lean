module

public import VerifierCircuit.Proof.FinishAssert
public import VerifierCircuit.Proof.Booleans
import Mathlib.Tactic.Tauto

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

def Base (w : Word → UInt64) : Prop := w 0 = 0 ∧ w 1 = 1

theorem Base.fields {w : Word → UInt64} (h : Base w) : readExt w oneExt = 1 ∧ readExt w zeroExt = 0 := by
  simp [readExt,oneExt,zeroExt,h.1,h.2]
  exact ⟨rfl,rfl⟩

/-- The exact additional checks on a sequence of raw operations and copy joins. -/
structure Checks (s t : Builder) (test : (Word → UInt64) → Prop) : Prop where
  allocated : Allocated t
  size : s.values.size ≤ t.values.size
  values : ∀ i < s.values.size, t.values[i]! = s.values[i]!
  back : ∀ w, Base w → Raw w t → Raw w s
  forward : ∀ w, Agrees w t → Raw w s → Raw w t
  copies : ∀ w, Base w → Raw w t → (Copies t.parent w ↔ Copies s.parent w ∧ test w)

theorem Checks.agrees {s t : Builder} {P : (Word → UInt64) → Prop} (h : Checks s t P) {w : Word → UInt64}
    (hw : Agrees w t) : Agrees w s := fun i hi => (hw _ (Nat.lt_of_lt_of_le hi h.size)).trans (h.values i hi)

private theorem Checks.id {s : Builder} (hs : Allocated s) : Checks s s (fun _ => True) :=
  ⟨hs,Nat.le_refl _,fun _ _ => rfl,fun _ _ h => h,fun _ _ h => h,fun _ _ _ => by simp⟩

theorem Checks.comp {s t u : Builder} {P Q R : (Word → UInt64) → Prop} (f : Checks s t P) (g : Checks t u Q)
    (eq : ∀ w, Base w → Raw w u → (P w ∧ Q w ↔ R w)) : Checks s u R := by
  refine ⟨g.allocated,Nat.le_trans f.size g.size,fun i hi =>
    (g.values i (Nat.lt_of_lt_of_le hi f.size)).trans (f.values i hi),
    fun w base h => f.back w base (g.back w base h),fun w h hr => g.forward w h (f.forward w (g.agrees h) hr),?_⟩
  intro w base raw
  rw [g.copies w base raw,f.copies w base (g.back w base raw),and_assoc,eq w base raw]

private theorem ext_checks {s t : Builder} (ht : Allocated t) (h : Extends s t)
    (back : ∀ w, Base w → Raw w t → Raw w s) : Checks s t (fun _ => True) :=
  ⟨ht,h.size,h.values,back,h.raw,fun w _ _ => by simpa only [and_true] using h.copies w⟩

theorem Assertion.checks {s t : Builder} {P : (Word → UInt64) → Prop} (a : Assertion s t P) : Checks s t P :=
  ⟨a.allocated,a.size,a.values,fun w _ => a.raw_read w,a.raw_write,fun w b => a.copies w b.fields.1⟩

private def groupCheck (group : List Word) : Build Unit := do
  let a := group.getD 0 0
  let b := group.getD 1 0
  let c := group.getD 2 0
  let v := Val.fromLimbs #v[a,b,c]
  let sum ← (← v.mul v).add (.fromLimbs #v[a,c,b])
  sum.assertEq (.fromLimbs #v[0,0,c])

private theorem group_bits (group : List Word) (len : group.length ≤ 3) (s : Builder) (hs : Allocated s)
    (bound : ∀ i ∈ group, i < s.values.size) :
    ∃ t, (groupCheck group).run s = some ((),t) ∧ Checks s t (fun w => ∀ i ∈ group, IsBit ⟨w i⟩) := by
  let a := group.getD 0 0
  let b := group.getD 1 0
  let c := group.getD 2 0
  let x := Val.fromLimbs #v[a,b,c]
  let y := Val.fromLimbs #v[a,c,b]
  let z := Val.fromLimbs #v[0,0,c]
  have zero := Nat.lt_trans Nat.zero_lt_one hs.base
  have ok (j : Nat) : group.getD j 0 < s.values.size := by
    by_cases h : j < group.length
    · simpa [List.getD_eq_getElem?_getD,h] using bound group[j] (List.getElem_mem h)
    · simpa [List.getD_eq_getElem?_getD,h] using zero
  have ha := ok 0; have hb := ok 1; have hc := ok 2
  have vx : ValBound x s := by
    rintro _ ⟨⟩ i h; simp at h; rcases h with rfl | rfl | rfl <;> assumption
  have vy : ValBound y s := by
    rintro _ ⟨⟩ i h; simp at h; rcases h with rfl | rfl | rfl <;> assumption
  have bz : Bounded #v[0,0,c] s := by
    intro i h; simp at h; rcases h with rfl | rfl <;> assumption
  obtain ⟨q,u,hq,hu,su,bq⟩ := mul_replay hs x x vx vx
  obtain ⟨v,r,hv,hr,ur,bv⟩ := add_replay hu q y bq (vy.lift su)
  obtain ⟨t,ht,assertion⟩ := assertEq_cells hr bv ((bz.lift su).lift ur) 0
  have ret : (groupCheck group).run s = some ((),t) := by
    change (do let (q,u) ← (x.mul x).run s; let (v,r) ← (q.add y).run u; (v.assertEq z).run r) = _
    simp [hq,hv,ht,z,Val.fromLimbs]
  refine ⟨t,ret,?_⟩
  have prod (w) (h : Base w) := (mul_reads w h.fields.1 h.fields.2 x x).read hq
  have add (w) (h : Base w) := (add_emits w h.fields.1 q y hv).mp
  have m := ext_checks hu su (fun w base raw => (prod w base raw).1)
  have n := ext_checks hr ur (fun w base raw => (add w base raw).1)
  apply (m.comp n (R := fun _ => True) (fun _ _ _ => by simp)).comp assertion.checks
  intro w base raw
  have ar := assertion.raw_read w raw
  obtain ⟨qu,sum⟩ := add w base ar
  obtain ⟨_,square⟩ := prod w base qu
  simp only [true_and,sum,square]
  have bit : IsBit (⟨w 0⟩ : K) := Or.inl (by rw [base.1]; rfl)
  have tr := booleanTriple (⟨w a⟩ : K) ⟨w b⟩ ⟨w c⟩
  change (eval w x * eval w x + eval w y = eval w z) ↔ _
  simp only [x,y,z,eval,Val.fromLimbs,Option.elim_some,add_zero,readExt]
  change _ = E.ofLimbs ⟨w 0⟩ ⟨w 0⟩ ⟨w c⟩ ↔ _
  rw [base.1]
  change (_ = E.ofLimbs 0 0 _) ↔ _
  refine tr.trans ?_
  dsimp only [a,b,c]
  cases group with
  | nil => simp [bit]
  | cons a xs =>
    cases xs with
    | nil => simp [bit]
    | cons b xs =>
      cases xs with
      | nil => simp [bit]
      | cons c xs =>
        cases xs with
        | nil => simp
        | cons d xs => simp at len

theorem groupsOfThree_spec {α : Type} (xs : List α) :
    (groupsOfThree xs).flatten = xs ∧ ∀ group ∈ groupsOfThree xs, group.length ≤ 3 := by
  cases xs with
  | nil => simp [groupsOfThree]
  | cons a xs =>
    cases xs with
    | nil => simp [groupsOfThree]
    | cons b xs =>
      cases xs with
      | nil => simp [groupsOfThree]
      | cons c xs =>
        obtain ⟨he,hs⟩ := groupsOfThree_spec xs
        simpa [groupsOfThree,he] using hs
termination_by xs.length

private def checkGroups (groups : List (List Word)) : Build Unit := do
  for group in groups do groupCheck group

private theorem run_groups (groups : List (List Word)) (s : Builder) (hs : Allocated s)
    (sizes : ∀ g ∈ groups, g.length ≤ 3) (bound : ∀ i ∈ groups.flatten, i < s.values.size) :
    ∃ t, (checkGroups groups).run s = some ((),t) ∧
      Checks s t (fun w => ∀ i ∈ groups.flatten, IsBit ⟨w i⟩) := by
  induction groups generalizing s with
  | nil =>
    refine ⟨s,rfl,?_⟩
    simpa only [List.flatten_nil,List.not_mem_nil,IsEmpty.forall_iff,forall_const] using Checks.id hs
  | cons g gs ih =>
    obtain ⟨u,hu,first⟩ := group_bits g (sizes _ (by simp)) s hs
      (fun i hi => bound i (List.mem_append_left _ hi))
    obtain ⟨t,ht,last⟩ := ih u first.allocated (fun h hm => sizes h (List.mem_cons_of_mem _ hm))
      (fun i hi => Nat.lt_of_lt_of_le (bound i (List.mem_append_right _ hi)) first.size)
    refine ⟨t,?_,first.comp last (fun w _ _ => by simp only [List.flatten_cons,List.forall_mem_append])⟩
    simpa [checkGroups,List.forIn_cons,bind_assoc,hu] using ht

/-- For any list of hints, the recorder forces every returned word to be Boolean, and
    from honest free cells all the grouped equations are satisfiable. -/
theorem booleans_spec {s : Builder} (hs : Allocated s) (bs : List Bool) :
    ∃ ids t, (booleans bs).run s = some (ids.map Val.ofWord,t) ∧
      List.Forall₂ (fun b i => i < t.values.size ∧ Names (if b then 1 else 0) i t) bs ids ∧
      Checks s t (fun w => ∀ i ∈ ids, IsBit ⟨w i⟩) := by
  let hint (b : Bool) : UInt64 := if b then 1 else 0
  obtain ⟨ids,u,run,hu,su,hi⟩ := replay_list (p := fun b i t => i < t.values.size ∧ Names (hint b) i t)
    (fun b _ h => free_replay h (hint b)) (fun h he =>
      ⟨Nat.lt_of_lt_of_le he.1 h.size,fun w hw => he.2 w (h.agrees hw)⟩) bs hs
  obtain ⟨flat,small⟩ := groupsOfThree_spec ids
  obtain ⟨t,groups,laws⟩ := run_groups _ u hu small (by
    rw [flat]; intro i hm
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hm
    exact (hi.get (hi.length_eq.symm ▸ hj) hj).1)
  refine ⟨ids,t,?_,hi.imp (fun _ _ h => ⟨Nat.lt_of_lt_of_le h.1 laws.size,fun w hw => h.2 w (laws.agrees hw)⟩),?_⟩
  · have form : booleans bs = (do
          let ids ← bs.mapM (fun b => Word.free (hint b))
          checkGroups (groupsOfThree ids)
          pure (ids.map Val.ofWord)) := by
      simp only [booleans,checkGroups,groupCheck,bind_assoc,pure_bind,hint]
    rw [form]
    change (do let (ids,u) ← (bs.mapM (fun b => Word.free (hint b))).run s
               let (_,t) ← (checkGroups (groupsOfThree ids)).run u
               pure (ids.map Val.ofWord,t)) = _
    simp [run,groups]
  · have start := ext_checks hu su (fun w _ raw => ((emits_list w (fun b => Word.free (hint b))
        (fun _ _ => True) (fun b => free_emits w _) bs run).mp raw).1)
    exact start.comp laws (fun _ _ _ => by rw [flat,true_and])

end VerifierCircuit.Proof
