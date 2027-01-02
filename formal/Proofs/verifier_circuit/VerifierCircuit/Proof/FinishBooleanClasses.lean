module

import VerifierCircuit.Proof.FinishBooleanEmit
import VerifierCircuit.Proof.FinishDescriptorClasses
import VerifierCircuit.Proof.FinishPorts
public import VerifierCircuit.Proof.FinishDescriptorAllocation

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] growthInvariant

private theorem gateNew {s t : Builder} {x y z d : Ext} (run : (gate x y z).run s = some (d,t)) :
    ∀ j ∈ d.toList, j = 0 ∨ s.values.size ≤ j := by
  simp only [gate,StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · cases run
    intro i hi
    change i ∈ [s.values.size,0,0] at hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hi
    exact hi.elim (fun e => .inr e.ge) Or.inl
  · obtain ⟨⟨_,_⟩,alloc,last⟩ := Option.bind_eq_some_iff.mp run
    cases last
    exact fun j hj => .inr (free_vector_range alloc j hj).1

theorem avoidJoins (ps : List (Word × Word)) {s t : Builder} {j : Word} (al : Pins.Alone s j)
    (avoid : ∀ p ∈ ps, p.1 ≠ j ∧ p.2 ≠ j) (run : (joins ps).run s = some ((),t)) : Pins.Alone t j := by
  induction ps generalizing s with
  | nil => cases run; exact al
  | cons p ps ih =>
    have step : joins (p::ps) = (join p.1 p.2 >>= fun _ => joins ps) := by cases p; simp [joins]
    rw [step,StateT.run_bind] at run
    obtain ⟨⟨⟨⟩,_⟩,one,tail⟩ := Option.bind_eq_some_iff.mp run
    have h := avoid p (by simp)
    exact ih (al.join h.1 h.2 one) (fun x hx => avoid x (.tail _ hx)) tail

private theorem groupAlone (xs : List Word) {s t : Builder} {j : Word} (al : Pins.Alone s j) (hs : ForestReady s)
    (away : j ∉ xs) (bound : ∀ i ∈ xs, i < s.values.size) (raw : (group xs).run s = some ((),t)) :
    Pins.Alone t j := by
  let a := xs.getD 0 0
  let b := xs.getD 1 0
  let c := xs.getD 2 0
  let x := #v[a,b,c]
  let y := #v[a,c,b]
  let z := #v[0,0,c]
  have alloc : Allocated s := {hs.allocated with}
  have hz := Nat.zero_lt_of_lt alloc.base
  have ok (k : Nat) : xs.getD k 0 < s.values.size := by
    by_cases h : k < xs.length
    · simpa [List.getD_eq_getElem?_getD,h] using bound xs[k] (List.getElem_mem h)
    · simpa [List.getD_eq_getElem?_getD,h] using hz
  have bx : Bounded x s := by intro i h; simp [x] at h; rcases h with rfl|rfl|rfl <;> apply ok
  have by' : Bounded y s := by intro i h; simp [y] at h; rcases h with rfl|rfl|rfl <;> apply ok
  obtain ⟨p,d,product,hd,sd,hp,_⟩ := gate_replay alloc x x zeroExt bx bx (base_bounds alloc).2
  obtain ⟨sum,e,plus,_,_,_,_⟩ := gate_replay hd p oneExt y hp (base_bounds hd).1 (by'.lift sd)
  have distinct : p ≠ y := by
    intro eq
    have fresh := gate_first product
    rw [eq] at fresh
    exact (Nat.ne_of_lt (ok 0)) fresh
  have square : (Val.fromLimbs x).mul (.fromLimbs x) = Val.fromLimbs <$> gate x x zeroExt := by
    simp [Val.mul,Val.fromLimbs,Val.limbs,bind_pure_comp]; rfl
  have add : (Val.fromLimbs p).add (.fromLimbs y) = Val.fromLimbs <$> gate p oneExt y := by
    simp [Val.add,Val.fromLimbs,distinct,bind_pure_comp]; rfl
  have checks : ((Val.fromLimbs sum).assertEq (.fromLimbs z)).run e = some ((),t) := by
    change (((Val.fromLimbs x).mul (.fromLimbs x)).run s).bind _ = _ at raw
    rw [square,StateT.run_map,product] at raw
    change (((Val.fromLimbs p).add (.fromLimbs y)).run d).bind _ = _ at raw
    rw [add,StateT.run_map,plus] at raw; exact raw
  have kept := (al.quiet (Pins.gate_quiet _ _ _ product alloc.size)).quiet (Pins.gate_quiet _ _ _ plus hd.size)
  have form : (Val.fromLimbs sum).assertEq (.fromLimbs z) = joins (sum.toList.zip z.toList) := by
    simp [Val.assertEq,Val.fromLimbs,Val.limbs,joins]
  apply avoidJoins _ kept _ (form ▸ checks)
  intro pair hp
  obtain ⟨left,right⟩ := List.of_mem_zip hp
  have nonzero := al.ne_zero
  have cut : j < d.values.size := (alloc.size ▸ al.bound).trans_le sd.size
  have nc : j ≠ c := by
    by_cases h : 2 < xs.length
    · intro eq; apply away; rw [eq]; simp [c,List.getD_eq_getElem?_getD,h]
    · simpa [c,List.getD_eq_getElem?_getD,h] using nonzero
  constructor
  · intro eq
    rcases gateNew plus _ left with zero | fresh
    · exact nonzero (eq ▸ zero)
    · exact (Nat.not_le_of_gt cut) (eq ▸ fresh)
  · simp [z] at right
    exact right.elim (fun e => e ▸ nonzero.symm) (fun e => e ▸ nc.symm)

private theorem groupsAlone (xs : List (List Word)) {s t : Builder} {j : Word} (al : Pins.Alone s j)
    (hs : ForestReady s) (away : j ∉ xs.flatten) (bound : ∀ i ∈ xs.flatten, i < s.values.size)
    (run : (groups xs).run s = some ((),t)) : Pins.Alone t j := by
  induction xs generalizing s with
  | nil => cases run; exact al
  | cons x xs ih =>
    have eq : groups (x::xs) = (group x >>= fun _ => groups xs) := by simp [groups]
    rw [eq,StateT.run_bind] at run
    obtain ⟨⟨⟨⟩,_⟩,one,tail⟩ := Option.bind_eq_some_iff.mp run
    have g := (group_growth x).eq one
    have alone := groupAlone x al hs (fun hit => away (List.mem_append_left _ hit)) (fun _ h =>
        bound _ (List.mem_append_left _ h)) one
    exact ih alone (g.forest hs) (fun h => away (List.mem_append_right _ h))
      (fun i h => (bound i (List.mem_append_right _ h)).trans_le g.size) tail

/-- Grouped Boolean checks allocate all their bits before the joins and preserve every earlier data class. -/
theorem boolean_classes (values : List Bool) {s t : Builder} {vs : List Val} (hs : ForestReady s)
    (run : (booleans values).run s = some (vs,t)) : ClassesKept s t := by
  intro j desc
  rcases desc with al | cv
  · left
    let hint (b : Bool) : UInt64 := if b then 1 else 0
    have form : booleans values = (do
        let ids ← values.mapM (fun b => Word.free (hint b));
        groups (groupsOfThree ids); pure (ids.map Val.ofWord)) := by
      simp only [booleans,groups,group,bind_assoc,pure_bind,hint]
    rw [form,StateT.run_bind] at run
    obtain ⟨⟨ids,b⟩,alloc,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨_,d⟩,checks,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    have keep : KeepsPorts (values.mapM (fun v => Word.free (hint v))) := keepPorts_list _ (fun v =>
        keepPorts_free (hint v))
    have g := keep.eq alloc
    have q := (Pins.Quietly.list values (fun v => Pins.Word.free_quiet (hint v))) alloc hs.allocated.size
    have mapped : ((values.map hint).mapM Word.free).run s = some (ids,b) := by simpa [Function.comp_def] using alloc
    have range := (free_list_bounds (values.map hint) mapped).2
    have flat := (groupsOfThree_spec ids).1
    apply groupsAlone _ (al.quiet q) (g.forest hs) _ _ checks
    · rw [flat]; intro hit
      exact (Nat.not_le_of_gt (hs.allocated.size ▸ al.bound)) (range j hit).1
    · rw [flat]; exact fun i h => (range i h).2
  · exact .inr (cv.grow hs ((booleans_ports values).eq run))

end VerifierCircuit.Proof
