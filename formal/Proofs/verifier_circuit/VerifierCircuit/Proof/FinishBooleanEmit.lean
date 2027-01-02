module

public import VerifierCircuit.Proof.FinishBooleanWires
import VerifierCircuit.Proof.WalkGateWires
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

attribute [local instance] growthInvariant

theorem emitted_raw_gate {s b : Builder} {x y z d : Ext} (raw : (gate x y z).run s = some (d,b)) :
    (⟨x,y,z,d⟩ : Gate) ∈ b.circuit.gates := by
  simp only [gate,StateT.run_bind,StateT.run_get,pure_bind] at raw
  split at raw
  · cases raw; exact Array.mem_push.mpr (.inr rfl)
  · obtain ⟨⟨out,c⟩,_,rest⟩ := Option.bind_eq_some_iff.mp raw
    cases rest; exact Array.mem_push.mpr (.inr rfl)

def group (xs : List Word) : Build Unit := do
  let a := xs.getD 0 0
  let b := xs.getD 1 0
  let c := xs.getD 2 0
  let x := Val.fromLimbs #v[a,b,c]
  let sum ← (← x.mul x).add (.fromLimbs #v[a,c,b])
  sum.assertEq (.fromLimbs #v[0,0,c])

theorem group_growth (xs : List Word) : KeepsPorts (group xs) := by
  unfold group; repeat first | apply KeepsPorts.mul | apply KeepsPorts.add | apply KeepsPorts.assertEq
                             | apply KeepsPorts.bind | intro _

private theorem group_wires (xs : List Word) (small : xs.length ≤ 3) {s t : Builder} (hs : Allocated s)
    (bound : ∀ i ∈ xs, i < s.values.size) (raw : (group xs).run s = some ((),t)) :
    ∀ i ∈ xs, BooleanWire t i := by
  let a := xs.getD 0 0
  let b := xs.getD 1 0
  let c := xs.getD 2 0
  let x := #v[a,b,c]
  let y := #v[a,c,b]
  let z := #v[0,0,c]
  have hz := Nat.zero_lt_of_lt hs.base
  have ok (j : Nat) : xs.getD j 0 < s.values.size := by
    by_cases h : j < xs.length
    · simpa [List.getD_eq_getElem?_getD,h] using bound xs[j] (List.getElem_mem h)
    · simpa [List.getD_eq_getElem?_getD,h] using hz
  have bx : Bounded x s := by intro i h; simp [x] at h; rcases h with rfl|rfl|rfl <;> apply ok
  have by' : Bounded y s := by intro i h; simp [y] at h; rcases h with rfl|rfl|rfl <;> apply ok
  have bz : Bounded z s := by intro i h; simp [z] at h; rcases h with rfl|rfl <;> first | exact hz | apply ok
  obtain ⟨p,d,product,hd,sd,hp,_⟩ := gate_replay hs x x zeroExt bx bx (base_bounds hs).2
  obtain ⟨sum,e,plus,he,de,hsum,_⟩ := gate_replay hd p oneExt y hp (base_bounds hd).1 (by'.lift sd)
  have distinct : p ≠ y := by
    intro eq
    have fresh := gate_first product
    rw [eq] at fresh
    have lower : y[0] < s.values.size := ok 0
    exact (Nat.ne_of_lt lower) fresh
  have square : (Val.fromLimbs x).mul (.fromLimbs x) = Val.fromLimbs <$> gate x x zeroExt := by
    simp [Val.mul,Val.fromLimbs,Val.limbs,bind_pure_comp]; rfl
  have add : (Val.fromLimbs p).add (.fromLimbs y) = Val.fromLimbs <$> gate p oneExt y := by
    simp [Val.add,Val.fromLimbs,distinct,bind_pure_comp]; rfl
  have prodRun : ((Val.fromLimbs x).mul (.fromLimbs x)).run s = some (.fromLimbs p,d) := by
    rw [square,StateT.run_map,product]; rfl
  have addRun : ((Val.fromLimbs p).add (.fromLimbs y)).run d = some (.fromLimbs sum,e) := by
    rw [add,StateT.run_map,plus]; rfl
  have checks : ((Val.fromLimbs sum).assertEq (.fromLimbs z)).run e = some ((),t) := by
    change ((do let prod ← (Val.fromLimbs x).mul (.fromLimbs x)
                let sum ← prod.add (.fromLimbs y)
                sum.assertEq (.fromLimbs z) : Build Unit).run s) = _ at raw
    change (((Val.fromLimbs x).mul (.fromLimbs x)).run s).bind _ = _ at raw
    rw [prodRun] at raw
    change (((Val.fromLimbs p).add (.fromLimbs y)).run d).bind _ = _ at raw
    rw [addRun] at raw; exact raw
  have low := assertEq_limbs_copies he hsum ((bz.lift sd).lift de) checks
  have step : RecordingGrowth d e := (KeepsPorts.add _ _).eq addRun
  have last : RecordingGrowth e t := (KeepsPorts.assertEq _ _).eq checks
  intro i hit
  have limbs : i = a ∨ i = b ∨ i = c := by
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hit
    have atJ : xs.getD j 0 = i := by simpa [List.getD_eq_getElem?_getD,hj] using eq
    have cases' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases cases' with rfl|rfl|rfl <;> tauto
  refine ⟨x,y,p,sum,last.gates _ (step.gates _ (emitted_raw_gate product)),last.gates _ (emitted_raw_gate plus),?_,?_,
      ?_⟩
  · simpa [x] using limbs
  · simp [y]; tauto
  · intro w hw
    exact congrArg (fun v : E => v.c0.lane) (low w hw)

def groups (xs : List (List Word)) : Build Unit := do
  for g in xs do group g

private theorem groups_growth (xs : List (List Word)) : KeepsPorts (groups xs) := by
  induction xs with
  | nil => exact KeepsPorts.pure ()
  | cons g gs ih =>
    have form : groups (g::gs) = (group g >>= fun _ => groups gs) := by simp [groups]
    rw [form]
    exact (group_growth g).bind fun _ => ih

private theorem groups_wires (xs : List (List Word)) {s t : Builder} (hs : ForestReady s)
    (small : ∀ g ∈ xs, g.length ≤ 3) (bound : ∀ i ∈ xs.flatten, i < s.values.size)
    (run : (groups xs).run s = some ((),t)) : ∀ i ∈ xs.flatten, BooleanWire t i := by
  induction xs generalizing s with
  | nil => simp
  | cons g gs ih =>
    have form : groups (g::gs) = (group g >>= fun _ => groups gs) := by simp [groups]
    rw [form,StateT.run_bind] at run
    obtain ⟨⟨_,b⟩,first,rest⟩ := Option.bind_eq_some_iff.mp run
    have next := (group_growth g).eq first
    have second := (groups_growth gs).eq rest
    have alloc : Allocated s := {hs.allocated with}
    intro i hit
    rcases List.mem_append.mp hit with left | right
    · exact second.booleanWire (group_wires g (small _ (by simp)) alloc
        (fun j hj => bound j (List.mem_append_left _ hj)) first i left)
    · exact ih (next.forest hs) (fun x hx => small x (.tail _ hx))
        (fun j hj => (bound j (List.mem_append_right _ hj)).trans_le next.size) rest i right

/-- Every returned Boolean limb carries the retained gate pair generated for its group. -/
theorem booleans_wire_witnesses {s t : Builder} (hs : ForestReady s) {bs : List Bool} {vs : List Val}
    (run : (booleans bs).run s = some (vs,t)) : ∃ ids : List Word, vs = ids.map Val.ofWord ∧ ∀ i ∈ ids,
    BooleanWire t i := by
  let hint (b : Bool) : UInt64 := if b then 1 else 0
  have form : booleans bs =
      (do let ids ← bs.mapM (fun b => Word.free (hint b)); groups (groupsOfThree ids); pure (ids.map Val.ofWord)) := by
    simp only [booleans,groups,group,bind_assoc,pure_bind,hint]
  rw [form,StateT.run_bind] at run
  obtain ⟨⟨ids,b⟩,alloc,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_,d⟩,checks,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  have keep : PortsKept (bs.mapM (fun v => Word.free (hint v))) := keepPorts_list _ (fun v => keepPorts_free (hint v))
  have growth := (show KeepsPorts _ from keep).eq alloc
  obtain ⟨ids',b',eq,_,_,named⟩ := replay_list (p := fun v i t => i < t.values.size ∧ Names (hint v) i t)
    (fun v _ h => free_replay h (hint v)) (fun h he => ⟨he.1.trans_le h.size,fun w hw => he.2 w (h.agrees hw)⟩) bs (show
        Allocated s from {hs.allocated with})
  rw [alloc] at eq; cases eq
  obtain ⟨flatten,small⟩ := groupsOfThree_spec ids
  refine ⟨ids,rfl,flatten ▸ groups_wires (groupsOfThree ids) (growth.forest hs) small ?_ checks⟩
  rw [flatten]
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
  exact (named.get (named.length_eq.symm ▸ hj) hj).1

end VerifierCircuit.Proof
