-- New here: a balanced bus gives equal products of fingerprints.
module

public import Pi1.Complete.Core.Trace.Bus.Final
public import Pi1.Complete.Core.Rel.Statement

/-!
# The fingerprints of a balanced bus

A tuple's fingerprint ignores the zeros it is padded with (`fingerprint_pad16`), every tuple of the bus has at most
sixteen entries (`length_pushed`, `length_pulled`), so a balanced bus (`BusBalanced`) gives equal products of the
pushed and the pulled tuples' fingerprints, for every `β` and weights (`BusBalanced.prod_eq`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Trace.Bus

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Core

/-- A fold over entries that are zero adds nothing. -/
theorem foldl_zeros (w : Array E) :
    ∀ (z : List E) (k : ℕ) (acc : E), (∀ x ∈ z, x = 0) →
      (z.zipIdx k).foldl (fun acc (x, s) ↦ acc + w.getD s 0 * x) acc = acc
  | [], _, _, _ => rfl
  | x :: z, k, acc, h => by
    rw [List.zipIdx_cons, List.foldl_cons, h x List.mem_cons_self]
    simp only [mul_zero, add_zero]
    exact foldl_zeros w z (k + 1) acc fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

/-- A tuple of at most sixteen entries, padded: its entries, then zeros. -/
theorem pad16_eq_append {u : List E} (h : u.length ≤ 16) : pad16 u = u ++ List.replicate (16 - u.length) 0 := by
  apply List.ext_getElem
  · simp [pad16]; omega
  · intro s h1 h2
    simp only [pad16, List.getElem_map, List.getElem_range]
    by_cases hs : s < u.length
    · rw [List.getElem_append_left hs, List.getD_eq_getElem _ _ hs]
    · rw [List.getElem_append_right (by omega), List.getElem_replicate, List.getD_eq_default _ _ (by omega)]

/-- **A tuple's fingerprint ignores its padding**. -/
theorem fingerprint_pad16 {u : List E} (h : u.length ≤ 16) (w : Array E) (beta : E) :
    fingerprint w beta (pad16 u) = fingerprint w beta u := by
  rw [pad16_eq_append h, fingerprint, List.zipIdx_append, List.foldl_append,
    foldl_zeros w _ _ _ fun x hx ↦ (List.mem_replicate.mp hx).2]
  rfl

set_option maxRecDepth 100000 in
/-- Every table's tuples have at most sixteen forms. -/
theorem tables_tuples_le : ∀ t : Fin 6, ∀ tup ∈ (tables.getD t default).flushes.push ++
    (tables.getD t default).flushes.pull, tup.length ≤ 16 := by
  decide +kernel

theorem tableTuples_le (trace : Trace) (side : Flushes → List (List Form))
    (hside : ∀ t : Fin 6, ∀ tup ∈ side (tables.getD t default).flushes, tup.length ≤ 16) :
    ∀ u ∈ tableTuples trace side, u.length ≤ 16 := by
  intro u hu
  simp only [tableTuples, List.mem_flatMap, List.mem_range, List.mem_map] at hu
  obtain ⟨t, ht, i, -, tup, htup, rfl⟩ := hu
  simpa [tupleAt] using hside ⟨t, ht⟩ tup htup

/-- **The pushed tuples have at most sixteen entries**. -/
theorem length_pushed (trace : Trace) (program : Program) : ∀ u ∈ pushedTuples trace program, u.length ≤ 16 := by
  intro u hu
  simp only [pushedTuples, List.mem_append, List.mem_map, List.mem_singleton] at hu
  rcases hu with ((hu | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩) | rfl
  · exact tableTuples_le trace _ (fun t tup h ↦ tables_tuples_le t tup (List.mem_append_left _ h)) u hu
  · simp [memoryTuple]
  · simp [bytecodeTuple]
  · simp [stateTuple]

/-- **The pulled tuples have at most sixteen entries**. -/
theorem length_pulled (trace : Trace) (program : Program) : ∀ u ∈ pulledTuples trace program, u.length ≤ 16 := by
  intro u hu
  simp only [pulledTuples, List.mem_append, List.mem_map, List.mem_singleton] at hu
  rcases hu with ((hu | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩) | rfl
  · exact tableTuples_le trace _ (fun t tup h ↦ tables_tuples_le t tup (List.mem_append_right _ h)) u hu
  · simp [memoryTuple]
  · simp [bytecodeTuple]
  · simp [stateTuple]

/-- **A balanced bus has equal products of fingerprints**, for every `β` and weights. -/
theorem _root_.Pi1.Complete.Core.BusBalanced.prod_eq {trace : Trace} {program : Program}
    (h : BusBalanced trace program) (w : Array E) (beta : E) :
    ((pushedTuples trace program).map (fingerprint w beta)).prod =
      ((pulledTuples trace program).map (fingerprint w beta)).prod := by
  have e1 : (pushedTuples trace program).map (fingerprint w beta) =
      ((pushedTuples trace program).map pad16).map (fingerprint w beta) := by
    rw [List.map_map]
    exact List.map_congr_left fun u hu ↦ by
      rw [Function.comp_apply, fingerprint_pad16 (length_pushed trace program u hu)]
  have e2 : (pulledTuples trace program).map (fingerprint w beta) =
      ((pulledTuples trace program).map pad16).map (fingerprint w beta) := by
    rw [List.map_map]
    exact List.map_congr_left fun u hu ↦ by
      rw [Function.comp_apply, fingerprint_pad16 (length_pulled trace program u hu)]
  rw [e1, e2]
  exact (h.map (fingerprint w beta)).prod_eq

/-- **The honest trace's facts, the bus proved**: for a valid execution fitting a valid shape, given `SHA3`'s copies,
`traceOf`'s trace satisfies `TraceFacts`. -/
theorem traceFacts_of_copies {shape : Spec.Pi1.Shape} {program : Program} {publicInput : Spec.Bytes}
    {witness : Witness} (hv : KvHolds program publicInput witness) (hfit : Fits shape program witness = true)
    (hval : shape.validate = true) {trace : Trace} (htr : traceOf shape program publicInput witness = some trace)
    (hcopies : Pi1.Complete.Core.Trace.Copies trace) : TraceFacts trace program publicInput :=
  Pi1.Complete.Core.Trace.traceFacts_of hv hfit hval htr hcopies (busBalanced_of hv hfit htr)

end Pi1.Complete.Core.Trace.Bus

end

/-- info: 'Pi1.Complete.Core.Trace.Bus.busBalanced_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.Bus.busBalanced_of

/-- info: 'Pi1.Complete.Core.BusBalanced.prod_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.BusBalanced.prod_eq

/--
info: 'Pi1.Complete.Core.Trace.Bus.traceFacts_of_copies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.Bus.traceFacts_of_copies

/-- info: 'Pi1.Complete.Core.Trace.Bus.run_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.Bus.run_inv

/-- info: 'Pi1.Complete.Core.Trace.Bus.instrRow_bus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.Bus.instrRow_bus

/-- info: 'Pi1.Complete.Core.Trace.Bus.rowTuples_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.Bus.rowTuples_eq

/-- info: 'Pi1.Complete.Core.Trace.Bus.placed_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.Bus.placed_perm
