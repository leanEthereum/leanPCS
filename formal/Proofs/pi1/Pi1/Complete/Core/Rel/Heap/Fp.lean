-- New here: the prover's fingerprints (`Spec.Pi1.Prover.Heap`) are the bus tuples' (`fingerprint`).
module

public import Pi1.Complete.Core.Rel.Heap.Place

/-!
# The prover's fingerprints are the tuples'

The prover computes each fingerprint its own way (`fingerprintAt` on a row's forms, `memoryPrint`, `bytecodePrint`,
`statePrint`); each is `fingerprint weights β u` of the bus tuple `u` the trace's facts name (`tupleAt`,
`memoryTuple`, `bytecodeTuple`, `stateTuple`). And a row's product of fingerprints (`rowProduct`, the prover's
`product`) is the product of its tuples' fingerprints.
-/

@[expose] public section

namespace Pi1.Complete.Core.HeapProof

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Complete.Core

theorem foldl_congr_acc {α : Type} (l : List α) (f g : E → α → E) (h : ∀ acc x, x ∈ l → f acc x = g acc x)
    (a : E) : l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, List.foldl_cons, h a x (by simp)]
    exact ih (fun acc y hy ↦ h acc y (by simp [hy])) _

theorem getD_weights_eq_zero (weights : Array E) {s : Nat} (hs : ¬ s < weights.size) : weights.getD s 0 = 0 := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hs)]

/-- **A row's fingerprint** is its tuple's. -/
theorem fingerprintAt_eq (tuple : List Form) (weights : Array E) (beta : E) (col : Nat → E) :
    fingerprintAt tuple weights beta col = fingerprint weights beta (tupleAt tuple col) := by
  unfold fingerprintAt fingerprint tupleAt
  rw [List.zipIdx_map, List.foldl_map]
  refine foldl_congr_acc _ _ _ (fun acc x _ ↦ ?_) beta
  obtain ⟨f, s⟩ := x
  simp only [Prod.map]
  split
  · simp [Array.getD_eq_getD_getElem?, *]
  · rw [id, getD_weights_eq_zero weights (by assumption), zero_mul, add_zero]

/-- `zipIdx` of a mapped range. -/
theorem zipIdx_map_range {α : Type} (f : Nat → α) (n : Nat) :
    ((List.range n).map f).zipIdx = (List.range n).map fun s ↦ (f s, s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.zipIdx_append, ih, List.map_append]
    simp

/-- **An instruction's fingerprint** is its tuple's. -/
theorem bytecodePrint_eq (weights : Array E) (beta : E) (program : Spec.KeccakVm.Program) (i : Nat) (count : K) :
    bytecodePrint weights beta (fun s ↦ ofK (if s = 2 then count else tupleSlotOf program.tuples s i)) =
      fingerprint weights beta (bytecodeTuple program i count) := by
  unfold bytecodePrint fingerprint bytecodeTuple
  rw [zipIdx_map_range, List.foldl_map]

/-- **A memory cell's fingerprint** is its tuple's. -/
theorem memoryPrint_eq (weights : Array E) (beta : E) (trace : Trace) (i : Nat) (count : K) :
    memoryPrint weights beta (ofK (KeccakVm.gk i)) (ofK count)
        ((List.range 3).map fun k ↦ ofK (trace.memoryCell k i)) =
      fingerprint weights beta (memoryTuple trace i count) := by
  unfold memoryPrint fingerprint memoryTuple
  simp [List.range_succ, List.zipIdx, add_assoc]

/-- **A state's fingerprint** is its tuple's. -/
theorem statePrint_eq (weights : Array E) (beta pc : E) :
    statePrint weights beta pc = fingerprint weights beta (stateTuple pc) := by
  unfold statePrint fingerprint stateTuple
  simp [List.zipIdx, add_assoc]

/-- The prover's product of a row's fingerprints (`tableLeaves`' `product`). -/
def rowProduct (trace : Trace) (t : Nat) (weights : Array E) (beta : E) (tuples : List (List Form)) (i : Nat) : E :=
  tuples.foldl (fun acc f ↦ acc * fingerprintAt f weights beta fun c ↦ ofK (trace.cell t c i)) 1

theorem foldl_mul_eq_prod (l : List E) (a : E) : l.foldl (· * ·) a = a * l.prod := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.prod_cons, mul_assoc]

/-- **A row's product** is the product of its tuples' fingerprints. -/
theorem rowProduct_eq (trace : Trace) (t : Nat) (weights : Array E) (beta : E) (tuples : List (List Form))
    (i : Nat) :
    rowProduct trace t weights beta tuples i =
      (tuples.map fun f ↦ fingerprint weights beta (tupleAt f (rowValues trace t i))).prod := by
  unfold rowProduct
  rw [← List.foldl_map (g := (· * ·)), foldl_mul_eq_prod, one_mul]
  congr 1
  refine List.map_congr_left fun f _ ↦ ?_
  rw [fingerprintAt_eq]
  rfl

end Pi1.Complete.Core.HeapProof

end

/-- info: 'Pi1.Complete.Core.HeapProof.rowProduct_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.HeapProof.rowProduct_eq

/-- info: 'Pi1.Complete.Core.HeapProof.memoryPrint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.HeapProof.memoryPrint_eq

/-- info: 'Pi1.Complete.Core.HeapProof.bytecodePrint_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.HeapProof.bytecodePrint_eq
