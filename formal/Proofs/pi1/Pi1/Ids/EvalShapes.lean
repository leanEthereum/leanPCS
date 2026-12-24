-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/IdsNum/Deployed.lean (`heapGoodK_ref`, `mainDeployK_ref`): the reference
-- shapes evaluated.
module

public import Pi1.Ids.Slots
public import Pi1.Ids.Shapes
-- The tables' column names are strings, whose tests the kernel evaluates with the core string functions' bodies.
import all Init.Data.String.Basic
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.Repr
import all Init.Data.ToString.Basic

@[expose] public section

/-!
# The reference shapes' facts; `diffsEval` and `SlotsShort` at the deployments in scope

At both reference shapes (128 and 8 signatures) the shape's facts hold (`evalShape_of`, by `decide` on the heap
computed from its sorted blocks, `Pi1.Sound.Link.heap_reference`), so:

* **`diffsEvalLen`**: the relations at `t` all zero, with values as many as the verifier reads, give every identity at
  `t`;
* **`slotsShort`**: the bridge `FinalBridges.slotsShort`.
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Pi1.Sound.Link

set_option maxRecDepth 100000 in
theorem mainShape_reference : MainShape Data.reference := by
  refine ⟨by decide +kernel, ?_, ?_, ?_, ?_⟩ <;> (try unfold nD) <;> rw [heap_reference] <;> decide +kernel

set_option maxRecDepth 100000 in
theorem mainShape_bench8 : MainShape Data.bench8 := by
  refine ⟨by decide +kernel, ?_, ?_, ?_, ?_⟩ <;> (try unfold nD) <;> rw [heap_bench8] <;> decide +kernel

set_option maxRecDepth 100000 in
theorem heapOK_reference : HeapOK Data.reference := by
  refine ⟨?_, ?_, ?_⟩
  · rw [heap_reference]; decide +kernel
  · unfold nD; rw [heap_reference]; decide +kernel
  · unfold nD; rw [heap_reference, constraintCount_reference]; decide +kernel

set_option maxRecDepth 100000 in
theorem heapOK_bench8 : HeapOK Data.bench8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [heap_bench8]; decide +kernel
  · unfold nD; rw [heap_bench8]; decide +kernel
  · unfold nD; rw [heap_bench8, constraintCount_bench8]; decide +kernel

/-- **The shape's facts at the reference shapes.** -/
theorem evalShape_of (D : Dep) (hs : D.shape ∈ Security.Pi1.shapes) : EvalShape D := by
  have hκ : D.κ = kappa D.shape := rfl
  rcases (by simpa [Security.Pi1.shapes] using hs : D.shape = Data.reference ∨ D.shape = Data.bench8) with h | h
  · exact ⟨by rw [h]; exact batchSmall_reference, h ▸ mainShape_reference, h ▸ heapOK_reference,
      by rw [hκ, h, kappa_reference]; omega⟩
  · exact ⟨by rw [h]; exact batchSmall_bench8, h ▸ mainShape_bench8, h ▸ heapOK_bench8,
      by rw [hκ, h, kappa_bench8]; omega⟩

/-- **`diffsEval` at a deployment in scope**, where the values are as many as the verifier reads. -/
theorem diffsEvalLen (D : Dep) (hs : D.shape ∈ Security.Pi1.shapes) :
    ∀ s c1 ch fd c2 t vals, (tables.map tableReadsE).sum ≤ vals.length →
      (∀ x ∈ diffs D s c1 ch fd c2 t vals, ∀ y ∈ x, y = 0) → ∀ Q ∈ polys D s c1 ch fd c2, Q.eval t = 0 :=
  diffsEval_of_len D (evalShape_of D hs)

/-- **`diffsEval` at a deployment in scope** (the bridge `Bridges4.diffsEval` at `P = polys D`). -/
theorem diffsEval (D : Dep) (hs : D.shape ∈ Security.Pi1.shapes) :
    ∀ s c1 ch fd c2 t vals, (∀ x ∈ diffs D s c1 ch fd c2 t vals, ∀ y ∈ x, y = 0) →
      ∀ Q ∈ polys D s c1 ch fd c2, Q.eval t = 0 :=
  diffsEval_of D (evalShape_of D hs)

/-- **`SlotsShort` at a deployment in scope** (the bridge `FinalBridges.slotsShort`). -/
theorem slotsShort (D : Dep) (hs : D.shape ∈ Security.Pi1.shapes) : SlotsShort D :=
  slotsShort_of D (evalShape_of D hs)

end Pi1.Ids

end

/-- info: 'Pi1.Ids.diffsEvalLen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.diffsEvalLen

/-- info: 'Pi1.Ids.diffsEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.diffsEval

/-- info: 'Pi1.Ids.slotsShort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.slotsShort
