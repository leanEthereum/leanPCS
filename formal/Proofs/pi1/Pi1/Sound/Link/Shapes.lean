-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Code.Rounds
public import Pi1.Sound.End
-- The tables' column names are strings; the kernel evaluates their tests with the core string functions' bodies.
import all Init.Data.String.Basic
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String

/-!
# The reference shapes evaluated

`HeapLayout.new` and `StackLayout.new` sort with `List.mergeSort`, which the kernel does not evaluate. A sort's result
is the sorted permutation of its input, when the comparator is total and transitive and no two entries tie
(`mergeSort_eq_of`); so the heap's used blocks are, at each reference shape, an explicit list (`usedSorted_reference`,
`usedSorted_bench8`), and the heap layout is computed from it (`heap_eq`). A stack's variables depend only on its
blocks' total (`Pi1.Sound.vars_new`). Then the stacks' and the batch's variables evaluate (`batchVars_reference`,
`batchVars_bench8`, `c2Vars_*`). The tables' column names are strings, whose tests the kernel evaluates with the
core string functions' bodies (`import all` of `Init.Data.String`'s modules).
-/

@[expose] public section

namespace Pi1.Sound.Link

open Spec Spec.Pi1 Pi1.Sound.Code

/-- **A sort is the sorted permutation** of its input, for a total and transitive comparator, when no two entries
of the permutation tie. -/
theorem mergeSort_eq_of {α : Type} {le : α → α → Bool} (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a) {l L : List α} (hp : L.Perm l) (hs : L.Pairwise fun a b ↦ le a b)
    (ha : ∀ a ∈ L, ∀ b ∈ L, le a b → le b a → a = b) : l.mergeSort le = L :=
  List.Perm.eq_of_pairwise (fun a b ha' hb hab hba ↦ ha a (hp.mem_iff.mpr ((List.mergeSort_perm l le).mem_iff.mp ha'))
      b hb hab hba)
    (List.pairwise_mergeSort trans total l) hs ((List.mergeSort_perm l le).trans hp.symm)

/-- `HeapLayout::new`'s comparator: larger first, ties by `leaves_order`. -/
def heapLe (a b : Leaves × Nat) : Bool := a.2 > b.2 || (a.2 == b.2 && a.1.order ≤ b.1.order)

theorem heapLe_trans (a b c : Leaves × Nat) (h1 : heapLe a b) (h2 : heapLe b c) : heapLe a c := by
  simp only [heapLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at *
  omega

theorem heapLe_total (a b : Leaves × Nat) : heapLe a b || heapLe b a := by
  simp only [heapLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  omega

/-- The heap's used blocks before the sort. -/
def usedOf (s : Shape) : List (Leaves × Nat) :=
  [(.memory, s.logMemory), (.bytecode, s.logBytecode)] ++ (s.heights.zipIdx.map fun (r, t) ↦ (.table t, r))

/-- `HeapLayout::new` after its sort. -/
def heapOfSorted (used : List (Leaves × Nat)) : HeapLayout :=
  let total := used.foldl (fun acc (_, r) ↦ acc + 2 ^ r) 0
  let d := log2Ceil total
  let base := 2 ^ d
  let (blocks, offset) := used.foldl (fun (blocks, offset) (leaves, r) ↦
    (blocks ++ [⟨leaves, r, base + offset⟩], offset + 2 ^ r)) (([] : List Block), 0)
  ⟨d + 1, blocks ++ unusedBlocks base (base + 1) offset⟩

theorem heap_eq (s : Shape) : s.heap = heapOfSorted ((usedOf s).mergeSort heapLe) := rfl

/-- The used blocks sorted, at the reference shape. -/
theorem usedSorted_reference : (usedOf Data.reference).mergeSort heapLe =
    [(.memory, 20), (.bytecode, 18), (.table 1, 16), (.table 3, 16), (.table 0, 15), (.table 2, 15), (.table 5, 15),
      (.table 4, 14)] :=
  mergeSort_eq_of heapLe_trans heapLe_total (by decide) (by decide) (by decide)

/-- The used blocks sorted, at the benchmark's shape. -/
theorem usedSorted_bench8 : (usedOf Data.bench8).mergeSort heapLe =
    [(.bytecode, 18), (.memory, 16), (.table 0, 12), (.table 1, 12), (.table 2, 12), (.table 3, 12), (.table 4, 11),
      (.table 5, 11)] :=
  mergeSort_eq_of heapLe_trans heapLe_total (by decide) (by decide) (by decide)

/-- The reference shape's heap layout as an explicit sorted list of blocks. -/
theorem heap_reference : Data.reference.heap = heapOfSorted
    [(.memory, 20), (.bytecode, 18), (.table 1, 16), (.table 3, 16), (.table 0, 15), (.table 2, 15), (.table 5, 15),
      (.table 4, 14)] := by
  rw [heap_eq, usedSorted_reference]

/-- The `bench8` shape's heap layout as an explicit sorted list of blocks. -/
theorem heap_bench8 : Data.bench8.heap = heapOfSorted
    [(.bytecode, 18), (.memory, 16), (.table 0, 12), (.table 1, 12), (.table 2, 12), (.table 3, 12), (.table 4, 11),
      (.table 5, 11)] := by
  rw [heap_eq, usedSorted_bench8]

set_option maxRecDepth 100000 in
/-- The reference shape has 1048574 constraints. -/
theorem constraintCount_reference : constraintCount Data.reference = 1048574 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The `bench8` shape has 65534 constraints. -/
theorem constraintCount_bench8 : constraintCount Data.bench8 = 65534 := by decide +kernel

set_option maxRecDepth 100000 in
/-- `C2`'s stack has 26 variables at the reference shape. -/
theorem c2Vars_reference : c2Vars Data.reference = 26 := by
  unfold c2Vars c2ColumnsOf leafChunksOf
  rw [heap_reference, Pi1.Sound.vars_new, constraintCount_reference]
  decide +kernel

set_option maxRecDepth 100000 in
/-- `C2`'s stack has 23 variables at `bench8`. -/
theorem c2Vars_bench8 : c2Vars Data.bench8 = 23 := by
  unfold c2Vars c2ColumnsOf leafChunksOf
  rw [heap_bench8, Pi1.Sound.vars_new, constraintCount_bench8]
  decide +kernel

/-- `C1`'s stack has 27 variables at the reference shape. -/
theorem c1Vars_reference : (StackLayout.new (c1Columns Data.reference)).vars = 27 := by
  rw [Pi1.Sound.vars_new]
  decide +kernel

/-- `C1`'s stack has 23 variables at `bench8`. -/
theorem c1Vars_bench8 : (StackLayout.new (c1Columns Data.bench8)).vars = 23 := by
  rw [Pi1.Sound.vars_new]
  decide +kernel

/-- The setup's stack has 23 variables at the reference shape. -/
theorem setupVars_reference : (StackLayout.new (setupColumns Data.reference)).vars = 23 := by
  rw [Pi1.Sound.vars_new]
  decide +kernel

/-- The setup's stack has 23 variables at `bench8`. -/
theorem setupVars_bench8 : (StackLayout.new (setupColumns Data.bench8)).vars = 23 := by
  rw [Pi1.Sound.vars_new]
  decide +kernel

theorem batchVars_eq (s : Shape) : batchVars s = max (max (max 0 (StackLayout.new (c1Columns s)).vars) (c2Vars s))
    (StackLayout.new (setupColumns s)).vars := rfl

/-- **The batch's variables**: 27 at the reference shape, 23 at the benchmark's. -/
theorem batchVars_reference : batchVars Data.reference = 27 := by
  rw [batchVars_eq, c1Vars_reference, c2Vars_reference, setupVars_reference]
  rfl

/-- The batch has 23 variables at `bench8`. -/
theorem batchVars_bench8 : batchVars Data.bench8 = 23 := by
  rw [batchVars_eq, c1Vars_bench8, c2Vars_bench8, setupVars_bench8]
  rfl

end Pi1.Sound.Link

end

/-- info: 'Pi1.Sound.Link.batchVars_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Link.batchVars_reference

/-- info: 'Pi1.Sound.Link.batchVars_bench8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Link.batchVars_bench8
