-- New here: `C2`'s columns read back at the honest stacks (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Columns

/-!
# `C2`'s columns read back

On `c2Data` (what `c2Of` makes), a column `c2Of` placed from novel coefficients reads, at any point, as the novel
basis of those coefficients (**`c2_read`**); at the digits of `x`, as its polynomial at `x`. In particular the heap
(`read_heap`), the tree quotient's two chunks (`read_tree0`, `read_tree1`), a constraint chunk (`read_constraint`),
a leaf chunk (`read_leaf`): a chunk `c` of a quotient of coefficients `q` and chunk sizes `sizes` reads as the novel
basis of `q`'s coefficients from `pre sizes c` on.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Complete.Core.AtT
open Base.Novel (nov nov_congr)

/-! ## The placements name `C2`'s columns -/

/-- `c2Columns`' names. -/
theorem c2Columns_fst (h : Nat) (cc : List Nat) (lc : List (Nat × List Nat)) :
    (c2Columns h cc lc).map Prod.fst = [Column.heap, .treeQuotient 0, .treeQuotient 1] ++
      cc.zipIdx.map (fun x ↦ Column.constraintQuotient x.2) ++
      lc.flatMap fun x ↦ x.2.zipIdx.map fun y ↦ Column.leafQuotient x.1 y.2 := by
  unfold c2Columns
  rw [List.map_append, List.map_append, fst_pairs, List.map_flatMap]
  congr 1
  exact List.flatMap_congr fun x _ ↦ by obtain ⟨b, sizes⟩ := x; exact fst_pairs _ _

theorem zip_map_self {α β : Type} (f : α → β) : ∀ l : List α, l.zip (l.map f) = l.map fun x ↦ (x, f x)
  | [] => rfl
  | x :: l => by rw [List.map_cons, List.zip_cons_cons, zip_map_self f l, List.map_cons]

theorem leaves_fst : ∀ (leaves : List (Nat × Quot)),
    (((leaves.zip (leaves.map fun (x : Nat × Quot) ↦ match x with | (index, q) => (index, chunks q.count))).flatMap
      fun (x : (Nat × Quot) × (Nat × List Nat)) ↦ match x with
        | ((index, q), (_, sizes)) => sizes.zipIdx.map fun (y : Nat × Nat) ↦ match y with
          | (_, c) => (Column.leafQuotient index c, chunkNovel q.novel sizes c)).map Prod.fst) =
      (leaves.map fun (x : Nat × Quot) ↦ match x with | (index, q) => (index, chunks q.count)).flatMap
        fun x ↦ x.2.zipIdx.map fun y ↦ Column.leafQuotient x.1 y.2
  | [] => rfl
  | (index, q) :: l => by
    rw [List.map_cons, List.zip_cons_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, leaves_fst l]
    congr 1
    rw [List.map_map]
    exact List.map_congr_left fun y _ ↦ by obtain ⟨e, c⟩ := y; rfl

theorem placements_fst_gen (h : Nat) (hn tn cn : Array E) (cc : List Nat) (leaves : List (Nat × Quot)) :
    ([(Column.heap, hn)] ++ [h, 0].zipIdx.map (fun (x : Nat × Nat) ↦ match x with
        | (_, c) => (Column.treeQuotient c, chunkNovel tn [h, 0] c)) ++
      cc.zipIdx.map (fun (x : Nat × Nat) ↦ match x with
        | (_, c) => (Column.constraintQuotient c, chunkNovel cn cc c)) ++
      (leaves.zip (leaves.map fun (x : Nat × Quot) ↦ match x with | (index, q) => (index, chunks q.count))).flatMap
        fun (x : (Nat × Quot) × (Nat × List Nat)) ↦ match x with
          | ((index, q), (_, sizes)) => sizes.zipIdx.map fun (y : Nat × Nat) ↦ match y with
            | (_, c) => (Column.leafQuotient index c, chunkNovel q.novel sizes c)).map Prod.fst =
      (c2Columns h cc (leaves.map fun (x : Nat × Quot) ↦ match x with
        | (index, q) => (index, chunks q.count))).map Prod.fst := by
  have h1 : ([(Column.heap, hn)] ++ [h, 0].zipIdx.map (fun (x : Nat × Nat) ↦ match x with
      | (_, c) => (Column.treeQuotient c, chunkNovel tn [h, 0] c))).map Prod.fst =
      [Column.heap, .treeQuotient 0, .treeQuotient 1] := rfl
  have h2 : (cc.zipIdx.map (fun (x : Nat × Nat) ↦ match x with
      | (_, c) => (Column.constraintQuotient c, chunkNovel cn cc c))).map Prod.fst =
      cc.zipIdx.map (fun x ↦ Column.constraintQuotient x.2) := by
    rw [List.map_map]
    exact List.map_congr_left fun y _ ↦ by obtain ⟨e, c⟩ := y; rfl
  rw [c2Columns_fst, List.map_append, List.map_append, h1, h2, leaves_fst]

/-- **`c2Of` places `C2`'s columns**, in their order. -/
theorem placements_fst (trace : Trace) (program : Spec.KeccakVm.Program) (z : Array K) (alphas : List E)
    (beta gamma : E) (heap : Array E) :
    (c2Placements trace program z alphas beta gamma heap).map Prod.fst =
      (c2Cols trace program z alphas beta gamma heap).map Prod.fst :=
  placements_fst_gen _ _ _ _ _ _

/-! ## The read -/

/-- `c2Data`'s layout is `StackLayout.new` of `c2Cols`. -/
theorem c2Data_layout (trace : Trace) (program : Spec.KeccakVm.Program) (z : Array K) (alphas : List E)
    (beta gamma : E) (heap : Array E) :
    (c2Data trace program z alphas beta gamma heap).layout trace.shape =
      StackLayout.new (c2Cols trace program z alphas beta gamma heap) := by
  simp only [C2Data.layout, c2Data, c2Cols]

/-- `c2Data`'s words are `c2Placements` placed in zeros. -/
theorem c2Data_words (trace : Trace) (program : Spec.KeccakVm.Program) (z : Array K) (alphas : List E)
    (beta gamma : E) (heap : Array E) :
    (c2Data trace program z alphas beta gamma heap).words =
      placeAll (StackLayout.new (c2Cols trace program z alphas beta gamma heap))
        (c2Placements trace program z alphas beta gamma heap)
        (Array.replicate (2 ^ (StackLayout.new (c2Cols trace program z alphas beta gamma heap)).vars) 0) := by
  simp only [c2Data]

/-- **A placed column of `C2` read back**: the novel basis of its coefficients. -/
theorem c2_read (trace : Trace) (program : Spec.KeccakVm.Program) (z : Array K) (alphas : List E)
    (beta gamma : E) (heap : Array E) {col : Column} {novel : Array E}
    (hmem : (col, novel) ∈ c2Placements trace program z alphas beta gamma heap) {v : Nat}
    (hin : (col, v, true) ∈ c2Cols trace program z alphas beta gamma heap) (p : List E) :
    mleLimbs ((c2Data trace program z alphas beta gamma heap).layout trace.shape)
      (c2Data trace program z alphas beta gamma heap).words col p = novelE v (fun j ↦ novel.getD j 0) p := by
  have hn := c2Cols_nodup trace program z alphas beta gamma heap
  have hP : ((c2Placements trace program z alphas beta gamma heap).map Prod.fst).Nodup := by
    rw [placements_fst]; exact hn
  have hsz : (Array.replicate (2 ^ (StackLayout.new (c2Cols trace program z alphas beta gamma heap)).vars)
      (0 : K)).size = 2 ^ (StackLayout.new (c2Cols trace program z alphas beta gamma heap)).vars :=
    Array.size_replicate
  have h := mleLimbs_placeAll (c2Cols trace program z alphas beta gamma heap)
    (c2Placements trace program z alphas beta gamma heap) _ hP hmem
    (fun v' e h ↦ ⟨(entry_unique hn h hin).1, (entry_unique hn h hin).2⟩) hin hsz p
  rw [c2Data_layout, c2Data_words]
  exact h

/-! ## The columns -/

/-- A chunk's coefficients: the quotient's from the chunk's start. -/
theorem chunkNovel_getD (novel : Array E) (sizes : List Nat) (c a : Nat) (ha : a < 2 ^ sizes.getD c 0) :
    (chunkNovel novel sizes c).getD a 0 = novel.getD (pre sizes c + a) 0 := by
  unfold chunkNovel pre
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  split_ifs with h
  · rfl
  · rw [Array.getElem?_eq_none (by omega)]

section Reads

variable (trace : Trace) (program : Spec.KeccakVm.Program) (z : Array K) (alphas : List E) (beta gamma : E)
  (heap : Array E)

/-- The heap read back. -/
theorem read_heap (p : List E) :
    mleLimbs ((c2Data trace program z alphas beta gamma heap).layout trace.shape)
      (c2Data trace program z alphas beta gamma heap).words .heap p =
      novelE trace.shape.heap.h (fun j ↦ (c2HeapNovel trace heap).getD j 0) p :=
  c2_read trace program z alphas beta gamma heap (v := trace.shape.heap.h) (by simp [c2Placements])
    (by simp [c2Cols, c2Columns]) p

/-- The tree quotient's first chunk read back. -/
theorem read_tree0 (p : List E) :
    mleLimbs ((c2Data trace program z alphas beta gamma heap).layout trace.shape)
      (c2Data trace program z alphas beta gamma heap).words (.treeQuotient 0) p =
      novelE trace.shape.heap.h (fun j ↦ (c2Tree trace heap).novel.getD j 0) p := by
  rw [c2_read trace program z alphas beta gamma heap (novel := chunkNovel (c2Tree trace heap).novel
    [trace.shape.heap.h, 0] 0) (v := trace.shape.heap.h) (by simp [c2Placements, List.zipIdx])
    (by simp [c2Cols, c2Columns]) p]
  unfold novelE
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  dsimp only
  rw [chunkNovel_getD _ _ 0 j (by simpa using hj)]
  simp [pre]

/-- The tree quotient's second chunk, its one coefficient, read back. -/
theorem read_tree1 (p : List E) :
    mleLimbs ((c2Data trace program z alphas beta gamma heap).layout trace.shape)
      (c2Data trace program z alphas beta gamma heap).words (.treeQuotient 1) p =
      (c2Tree trace heap).novel.getD (2 ^ trace.shape.heap.h) 0 := by
  rw [c2_read trace program z alphas beta gamma heap (novel := chunkNovel (c2Tree trace heap).novel
    [trace.shape.heap.h, 0] 1) (v := 0) (by simp [c2Placements, List.zipIdx]) (by simp [c2Cols, c2Columns]) p]
  unfold novelE
  simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Finset.range_zero, Finset.prod_empty, mul_one]
  rw [chunkNovel_getD _ _ 1 0 (by simp)]
  simp [pre]

/-- A constraint chunk read back. -/
theorem read_constraint {c e : Nat} (hc : (c2ConstraintChunks trace z gamma)[c]? = some e) (p : List E) :
    mleLimbs ((c2Data trace program z alphas beta gamma heap).layout trace.shape)
      (c2Data trace program z alphas beta gamma heap).words (.constraintQuotient c) p =
      novelE e (fun a ↦ (c2Constraint trace z gamma).novel.getD (pre (c2ConstraintChunks trace z gamma) c + a) 0) p := by
  have hz : (e, c) ∈ (c2ConstraintChunks trace z gamma).zipIdx := List.mem_zipIdx_iff_getElem?.mpr hc
  rw [c2_read trace program z alphas beta gamma heap (novel := chunkNovel (c2Constraint trace z gamma).novel
    (c2ConstraintChunks trace z gamma) c) (v := e)
    (by
      unfold c2Placements
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨(e, c), hz, rfl⟩))
    (by
      unfold c2Cols c2Columns
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨(e, c), hz, rfl⟩)) p]
  unfold novelE
  have he : (c2ConstraintChunks trace z gamma).getD c 0 = e := by simp [List.getD_eq_getElem?_getD, hc]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  dsimp only
  rw [chunkNovel_getD _ _ c j (by rw [he]; simpa using hj)]

/-- A used block's leaf chunk read back. -/
theorem read_leaf {index : Nat} {q : Quot} (hq : (index, q) ∈ c2Leaves trace program alphas beta heap) {c e : Nat}
    (hc : (chunks q.count)[c]? = some e) (p : List E) :
    mleLimbs ((c2Data trace program z alphas beta gamma heap).layout trace.shape)
      (c2Data trace program z alphas beta gamma heap).words (.leafQuotient index c) p =
      novelE e (fun a ↦ q.novel.getD (pre (chunks q.count) c + a) 0) p := by
  have hz : (e, c) ∈ (chunks q.count).zipIdx := List.mem_zipIdx_iff_getElem?.mpr hc
  rw [c2_read trace program z alphas beta gamma heap (novel := chunkNovel q.novel (chunks q.count) c) (v := e)
    (by
      unfold c2Placements c2LeafChunks
      simp only [List.mem_append, List.mem_flatMap, List.mem_map]
      refine Or.inr ⟨((index, q), (index, chunks q.count)), ?_, (e, c), hz, rfl⟩
      rw [zip_map_self]
      exact List.mem_map.mpr ⟨(index, q), hq, rfl⟩)
    (by
      unfold c2Cols c2Columns c2LeafChunks
      simp only [List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨(index, chunks q.count), ⟨(index, q), hq, rfl⟩, (e, c), hz, rfl⟩) p]
  unfold novelE
  have he : (chunks q.count).getD c 0 = e := by simp [List.getD_eq_getElem?_getD, hc]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  dsimp only
  rw [chunkNovel_getD _ _ c j (by rw [he]; simpa using hj)]

end Reads

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.c2_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.c2_read

/-- info: 'Pi1.Complete.Core.Assemble.read_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.read_leaf
