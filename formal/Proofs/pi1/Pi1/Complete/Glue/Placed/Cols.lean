-- New here: the stacks' column lists, each column once, and where each of the relations' columns sits.
module

public import Pi1.Complete.Glue.Placed.Lin
public import Pi1.Complete.Core.Rel.Assemble.Columns
public import Pi1.Complete.Core.Batch.Weights.Layout
public import Pi1.Complete.Core.Batch.Inner.Layout
public import Pi1.Ids.EvalShapes
-- `JUMP`'s column `w` by name: the kernel evaluates the string tests with the core string functions' bodies.
import all Init.Data.String.Basic
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.Repr
import all Init.Data.ToString.Basic
public import Pi1.Ids.Cvec

/-!
# The stacks' column lists

Each commitment's column list (`Pi1.Ids.columnsOf`) names each column once (`nodup_columnsOf`): `C1`'s keys do not depend
on the shape (`c1Columns_fst`, by the kernel at one shape), `C2`'s by `c2Columns_nodup` with the leaf blocks
distinct, the setup's two. A column listed once with its variables (**`ColIn`**) has aligned blocks in its layout
(`colBlocks_of_colIn`, by `colBlocks_new`), and its layout's variables for it are at most its own
(`lv_le_colV`). Where the relations' columns sit: `colIn_table`, `colIn_inverse`, `colIn_memory`, …
-/

@[expose] public section

namespace Pi1.Complete.Glue.Placed

open LeanVM.Parameters Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Pi1.Ids

/-- **A column listed in its commitment's column list with its variables.** -/
def ColIn (X : Shape) (col : Column) : Prop := ∃ ev, (col, colV X col, ev) ∈ columnsOf X col.commitment

/-! ## Each column once -/

theorem filter_single {cols : List (Column × ℕ × Bool)} (hn : (cols.map Prod.fst).Nodup) {col : Column} {v : ℕ}
    {ev : Bool} (h : (col, v, ev) ∈ cols) : cols.filter (fun x ↦ x.1 == col) = [(col, v, ev)] := by
  induction cols with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨hx, hn⟩ := hn
    rcases List.mem_cons.mp h with rfl | h
    · rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.mpr]
      intro y hy hyc
      simp only [beq_iff_eq] at hyc
      exact hx (List.mem_map.mpr ⟨y, hy, hyc⟩)
    · have hne : x.1 ≠ col := fun he ↦ hx (List.mem_map.mpr ⟨_, h, he.symm⟩)
      rw [List.filter_cons_of_neg (by simpa using hne)]
      exact ih hn h

theorem c1Columns_fst (X : Shape) : (c1Columns X).map Prod.fst = (c1Columns default).map Prod.fst := by
  simp [c1Columns, List.map_flatMap, Function.comp_def]

set_option maxRecDepth 100000 in
theorem nodup_c1_default : ((c1Columns default).map Prod.fst).Nodup := by decide +kernel

/-- **Each commitment's column list names each column once.** -/
theorem nodup_columnsOf (X : Shape) : ∀ c, ((columnsOf X c).map Prod.fst).Nodup
  | .c1 => by show ((c1Columns X).map Prod.fst).Nodup; rw [c1Columns_fst]; exact nodup_c1_default
  | .c2 => Pi1.Complete.Core.Assemble.c2Columns_nodup _ _ _ (Pi1.Complete.Weights.leafChunks_nodup X)
  | .setup => by show ((setupColumns X).map Prod.fst).Nodup; simp [setupColumns]

/-- **A listed column has aligned blocks.** -/
theorem colBlocks_of_colIn {X : Shape} {col : Column} (h : ColIn X col) :
    Pi1.Complete.ColBlocks (Pi1.Ids.layoutOf X col.commitment) col := by
  obtain ⟨ev, hin⟩ := h
  rw [layoutOf_eq]
  exact Pi1.Complete.colBlocks_new _ col _ ev (filter_single (nodup_columnsOf X _) hin)

/-- **A layout's variables for a column are at most the column's.** -/
theorem lv_le_colV (X : Shape) (c : Commitment) (col : Column) : lv (Pi1.Ids.layoutOf X c) col ≤ colV X col :=
  lv_of_vars (limbs_colV X c col)

/-! ## Where the relations' columns sit -/

/-- A table of the Keccak VM's: its index's. -/
theorem table_mem {tab : Table} (h : tab ∈ tables) : tab.opcode < 6 ∧ tables.getD tab.opcode default = tab := by
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩

/-- Each table column is listed in its commitment. -/
theorem colIn_table {X : Shape} {o c : ℕ} (ho : o < 6) (hc : c < (tables.getD o default).width) :
    ColIn X (.table o c) := by
  refine ⟨false, ?_⟩
  show (Column.table o c, X.heights.getD o 0, false) ∈ c1Columns X
  unfold c1Columns
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨tables.getD o default, Pi1.Ids.tables_mem ho, ?_⟩
  apply List.mem_append_left
  refine List.mem_map.mpr ⟨c, List.mem_range.mpr hc, ?_⟩
  rw [tables_opcodeE o ho]

/-- Each table's inverse column is listed in its commitment. -/
theorem colIn_inverse {X : Shape} {o : ℕ} (ho : o < 6) : ColIn X (.inverse o) := by
  refine ⟨false, ?_⟩
  show (Column.inverse o, X.heights.getD o 0, false) ∈ c1Columns X
  unfold c1Columns
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨tables.getD o default, Pi1.Ids.tables_mem ho, ?_⟩
  apply List.mem_append_right
  rw [tables_opcodeE o ho]
  exact List.mem_singleton_self _

/-- The memory columns are listed in their commitment. -/
theorem colIn_memory {X : Shape} {k : ℕ} (hk : k < 4) : ColIn X (.memory k) := by
  refine ⟨false, ?_⟩
  show (Column.memory k, X.logMemory, false) ∈ c1Columns X
  unfold c1Columns
  apply List.mem_append_left; apply List.mem_append_right
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩

/-- `bytecodeFinal` is listed in its commitment. -/
theorem colIn_bytecodeFinal {X : Shape} : ColIn X .bytecodeFinal := by
  refine ⟨false, ?_⟩
  show (Column.bytecodeFinal, X.logBytecode, false) ∈ c1Columns X
  unfold c1Columns
  apply List.mem_append_right
  exact List.mem_singleton_self _

/-- The heap column is listed in its commitment. -/
theorem colIn_heap {X : Shape} : ColIn X .heap :=
  ⟨true, by show (Column.heap, X.heap.h, true) ∈ c2Columns _ _ _; unfold c2Columns; simp⟩

/-- Tree quotient `0` is listed in its commitment. -/
theorem colIn_tree0 {X : Shape} : ColIn X (.treeQuotient 0) :=
  ⟨true, by show (Column.treeQuotient 0, X.heap.h, true) ∈ c2Columns _ _ _; unfold c2Columns; simp⟩

/-- Tree quotient `1` is listed in its commitment. -/
theorem colIn_tree1 {X : Shape} : ColIn X (.treeQuotient 1) :=
  ⟨true, by show (Column.treeQuotient 1, 0, true) ∈ c2Columns _ _ _; unfold c2Columns; simp⟩

/-- Each constraint quotient chunk is listed in its commitment. -/
theorem colIn_cq {X : Shape} {c : ℕ} (hc : c < (chunks (constraintCount X)).length) :
    ColIn X (.constraintQuotient c) := by
  refine ⟨true, ?_⟩
  show (Column.constraintQuotient c, (chunks (constraintCount X)).getD c 0, true) ∈
    c2Columns X.heap.h (chunks (constraintCount X)) (Pi1.Ids.leafChunksOf X)
  unfold c2Columns
  apply List.mem_append_left; apply List.mem_append_right
  refine List.mem_map.mpr ⟨((chunks (constraintCount X))[c], c), List.mem_iff_getElem.mpr ⟨c, by simpa using hc,
    by simp⟩, ?_⟩
  simp [List.getElem?_eq_getElem hc]

/-- Each leaf quotient chunk is listed in its commitment. -/
theorem colIn_leaf {X : Shape} {b c : ℕ} {sizes : List ℕ} (hb : (b, sizes) ∈ Pi1.Ids.leafChunksOf X)
    (hc : c < sizes.length) : ColIn X (.leafQuotient b c) := by
  refine ⟨true, ?_⟩
  show (Column.leafQuotient b c, (blockSizes (X.heap.blocks.getD b default)).getD c 0, true) ∈
    c2Columns X.heap.h (chunks (constraintCount X)) (Pi1.Ids.leafChunksOf X)
  rw [← mem_leafChunksOf hb]
  unfold c2Columns
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨(b, sizes), hb, ?_⟩
  refine List.mem_map.mpr ⟨(sizes[c], c), List.mem_iff_getElem.mpr ⟨c, by simpa using hc, by simp⟩, ?_⟩
  simp [List.getElem?_eq_getElem hc]

/-- The bytecode tuple is listed in its commitment. -/
theorem colIn_tuple {X : Shape} : ColIn X .bytecodeTuple :=
  ⟨false, by show (Column.bytecodeTuple, X.logBytecode + 4, false) ∈ setupColumns X; simp [setupColumns]⟩

/-- The address column is listed in its commitment. -/
theorem colIn_address {X : Shape} : ColIn X .address :=
  ⟨false, by show (Column.address, X.logMemory, false) ∈ setupColumns X; simp [setupColumns]⟩

set_option maxRecDepth 100000 in
/-- `JUMP`'s column `w` is one of its columns. -/
theorem jump_w_lt : colIndex (tables.getD opJump default).columns "w" < (tables.getD opJump default).width := by
  decide +kernel

/-- A used block's leaf chunks are in `C2`'s list. -/
theorem leafChunk_mem {X : Shape} {bi : Block × ℕ} (hbi : bi ∈ X.heap.blocks.zipIdx) (hu : bi.1.leaves ≠ .unused) :
    (bi.2, blockSizes bi.1) ∈ Pi1.Ids.leafChunksOf X := by
  rw [leafChunksOf_code, Pi1.Sound.Code.leafChunksOf_eq]
  refine List.mem_filterMap.mpr ⟨bi, hbi, ?_⟩
  obtain ⟨⟨lv, r, pos⟩, i⟩ := bi
  cases lv <;> first | (exfalso; exact hu rfl) | rfl

end Pi1.Complete.Glue.Placed

end

/-- info: 'Pi1.Complete.Glue.Placed.nodup_columnsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.Placed.nodup_columnsOf

/-- info: 'Pi1.Complete.Glue.Placed.colBlocks_of_colIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.Placed.colBlocks_of_colIn
