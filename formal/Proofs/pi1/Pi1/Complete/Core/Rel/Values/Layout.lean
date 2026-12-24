-- New here: where `StackLayout.new` puts a column, and a column's value read at a prefix of the digits.
module

public import Pi1.Complete.Core.Rel.Values.Bridge
import Pi1.Complete.Core.Rel.Quot.On

/-!
# A column's blocks in a stack, and its value

* **`mem_limbs`**: a block `StackLayout.new` gives a column comes from one of the column list's entries for it: its
  variables are the entry's, its limb below the entry's limb count (`3` for an `E` column, else `1`).
* **`mleLimbs_take`**: a column whose blocks have at most `n` variables has the same value at `w` and at its first `n`
  coordinates; **`mleLimbs_kColumn`**: a `K` column's value (one limb) is `mleB` of its block (`stackK`).
* The entries of the three stacks' column lists (`c1Columns`, `setupColumns`, `c2Columns`) for the columns the
  values at `t` read.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Core.Values

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm

/-! ## The layout's blocks -/

/-- `StackLayout.new`'s step: a block at the offset, the offset past it. -/
def layoutStep (acc : List (Column × Nat × Nat × Nat) × Nat) (p : Column × Nat × Nat) :
    List (Column × Nat × Nat × Nat) × Nat :=
  (acc.1 ++ [(p.1, p.2.1, p.2.2, acc.2)], acc.2 + 2 ^ p.2.2)

/-- `StackLayout.new`'s pieces, sorted. -/
def layoutPieces (columns : List (Column × Nat × Bool)) : List (Column × Nat × Nat) :=
  (columns.flatMap fun (column, vars, eValued) ↦
    (List.range (if eValued then 3 else 1)).map fun limb ↦ (column, limb, vars)).mergeSort
      fun a b ↦ a.2.2 ≥ b.2.2

theorem blocks_eq (columns : List (Column × Nat × Bool)) :
    (StackLayout.new columns).blocks = ((layoutPieces columns).foldl layoutStep ([], 0)).1 := rfl

theorem mem_foldl_layoutStep : ∀ (ps : List (Column × Nat × Nat)) (acc : List (Column × Nat × Nat × Nat) × Nat)
    (b : Column × Nat × Nat × Nat), b ∈ (ps.foldl layoutStep acc).1 → b ∈ acc.1 ∨ (b.1, b.2.1, b.2.2.1) ∈ ps
  | [], _, _, h => Or.inl h
  | p :: ps, acc, b, h => by
    rcases mem_foldl_layoutStep ps (layoutStep acc p) b h with h1 | h1
    · simp only [layoutStep, List.mem_append, List.mem_singleton] at h1
      rcases h1 with h1 | rfl
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h1)

/-- **A block comes from an entry** of the column list: its column, its variables, its limb below the entry's limb
count. -/
theorem mem_blocks {columns : List (Column × Nat × Bool)} {b : Column × Nat × Nat × Nat}
    (hb : b ∈ (StackLayout.new columns).blocks) :
    ∃ e, (b.1, b.2.2.1, e) ∈ columns ∧ b.2.1 < (if e then 3 else 1) := by
  rw [blocks_eq] at hb
  rcases mem_foldl_layoutStep _ _ b hb with h | h
  · simp at h
  · rw [layoutPieces, List.mem_mergeSort] at h
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨⟨c, v, e⟩, hmem, l, hl, heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    exact ⟨e, hmem, hl⟩

/-- **A column's block** (limb, variables, offset) comes from an entry for the column. -/
theorem mem_limbs {columns : List (Column × Nat × Bool)} {column : Column} {x : Nat × Nat × Nat}
    (hx : x ∈ (StackLayout.new columns).limbs column) :
    ∃ e, (column, x.2.1, e) ∈ columns ∧ x.1 < (if e then 3 else 1) := by
  simp only [StackLayout.limbs, List.mem_map, List.mem_filter, beq_iff_eq] at hx
  obtain ⟨⟨c, l, v, o⟩, ⟨hb, rfl⟩, rfl⟩ := hx
  exact mem_blocks hb

/-- A column all of whose entries are `K` columns of at most `n` variables: its blocks are limb `0`, of at most `n`
variables. -/
theorem limbs_kColumn {columns : List (Column × Nat × Bool)} {column : Column} {n : Nat}
    (h : ∀ v e, (column, v, e) ∈ columns → v ≤ n ∧ e = false) :
    ∀ x ∈ (StackLayout.new columns).limbs column, x.1 = 0 ∧ x.2.1 ≤ n := fun x hx ↦ by
  obtain ⟨e, hmem, hl⟩ := mem_limbs hx
  obtain ⟨hv, rfl⟩ := h _ _ hmem
  exact ⟨by simpa using hl, hv⟩

/-- A column all of whose entries have at most `n` variables: its blocks have at most `n` variables. -/
theorem limbs_vars {columns : List (Column × Nat × Bool)} {column : Column} {n : Nat}
    (h : ∀ v e, (column, v, e) ∈ columns → v ≤ n) :
    ∀ x ∈ (StackLayout.new columns).limbs column, x.2.1 ≤ n := fun x hx ↦ by
  obtain ⟨e, hmem, -⟩ := mem_limbs hx
  exact h _ _ hmem

/-! ## A column's value -/

theorem log2Ceil_extract (words : Array K) (o v : Nat) : log2Ceil (words.extract o (o + 2 ^ v)).size ≤ v :=
  Quot.log2Ceil_le (by rw [Array.size_extract]; exact Nat.sub_le_iff_le_add'.mpr (Nat.min_le_left _ _))

/-- Limb `l`'s value of a column: `mleB` of its block, `0` with none. -/
def limbValue (layout : StackLayout) (words : Array K) (column : Column) (w : List E) (l : Nat) : E :=
  match (layout.limbs column).find? (·.1 == l) with
  | some (_, vars, offset) => mleB (words.extract offset (offset + 2 ^ vars)) w
  | none => 0

/-- `mleLimbs` is the three limbs' values in the basis of `E`. -/
theorem mleLimbs_eq (layout : StackLayout) (words : Array K) (column : Column) (w : List E) :
    mleLimbs layout words column w = limbValue layout words column w 0 +
      ⟨0, 1, 0⟩ * limbValue layout words column w 1 + ⟨0, 0, 1⟩ * limbValue layout words column w 2 := rfl

theorem limbValue_take (layout : StackLayout) (words : Array K) (column : Column) (w : List E) {n : Nat}
    (h : ∀ x ∈ layout.limbs column, x.2.1 ≤ n) (l : Nat) :
    limbValue layout words column (w.take n) l = limbValue layout words column w l := by
  unfold limbValue
  rcases hf : (layout.limbs column).find? (·.1 == l) with _ | ⟨l', v, o⟩
  · rw [hf]
  · rw [hf]
    have hv : v ≤ n := h _ (List.mem_of_find?_eq_some hf)
    exact mleB_take _ _ ((log2Ceil_extract words o v).trans hv)

/-- **A column's value at a prefix**: blocks of at most `n` variables read only the first `n` coordinates. -/
theorem mleLimbs_take (layout : StackLayout) (words : Array K) (column : Column) (w : List E) {n : Nat}
    (h : ∀ x ∈ layout.limbs column, x.2.1 ≤ n) :
    mleLimbs layout words column (w.take n) = mleLimbs layout words column w := by
  rw [mleLimbs_eq, mleLimbs_eq, limbValue_take layout words column w h, limbValue_take layout words column w h,
    limbValue_take layout words column w h]

/-- A limb the column lacks has value `0`. -/
theorem limbValue_none (layout : StackLayout) (words : Array K) (column : Column) (w : List E) (l : Nat)
    (h : (layout.limbs column).find? (·.1 == l) = none) : limbValue layout words column w l = 0 := by
  unfold limbValue
  rw [h]

/-- **A `K` column's value** at a prefix: `mleB` of its block. -/
theorem mleLimbs_kColumn (layout : StackLayout) (words : Array K) (column : Column) (w : List E) {n : Nat}
    (h : ∀ x ∈ layout.limbs column, x.1 = 0 ∧ x.2.1 ≤ n) :
    mleLimbs layout words column (w.take n) = mleB (stackK layout words column) w := by
  rw [mleLimbs_take layout words column w fun x hx ↦ (h x hx).2, mleLimbs_eq]
  have hnone : ∀ l, l ≠ 0 → (layout.limbs column).find? (·.1 == l) = none := fun l hl ↦
    List.find?_eq_none.mpr fun x hx ↦ by simp [(h x hx).1, Ne.symm hl]
  rw [limbValue_none _ _ _ _ 1 (hnone 1 (by omega)), limbValue_none _ _ _ _ 2 (hnone 2 (by omega)),
    mul_zero, mul_zero, add_zero, add_zero]
  have hhead : (layout.limbs column).find? (·.1 == 0) = (layout.limbs column).head? := by
    rcases hc : layout.limbs column with _ | ⟨x, xs⟩
    · rfl
    · have hx : x.1 = 0 := (h x (by rw [hc]; exact List.mem_cons_self ..)).1
      simp [hx]
  unfold limbValue stackK
  rw [hhead]
  rcases (layout.limbs column).head? with _ | ⟨l, v, o⟩
  · simp [mleB, log2Ceil]
  · rfl

/-! ## The columns the values at `t` read -/

/-- A table column of `C1` has its table's height and an index below the width. -/
theorem c1_table {s : Shape} {op c v : Nat} {e : Bool} (h : (Column.table op c, v, e) ∈ c1Columns s) :
    v = s.heights.getD op 0 ∧ e = false ∧ ∃ t ∈ tables, t.opcode = op ∧ c < t.width := by
  unfold c1Columns at h
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map, List.mem_range] at h
  rcases h with ((h | ⟨t, ht, h⟩) | ⟨k, -, h⟩) | h
  · simp at h
  · rcases h with ⟨c', hc', h⟩ | h
    · simp only [Prod.mk.injEq, Column.table.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, t, ht, rfl, hc'⟩
    · simp at h
  · simp at h
  · simp at h

/-- A memory column of `C1` has `logMemory` variables. -/
theorem c1_memory {s : Shape} {k v : Nat} {e : Bool} (h : (Column.memory k, v, e) ∈ c1Columns s) :
    v = s.logMemory ∧ e = false := by
  unfold c1Columns at h
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map, List.mem_range] at h
  rcases h with ((h | ⟨t, ht, h⟩) | ⟨k', -, h⟩) | h
  · simp at h
  · rcases h with ⟨c', -, h⟩ | h <;> simp at h
  · simp only [Prod.mk.injEq, Column.memory.injEq] at h
    exact ⟨h.2.1.symm, h.2.2.symm⟩
  · simp at h

/-- `bytecodeFinal` in `C1` has `logBytecode` variables. -/
theorem c1_bytecodeFinal {s : Shape} {v : Nat} {e : Bool} (h : (Column.bytecodeFinal, v, e) ∈ c1Columns s) :
    v = s.logBytecode ∧ e = false := by
  unfold c1Columns at h
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map, List.mem_range] at h
  rcases h with ((h | ⟨t, ht, h⟩) | ⟨k', -, h⟩) | h
  · simp at h
  · rcases h with ⟨c', -, h⟩ | h <;> simp at h
  · simp at h
  · simp only [Prod.mk.injEq, true_and] at h
    exact ⟨h.1, h.2⟩

/-- The setup's `address` column has `logMemory` variables. -/
theorem setup_address {s : Shape} {v : Nat} {e : Bool} (h : (Column.address, v, e) ∈ setupColumns s) :
    v = s.logMemory ∧ e = false := by
  unfold setupColumns at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · simp at h
  · simp only [Prod.mk.injEq, true_and] at h
    exact h

/-- The heap column of `C2` has `h` variables. -/
theorem c2_heap {h : Nat} {cc : List Nat} {lc : List (Nat × List Nat)} {v : Nat} {e : Bool}
    (hm : (Column.heap, v, e) ∈ c2Columns h cc lc) : v = h := by
  unfold c2Columns at hm
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map] at hm
  rcases hm with ((hm | hm | hm) | ⟨_, -, hm⟩) | ⟨_, -, _, -, hm⟩
  · simp only [Prod.mk.injEq, true_and] at hm
    exact hm.1
  all_goals simp at hm

/-- Constraint quotient chunk `c` of `C2` has `cc[c]` variables. -/
theorem c2_constraintQuotient {h : Nat} {cc : List Nat} {lc : List (Nat × List Nat)} {c v : Nat} {e : Bool}
    (hm : (Column.constraintQuotient c, v, e) ∈ c2Columns h cc lc) : cc[c]? = some v := by
  unfold c2Columns at hm
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map] at hm
  rcases hm with ((hm | hm | hm) | ⟨⟨v', c'⟩, hz, hm⟩) | ⟨_, -, _, -, hm⟩
  · simp at hm
  · simp at hm
  · simp at hm
  · simp only [Prod.mk.injEq, Column.constraintQuotient.injEq] at hm
    obtain ⟨rfl, rfl, -⟩ := hm
    exact List.mem_zipIdx_iff_getElem?.mp hz
  · simp at hm

end Pi1.Complete.Core.Values

end

/-- info: 'Pi1.Complete.Core.Values.mleLimbs_kColumn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.mleLimbs_kColumn

/-- info: 'Pi1.Complete.Core.Values.mem_limbs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.mem_limbs
