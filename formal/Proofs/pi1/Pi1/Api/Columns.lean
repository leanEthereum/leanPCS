-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Basic

/-!
# The stacks' column lists, as an API

What the proofs use of `Spec.Pi1.c1Columns`, `Spec.Pi1.setupColumns` and `Spec.Pi1.c2Columns`, so that no other
module unfolds them:

* **`mem_c1Columns`**, **`mem_c2Columns`**, **`mem_setupColumns`**: an entry `(column, variables, extension)` is in a
  list iff it is one of the list's kinds, with that kind's variables;
* each kind's entry is in its list (`c1_table_mem`, `c1_inverse_mem`, `c1_memory_mem`, `c1_qflock_mem`,
  `c1_bytecodeFinal_mem`; `c2_heap_mem`, `c2_tree0_mem`, `c2_tree1_mem`, `c2_constraintQuotient_mem`,
  `c2_leafQuotient_mem`), and each kind's entry has that kind's variables (`c1_table`, `c1_inverse`, `c1_qflock`,
  `c1_memory`, `c1_bytecodeFinal`, `setup_address`, `c2_heap`, `c2_constraintQuotient`);
* `C1`'s and the setup's lists depend on the shape's memory and bytecode sizes and heights only
  (`c1Columns_congr`, `setupColumns_congr`).
-/

@[expose] public section

namespace Pi1

open Spec.Pi1 Spec.KeccakVm

/-! ## `C1` -/

/-- **An entry of `C1`'s column list**: `q_flock`, a table's column or inverse, a memory limb or `bytecodeFinal`, with
its variables; none is in the extension field. -/
theorem mem_c1Columns {s : Shape} {col : Column} {v : ℕ} {e : Bool} :
    (col, v, e) ∈ c1Columns s ↔ e = false ∧
      ((col = .qflock ∧ v = s.heights.getD opSha3 0 + qflockRowBits) ∨
        (∃ t ∈ tables, ∃ c < t.width, col = .table t.opcode c ∧ v = s.heights.getD t.opcode 0) ∨
        (∃ t ∈ tables, col = .inverse t.opcode ∧ v = s.heights.getD t.opcode 0) ∨
        (∃ k < 4, col = .memory k ∧ v = s.logMemory) ∨
        (col = .bytecodeFinal ∧ v = s.logBytecode)) := by
  simp only [c1Columns, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro (((⟨rfl, rfl, rfl⟩ | ⟨t, ht, ⟨c, hc, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩) | ⟨k, hk, rfl, rfl, rfl⟩) |
      ⟨rfl, rfl, rfl⟩)
    · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, .inr (.inl ⟨t, ht, c, hc, rfl, rfl⟩)⟩
    · exact ⟨rfl, .inr (.inr (.inl ⟨t, ht, rfl, rfl⟩))⟩
    · exact ⟨rfl, .inr (.inr (.inr (.inl ⟨k, hk, rfl, rfl⟩)))⟩
    · exact ⟨rfl, .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨t, ht, c, hc, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact .inl (.inl (.inl ⟨rfl, rfl, rfl⟩))
    · exact .inl (.inl (.inr ⟨t, ht, .inl ⟨c, hc, rfl, rfl, rfl⟩⟩))
    · exact .inl (.inl (.inr ⟨t, ht, .inr ⟨rfl, rfl, rfl⟩⟩))
    · exact .inl (.inr ⟨k, hk, rfl, rfl, rfl⟩)
    · exact .inr ⟨rfl, rfl, rfl⟩

theorem c1_qflock_mem (s : Shape) :
    (Column.qflock, s.heights.getD opSha3 0 + qflockRowBits, false) ∈ c1Columns s :=
  mem_c1Columns.mpr ⟨rfl, .inl ⟨rfl, rfl⟩⟩

theorem c1_table_mem (s : Shape) {t : Table} (ht : t ∈ tables) {c : ℕ} (hc : c < t.width) :
    (Column.table t.opcode c, s.heights.getD t.opcode 0, false) ∈ c1Columns s :=
  mem_c1Columns.mpr ⟨rfl, .inr (.inl ⟨t, ht, c, hc, rfl, rfl⟩)⟩

theorem c1_inverse_mem (s : Shape) {t : Table} (ht : t ∈ tables) :
    (Column.inverse t.opcode, s.heights.getD t.opcode 0, false) ∈ c1Columns s :=
  mem_c1Columns.mpr ⟨rfl, .inr (.inr (.inl ⟨t, ht, rfl, rfl⟩))⟩

theorem c1_memory_mem (s : Shape) {k : ℕ} (hk : k < 4) : (Column.memory k, s.logMemory, false) ∈ c1Columns s :=
  mem_c1Columns.mpr ⟨rfl, .inr (.inr (.inr (.inl ⟨k, hk, rfl, rfl⟩)))⟩

theorem c1_bytecodeFinal_mem (s : Shape) : (Column.bytecodeFinal, s.logBytecode, false) ∈ c1Columns s :=
  mem_c1Columns.mpr ⟨rfl, .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))⟩

/-- `q_flock` in `C1` has `SHA3`'s height plus `11` variables. -/
theorem c1_qflock {s : Shape} {v : ℕ} {e : Bool} (h : (Column.qflock, v, e) ∈ c1Columns s) :
    v = s.heights.getD opSha3 0 + qflockRowBits ∧ e = false := by
  obtain ⟨rfl, ⟨-, rfl⟩ | ⟨_, -, _, -, ⟨⟩, -⟩ | ⟨_, -, ⟨⟩, -⟩ | ⟨_, -, ⟨⟩, -⟩ | ⟨⟨⟩, -⟩⟩ := mem_c1Columns.mp h
  exact ⟨rfl, rfl⟩

/-- A table column of `C1` has its table's height and an index below the width. -/
theorem c1_table {s : Shape} {op c v : ℕ} {e : Bool} (h : (Column.table op c, v, e) ∈ c1Columns s) :
    v = s.heights.getD op 0 ∧ e = false ∧ ∃ t ∈ tables, t.opcode = op ∧ c < t.width := by
  obtain ⟨rfl, ⟨⟨⟩, -⟩ | ⟨t, ht, _, hc, ⟨⟩, rfl⟩ | ⟨_, -, ⟨⟩, -⟩ | ⟨_, -, ⟨⟩, -⟩ | ⟨⟨⟩, -⟩⟩ := mem_c1Columns.mp h
  exact ⟨rfl, rfl, t, ht, rfl, hc⟩

/-- A table's inverse column in `C1` has its table's height. -/
theorem c1_inverse {s : Shape} {op v : ℕ} {e : Bool} (h : (Column.inverse op, v, e) ∈ c1Columns s) :
    v = s.heights.getD op 0 ∧ e = false := by
  obtain ⟨rfl, ⟨⟨⟩, -⟩ | ⟨_, -, _, -, ⟨⟩, -⟩ | ⟨_, -, ⟨⟩, rfl⟩ | ⟨_, -, ⟨⟩, -⟩ | ⟨⟨⟩, -⟩⟩ := mem_c1Columns.mp h
  exact ⟨rfl, rfl⟩

/-- A memory column of `C1` has `logMemory` variables. -/
theorem c1_memory {s : Shape} {k v : ℕ} {e : Bool} (h : (Column.memory k, v, e) ∈ c1Columns s) :
    v = s.logMemory ∧ e = false := by
  obtain ⟨rfl, ⟨⟨⟩, -⟩ | ⟨_, -, _, -, ⟨⟩, -⟩ | ⟨_, -, ⟨⟩, -⟩ | ⟨_, -, -, rfl⟩ | ⟨⟨⟩, -⟩⟩ := mem_c1Columns.mp h
  exact ⟨rfl, rfl⟩

/-- `bytecodeFinal` in `C1` has `logBytecode` variables. -/
theorem c1_bytecodeFinal {s : Shape} {v : ℕ} {e : Bool} (h : (Column.bytecodeFinal, v, e) ∈ c1Columns s) :
    v = s.logBytecode ∧ e = false := by
  obtain ⟨rfl, ⟨⟨⟩, -⟩ | ⟨_, -, _, -, ⟨⟩, -⟩ | ⟨_, -, ⟨⟩, -⟩ | ⟨_, -, ⟨⟩, -⟩ | ⟨-, rfl⟩⟩ := mem_c1Columns.mp h
  exact ⟨rfl, rfl⟩

/-- `C1`'s column list depends on the memory's and the bytecode's sizes and the heights only. -/
theorem c1Columns_congr {s s' : Shape} (h1 : s.logMemory = s'.logMemory) (h2 : s.logBytecode = s'.logBytecode)
    (h3 : s.heights = s'.heights) : c1Columns s = c1Columns s' := by
  unfold c1Columns
  rw [h1, h2, h3]

/-! ## The setup -/

/-- **An entry of the setup's column list**: the bytecode's tuples or the memory's addresses. -/
theorem mem_setupColumns {s : Shape} {col : Column} {v : ℕ} {e : Bool} :
    (col, v, e) ∈ setupColumns s ↔ e = false ∧
      ((col = .bytecodeTuple ∧ v = s.logBytecode + 4) ∨ (col = .address ∧ v = s.logMemory)) := by
  simp only [setupColumns, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr ⟨rfl, rfl, rfl⟩

/-- The setup's `address` column has `logMemory` variables. -/
theorem setup_address {s : Shape} {v : ℕ} {e : Bool} (h : (Column.address, v, e) ∈ setupColumns s) :
    v = s.logMemory ∧ e = false := by
  obtain ⟨rfl, ⟨⟨⟩, -⟩ | ⟨-, rfl⟩⟩ := mem_setupColumns.mp h
  exact ⟨rfl, rfl⟩

/-- The setup's column list depends on the memory's and the bytecode's sizes only. -/
theorem setupColumns_congr {s s' : Shape} (h1 : s.logMemory = s'.logMemory) (h2 : s.logBytecode = s'.logBytecode) :
    setupColumns s = setupColumns s' := by
  unfold setupColumns
  rw [h1, h2]

/-! ## `C2` -/

/-- **An entry of `C2`'s column list**: the heap, the tree quotient's two chunks, a constraint quotient chunk or a
block's leaf quotient chunk, with its variables; all are in the extension field. -/
theorem mem_c2Columns {h : ℕ} {cc : List ℕ} {lc : List (ℕ × List ℕ)} {col : Column} {v : ℕ} {e : Bool} :
    (col, v, e) ∈ c2Columns h cc lc ↔ e = true ∧
      ((col = .heap ∧ v = h) ∨ (col = .treeQuotient 0 ∧ v = h) ∨ (col = .treeQuotient 1 ∧ v = 0) ∨
        (∃ c, cc[c]? = some v ∧ col = .constraintQuotient c) ∨
        (∃ b sizes, (b, sizes) ∈ lc ∧ ∃ c, sizes[c]? = some v ∧ col = .leafQuotient b c)) := by
  simp only [c2Columns, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap]
  constructor
  · rintro (((hm | hm | hm) | hm) | ⟨⟨b, sizes⟩, hb, hm⟩)
    · simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      exact ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
    · simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      exact ⟨rfl, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
    · obtain ⟨⟨v', c⟩, hz, hm⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      exact ⟨rfl, .inr (.inr (.inr (.inl ⟨c, List.mem_zipIdx_iff_getElem?.mp hz, rfl⟩)))⟩
    · obtain ⟨⟨v', c⟩, hz, hm⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      exact ⟨rfl, .inr (.inr (.inr (.inr ⟨b, sizes, hb, c, List.mem_zipIdx_iff_getElem?.mp hz, rfl⟩)))⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨b, sizes, hb, c, hc, rfl⟩⟩
    · exact .inl (.inl (.inl rfl))
    · exact .inl (.inl (.inr (.inl rfl)))
    · exact .inl (.inl (.inr (.inr rfl)))
    · exact .inl (.inr (List.mem_map.mpr ⟨(v, c), List.mem_zipIdx_iff_getElem?.mpr hc, rfl⟩))
    · exact .inr ⟨(b, sizes), hb, List.mem_map.mpr ⟨(v, c), List.mem_zipIdx_iff_getElem?.mpr hc, rfl⟩⟩

theorem c2_heap_mem (h : ℕ) (cc : List ℕ) (lc : List (ℕ × List ℕ)) : (Column.heap, h, true) ∈ c2Columns h cc lc :=
  mem_c2Columns.mpr ⟨rfl, .inl ⟨rfl, rfl⟩⟩

theorem c2_tree0_mem (h : ℕ) (cc : List ℕ) (lc : List (ℕ × List ℕ)) :
    (Column.treeQuotient 0, h, true) ∈ c2Columns h cc lc :=
  mem_c2Columns.mpr ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩

theorem c2_tree1_mem (h : ℕ) (cc : List ℕ) (lc : List (ℕ × List ℕ)) :
    (Column.treeQuotient 1, 0, true) ∈ c2Columns h cc lc :=
  mem_c2Columns.mpr ⟨rfl, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩

theorem c2_constraintQuotient_mem {h : ℕ} {cc : List ℕ} (lc : List (ℕ × List ℕ)) {c v : ℕ} (hc : cc[c]? = some v) :
    (Column.constraintQuotient c, v, true) ∈ c2Columns h cc lc :=
  mem_c2Columns.mpr ⟨rfl, .inr (.inr (.inr (.inl ⟨c, hc, rfl⟩)))⟩

theorem c2_leafQuotient_mem {h : ℕ} (cc : List ℕ) {lc : List (ℕ × List ℕ)} {b : ℕ} {sizes : List ℕ}
    (hb : (b, sizes) ∈ lc) {c v : ℕ} (hc : sizes[c]? = some v) :
    (Column.leafQuotient b c, v, true) ∈ c2Columns h cc lc :=
  mem_c2Columns.mpr ⟨rfl, .inr (.inr (.inr (.inr ⟨b, sizes, hb, c, hc, rfl⟩)))⟩

/-- The heap column of `C2` has `h` variables. -/
theorem c2_heap {h : ℕ} {cc : List ℕ} {lc : List (ℕ × List ℕ)} {v : ℕ} {e : Bool}
    (hm : (Column.heap, v, e) ∈ c2Columns h cc lc) : v = h := by
  obtain ⟨-, ⟨-, rfl⟩ | ⟨⟨⟩, -⟩ | ⟨⟨⟩, -⟩ | ⟨_, -, ⟨⟩⟩ | ⟨_, _, -, _, -, ⟨⟩⟩⟩ := mem_c2Columns.mp hm
  rfl

/-- Constraint quotient chunk `c` of `C2` has `cc[c]` variables. -/
theorem c2_constraintQuotient {h : ℕ} {cc : List ℕ} {lc : List (ℕ × List ℕ)} {c v : ℕ} {e : Bool}
    (hm : (Column.constraintQuotient c, v, e) ∈ c2Columns h cc lc) : cc[c]? = some v := by
  obtain ⟨-, ⟨⟨⟩, -⟩ | ⟨⟨⟩, -⟩ | ⟨⟨⟩, -⟩ | ⟨_, hv, ⟨⟩⟩ | ⟨_, _, -, _, -, ⟨⟩⟩⟩ := mem_c2Columns.mp hm
  exact hv

end Pi1

end
