-- New here: `Q_W` at the prover's own arguments is exact and fits (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.AtT.Constraint.Sha3
public import Pi1.Complete.Core.Rel.Quot.PartSha3
public import Pi1.Complete.Core.Rel.Quot.Sum
public import Pi1.Complete.Core.Trace.Copies.Names
public import Security.Pi1

/-!
# `Q_W` on the placed trace

The parts `constraintParts` makes (`AtT.partOf`) at `c2Of`'s columns (`colsOfT`), counters' inverses (`invOfT`) and
`q_flock`'s words: each table's numerator is `Q · w_r` with the part's coefficients (**`honest_part_exact`**, from
`TraceFacts`: `JUMP`'s constraints, the counters nonzero, the lanes the `q_flock` words), the public part's too, and
`Q_W` the sum of the parts holds and fits `constraintCount` (**`constraint_exact`**).
-/

@[expose] public section

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.QuotHonest

open LeanVM.Parameters Spec Spec.Pi1.Prover
open Pi1.Complete.Core.Quot
open Pi1.Complete.Core.AtT (partOf copiesFrom numPart partOf_t partOf_r)
open Base.Novel (nov)

/-! ## The tables -/

theorem tables_getD {table : Spec.KeccakVm.Table} (h : table ∈ Spec.KeccakVm.tables) :
    Spec.KeccakVm.tables.getD table.opcode default = table := by
  simp only [Spec.KeccakVm.tables, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem opcode_lt {table : Spec.KeccakVm.Table} (h : table ∈ Spec.KeccakVm.tables) :
    table.opcode < Spec.KeccakVm.nTables := by
  simp only [Spec.KeccakVm.tables, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem countColumns_lt (t : Spec.KeccakVm.Table) : ∀ c ∈ t.countColumns, c < t.width := by
  intro c hc
  unfold Spec.KeccakVm.Table.countColumns at hc
  exact List.mem_range.mp (List.mem_filter.mp hc).1

theorem width_le {table : Spec.KeccakVm.Table} (h : table ∈ Spec.KeccakVm.tables) : table.width ≤ 86 := by
  simp only [Spec.KeccakVm.tables, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Spec.KeccakVm.Table.width, Spec.KeccakVm.arithColumns, Spec.KeccakVm.setColumns, Spec.KeccakVm.derefColumns,
      Spec.KeccakVm.jumpColumns, Spec.KeccakVm.sha3Columns, Spec.KeccakVm.sha3StateCells]

theorem countColumns_len {table : Spec.KeccakVm.Table} (h : table ∈ Spec.KeccakVm.tables) :
    table.countColumns.length ≤ 86 := by
  have := width_le h
  unfold Spec.KeccakVm.Table.countColumns
  exact (List.length_filter_le _ _).trans (by rw [List.length_range]; exact this)

theorem jump_idx : Spec.KeccakVm.colIndex Spec.KeccakVm.jumpColumns "b" < Spec.KeccakVm.jumpColumns.length ∧
    Spec.KeccakVm.colIndex Spec.KeccakVm.jumpColumns "v_cond" < Spec.KeccakVm.jumpColumns.length ∧
    Spec.KeccakVm.colIndex Spec.KeccakVm.jumpColumns "w" < Spec.KeccakVm.jumpColumns.length := by decide

theorem mem_copiesFrom (gamma : E) : ∀ (l : List (String × ℕ)) (q : E) (x : E × ℕ × ℕ × UInt64),
    x ∈ copiesFrom gamma l q → ∃ name, (name, x.2.1) ∈ l ∧ Spec.KeccakVm.keccakSlot name = some x.2.2.1 ∧
      x.2.2.2 = Spec.KeccakVm.keccakSlotOffset name
  | [], _, _, h => by simp [copiesFrom] at h
  | (name, c) :: l, q, x, h => by
    unfold copiesFrom at h
    split at h
    · rename_i slot hslot
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨name, by simp, hslot, rfl⟩
      · obtain ⟨n, hn, h1, h2⟩ := mem_copiesFrom gamma l _ x h'
        exact ⟨n, List.mem_cons_of_mem _ hn, h1, h2⟩
    · obtain ⟨n, hn, h1, h2⟩ := mem_copiesFrom gamma l q x h
      exact ⟨n, List.mem_cons_of_mem _ hn, h1, h2⟩

theorem copiesFrom_ne_nil (gamma : E) : ∀ (l : List (String × ℕ)) (q : E),
    (∃ nc ∈ l, (Spec.KeccakVm.keccakSlot nc.1).isSome) → copiesFrom gamma l q ≠ []
  | [], _, ⟨_, h, _⟩ => by simp at h
  | (name, c) :: l, q, ⟨nc, hnc, hs⟩ => by
    unfold copiesFrom
    split
    · simp
    · rename_i hnone
      rcases List.mem_cons.mp hnc with rfl | h'
      · simp [hnone] at hs
      · exact copiesFrom_ne_nil gamma l q ⟨nc, h', hs⟩

theorem sha3_slot : ∃ nc ∈ Spec.KeccakVm.sha3Columns.zipIdx, (Spec.KeccakVm.keccakSlot nc.1).isSome := by
  have h9 : 9 < Spec.KeccakVm.sha3Columns.zipIdx.length := by simp [Ids.sha3Columns_length]
  refine ⟨Spec.KeccakVm.sha3Columns.zipIdx[9], List.getElem_mem h9, ?_⟩
  rw [List.getElem_zipIdx]
  have h := Pi1.Complete.Core.Trace.Copies.keccakSlot_sha3 9 (by norm_num)
  rw [List.getD_eq_getElem _ _ (by rw [Ids.sha3Columns_length]; norm_num)] at h
  simp only at h ⊢
  rw [h]
  rfl

/-! ## The parts' fields -/

theorem jump_ne_sha3 : Spec.KeccakVm.opJump ≠ Spec.KeccakVm.opSha3 := by decide
theorem sha3_ne_jump : Spec.KeccakVm.opSha3 ≠ Spec.KeccakVm.opJump := by decide

theorem partOf_jump_some {shape : Spec.Pi1.Shape} {gamma p : E} {table : Spec.KeccakVm.Table} {g1 g2 : E}
    (h : (partOf shape gamma table p).jump = some (g1, g2)) : table.opcode = Spec.KeccakVm.opJump := by
  unfold partOf at h
  by_contra hj
  simp [hj] at h

theorem partOf_copies_nil {shape : Spec.Pi1.Shape} {gamma p : E} {table : Spec.KeccakVm.Table}
    (hs : table.opcode ≠ Spec.KeccakVm.opSha3) : (partOf shape gamma table p).copies = [] := by
  unfold partOf
  by_cases hj : table.opcode = Spec.KeccakVm.opJump <;> simp [hj, hs, jump_ne_sha3]

theorem partOf_copies_mem {shape : Spec.Pi1.Shape} {gamma p : E} {table : Spec.KeccakVm.Table} {x : E × ℕ × ℕ × UInt64}
    (hx : x ∈ (partOf shape gamma table p).copies) :
    ∃ name, (name, x.2.1) ∈ table.columns.zipIdx ∧ Spec.KeccakVm.keccakSlot name = some x.2.2.1 ∧
      x.2.2.2 = Spec.KeccakVm.keccakSlotOffset name := by
  unfold partOf at hx
  by_cases hs : table.opcode = Spec.KeccakVm.opSha3
  · have hj : table.opcode ≠ Spec.KeccakVm.opJump := by rw [hs]; decide
    simp only [hs, ↓reduceIte] at hx
    exact mem_copiesFrom gamma _ _ x hx
  · by_cases hj : table.opcode = Spec.KeccakVm.opJump <;> simp [hj, hs, jump_ne_sha3] at hx

theorem partOf_copies_ne {shape : Spec.Pi1.Shape} {gamma p : E} {table : Spec.KeccakVm.Table}
    (hs : table.opcode = Spec.KeccakVm.opSha3) (hcols : table.columns = Spec.KeccakVm.sha3Columns) :
    (partOf shape gamma table p).copies ≠ [] := by
  unfold partOf
  have hj : table.opcode ≠ Spec.KeccakVm.opJump := by rw [hs]; decide
  simp only [hs, ↓reduceIte, hcols]
  exact copiesFrom_ne_nil gamma _ _ sha3_slot

/-- **The part's count covers its numerator's degrees** (and is bounded). -/
theorem partOf_count (shape : Spec.Pi1.Shape) (gamma p : E) (table : Spec.KeccakVm.Table) :
    (2 ^ shape.heights.getD table.opcode 0 - 1) * (1 + table.countColumns.length) <
        (partOf shape gamma table p).count + 2 ^ shape.heights.getD table.opcode 0 ∧
      ((partOf shape gamma table p).jump.isSome →
        2 * (2 ^ shape.heights.getD table.opcode 0 - 1) <
          (partOf shape gamma table p).count + 2 ^ shape.heights.getD table.opcode 0) ∧
      ((partOf shape gamma table p).copies ≠ [] →
        shape.heights.getD table.opcode 0 * (2 ^ shape.heights.getD table.opcode 0 / 2) <
          (partOf shape gamma table p).count + 2 ^ shape.heights.getD table.opcode 0) ∧
      (partOf shape gamma table p).count ≤ (2 ^ shape.heights.getD table.opcode 0 - 1) *
        (1 + table.countColumns.length) + 2 ^ shape.heights.getD table.opcode 0 +
          shape.heights.getD table.opcode 0 * (2 ^ shape.heights.getD table.opcode 0 / 2) + 1 := by
  unfold partOf Spec.Pi1.degree
  dsimp only
  generalize shape.heights.getD table.opcode 0 = r
  have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  by_cases hj : table.opcode = Spec.KeccakVm.opJump
  · simp only [hj, jump_ne_sha3, ↓reduceIte, Option.isSome_some, List.isEmpty_nil, ne_eq, not_true_eq_false,
      IsEmpty.forall_iff, true_implies]
    exact ⟨by omega, by omega, trivial, by omega⟩
  · by_cases hs : table.opcode = Spec.KeccakVm.opSha3
    · simp only [hs, sha3_ne_jump, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, IsEmpty.forall_iff,
        true_and]
      split_ifs with he
      · refine ⟨by omega, fun h ↦ absurd (List.isEmpty_iff.mp he) h, by omega⟩
      · refine ⟨by omega, fun _ ↦ by omega, by omega⟩
    · simp only [hj, hs, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, IsEmpty.forall_iff, List.isEmpty_nil,
        ne_eq, not_true_eq_false, true_and]
      refine ⟨by omega, by omega⟩

/-! ## `c2Of`'s columns and the rows' facts -/

/-- `c2Of`'s novel columns of table `t` (`tableNovel.getD t`). -/
def colsOfT (trace : Trace) (t : ℕ) : Array (Array K) :=
  (trace.tables.getD t #[]).map (novelK (trace.shape.heights.getD t 0))

/-- The counters' inverses on table `t`'s rows (`c2Of`'s `inverses`, as values). -/
def invValsOf (trace : Trace) (t : ℕ) : Array K :=
  Array.ofFn (n := 2 ^ trace.shape.heights.getD t 0) fun i ↦
    ((Spec.KeccakVm.tables.getD t default).countColumns.foldl (fun acc c ↦ acc * trace.cell t c i.val) 1)⁻¹

/-- `c2Of`'s inverse column of table `t`. -/
def invOfT (trace : Trace) (t : ℕ) : Array K := novelK (trace.shape.heights.getD t 0) (invValsOf trace t)

theorem foldl_mulK (f : ℕ → K) : ∀ (l : List ℕ) (a : K),
    l.foldl (fun acc c ↦ acc * f c) a = a * l.foldl (fun acc c ↦ acc * f c) 1
  | [], a => by simp
  | c :: l, a => by
    rw [List.foldl_cons, List.foldl_cons, foldl_mulK f l (a * f c), foldl_mulK f l (1 * f c)]
    ring

theorem foldl_mulK_ne (f : ℕ → K) : ∀ (l : List ℕ), (∀ c ∈ l, f c ≠ 0) → l.foldl (fun acc c ↦ acc * f c) 1 ≠ 0
  | [], _ => one_ne_zero
  | c :: l, h => by
    rw [List.foldl_cons, foldl_mulK, one_mul]
    exact mul_ne_zero (h c (by simp)) (foldl_mulK_ne f l (fun c' hc' ↦ h c' (by simp [hc'])))

/-- **The inverse column times the counters is `1`** on every row. -/
theorem inv_row {trace : Trace} {program : Spec.KeccakVm.Program} {publicInput : Spec.Bytes}
    (hF : TraceFacts trace program publicInput) {t : ℕ} (ht : t < Spec.KeccakVm.nTables) {i : ℕ}
    (hi : i < 2 ^ trace.shape.heights.getD t 0) :
    (Spec.KeccakVm.tables.getD t default).countColumns.foldl (fun acc c ↦ acc * ((trace.tables.getD t #[]).getD c #[]).getD i 0)
      ((invValsOf trace t).getD i 0) = 1 := by
  unfold invValsOf
  rw [Base.Novel.getD_ofFn _ hi, foldl_mulK]
  apply inv_mul_cancel₀
  exact foldl_mulK_ne _ _ fun c hc ↦ hF.counters_ne t ht i hi c hc

/-- **`JUMP`'s constraints** on every row, in `K`. -/
theorem jump_row {trace : Trace} {program : Spec.KeccakVm.Program} {publicInput : Spec.Bytes}
    (hF : TraceFacts trace program publicInput) {i : ℕ}
    (hi : i < 2 ^ trace.shape.heights.getD Spec.KeccakVm.opJump 0) :
    let index := Spec.KeccakVm.colIndex Spec.KeccakVm.jumpColumns
    let cell := fun c ↦ ((trace.tables.getD Spec.KeccakVm.opJump #[]).getD c #[]).getD i 0
    cell (index "b") + cell (index "v_cond") * cell (index "w") = 0 ∧
      cell (index "v_cond") * (cell (index "b") + 1) = 0 := by
  intro index cell
  have h := hF.jump i hi
  have hw : (Spec.KeccakVm.tables.getD Spec.KeccakVm.opJump default).width = Spec.KeccakVm.jumpColumns.length := rfl
  have hrow : ∀ c < Spec.KeccakVm.jumpColumns.length,
      ((List.range (Spec.KeccakVm.tables.getD Spec.KeccakVm.opJump default).width).map
        (rowValues trace Spec.KeccakVm.opJump i)).getD c 0 = ofK (cell c) := by
    intro c hc
    rw [hw, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]
    rfl
  have hc : (Spec.KeccakVm.tables.getD Spec.KeccakVm.opJump default).constraints
      ((List.range (Spec.KeccakVm.tables.getD Spec.KeccakVm.opJump default).width).map
        (rowValues trace Spec.KeccakVm.opJump i)) =
      Spec.KeccakVm.jumpConstraints ((List.range (Spec.KeccakVm.tables.getD Spec.KeccakVm.opJump default).width).map
        (rowValues trace Spec.KeccakVm.opJump i)) := rfl
  rw [hc] at h
  unfold Spec.KeccakVm.jumpConstraints at h
  dsimp only at h
  rw [hrow _ jump_idx.1, hrow _ jump_idx.2.1, hrow _ jump_idx.2.2] at h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [← ofK_mul', ← FlockSound.Uni.tx_ofK_add, ← ofK_zero'] at h1
  rw [← ofK_one', ← FlockSound.Uni.tx_ofK_add, ← ofK_mul', ← ofK_zero'] at h2
  exact ⟨ofK_injective h1, ofK_injective h2⟩

/-- **The lane copies** on every row: each lane is its `q_flock` word plus its offset. -/
theorem copy_row {trace : Trace} {program : Spec.KeccakVm.Program} {publicInput : Spec.Bytes}
    (hF : TraceFacts trace program publicInput) {gamma p : E} {table : Spec.KeccakVm.Table}
    (hcols : table.columns = Spec.KeccakVm.sha3Columns) {i : ℕ}
    (hi : i < 2 ^ trace.shape.heights.getD Spec.KeccakVm.opSha3 0) {x : E × ℕ × ℕ × UInt64}
    (hx : x ∈ (partOf trace.shape gamma table p).copies) :
    x.2.1 < Spec.KeccakVm.sha3Columns.length ∧
      ((trace.tables.getD Spec.KeccakVm.opSha3 #[]).getD x.2.1 #[]).getD i 0 =
        (qflockOf trace).getD ((i <<< Spec.Pi1.qflockRowBits) ||| x.2.2.1) 0 + K.ofLane x.2.2.2 := by
  obtain ⟨name, hmem, hslot, hoff⟩ := partOf_copies_mem hx
  rw [hcols] at hmem
  obtain ⟨-, hlt, hname⟩ := List.mem_zipIdx hmem
  simp only [Nat.zero_add, Nat.sub_zero] at hlt hname
  have hgetD : Spec.KeccakVm.sha3Columns.getD x.2.1 "" = name := by
    rw [List.getD_eq_getElem _ _ hlt, hname]
  refine ⟨hlt, ?_⟩
  have := hF.copies i hi x.2.1 hlt x.2.2.1 (by rw [hgetD]; exact hslot)
  rw [hgetD, ← hoff] at this
  exact this

theorem table_columns_of {table : Spec.KeccakVm.Table} (ht : table ∈ Spec.KeccakVm.tables) (t : ℕ)
    (hop : table.opcode = t) : table = Spec.KeccakVm.tables.getD t default := by
  rw [← hop, tables_getD ht]

theorem pow_pred_eq (r : ℕ) : r * 2 ^ (r - 1) = r * (2 ^ r / 2) := by
  rcases r with _ | r
  · rfl
  · rw [Nat.add_sub_cancel, pow_succ, Nat.mul_div_cancel _ (by norm_num)]

/-- **A table's part fits the field's `2^32`**: its count plus its `2^r` rows, at a height of at most `24`. -/
theorem partOf_count_add_pow_le (shape : Spec.Pi1.Shape) (gamma p : E) {table : Spec.KeccakVm.Table}
    (ht : table ∈ Spec.KeccakVm.tables) (hsm : shape.heights.getD table.opcode 0 ≤ 24) :
    (partOf shape gamma table p).count + 2 ^ (partOf shape gamma table p).r ≤ 2 ^ 32 := by
  have hpr : (partOf shape gamma table p).r = shape.heights.getD table.opcode 0 := partOf_r _ _ _ _
  obtain ⟨-, -, -, hU⟩ := partOf_count shape gamma p table
  rw [← hpr] at hU hsm
  have hn : 2 ^ (partOf shape gamma table p).r ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) hsm
  have h1 : (2 ^ (partOf shape gamma table p).r - 1) * (1 + table.countColumns.length) ≤
      2 ^ (partOf shape gamma table p).r * 87 :=
    Nat.mul_le_mul (Nat.sub_le _ _) (by have := countColumns_len ht; omega)
  have h2 : (partOf shape gamma table p).r * (2 ^ (partOf shape gamma table p).r / 2) ≤
      24 * 2 ^ (partOf shape gamma table p).r :=
    Nat.mul_le_mul hsm (Nat.div_le_self _ _)
  omega

/-- **The columns a table's part uses are the trace table's**: its counters, and `JUMP`'s `b, v_cond, w`. -/
theorem usedCols_lt {trace : Trace} {program : Spec.KeccakVm.Program} {publicInput : Spec.Bytes}
    (hF : TraceFacts trace program publicInput) (gamma p : E) {table : Spec.KeccakVm.Table}
    (ht : table ∈ Spec.KeccakVm.tables) :
    ∀ c ∈ usedCols (partOf trace.shape gamma table p), c < (trace.tables.getD table.opcode #[]).size := by
  have hwidth := hF.table_width _ (opcode_lt ht)
  rw [tables_getD ht] at hwidth
  intro c hc
  unfold usedCols at hc
  rw [partOf_t, tables_getD ht, List.mem_append] at hc
  rcases hc with hc | hc
  · rw [hwidth]; exact countColumns_lt table c hc
  · split_ifs at hc with hjs
    · obtain ⟨⟨g1, g2⟩, hj⟩ := Option.isSome_iff_exists.mp hjs
      have hjt := table_columns_of ht _ (partOf_jump_some hj)
      have hw : table.width = Spec.KeccakVm.jumpColumns.length := by rw [hjt]; rfl
      have hc' : table.columns = Spec.KeccakVm.jumpColumns := by rw [hjt]; rfl
      rw [hwidth, hw]
      rw [hc'] at hc
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl | rfl
      exacts [jump_idx.2.1, jump_idx.2.2, jump_idx.1]
    · simp at hc

/-- **`JUMP`'s rows hold** in a part with `JUMP`'s identities: `b + v_cond · w = 0`, `v_cond · (b + 1) = 0`. -/
theorem part_jump_rows {trace : Trace} {program : Spec.KeccakVm.Program} {publicInput : Spec.Bytes}
    (hF : TraceFacts trace program publicInput) (gamma p : E) {table : Spec.KeccakVm.Table} :
    ∀ g1 g2, (partOf trace.shape gamma table p).jump = some (g1, g2) →
      ∀ i < 2 ^ (partOf trace.shape gamma table p).r,
      let index := Spec.KeccakVm.colIndex (Spec.KeccakVm.tables.getD (partOf trace.shape gamma table p).t default).columns
      let cell := fun c ↦ ((trace.tables.getD table.opcode #[]).getD c #[]).getD i 0
      cell (index "b") + cell (index "v_cond") * cell (index "w") = 0 ∧
        cell (index "v_cond") * (cell (index "b") + 1) = 0 := by
  intro g1 g2 hj i hi
  have hop := partOf_jump_some hj
  rw [partOf_t, hop]
  rw [partOf_r, hop] at hi
  exact jump_row hF hi

/-- **The inverse column inverts the counters** on every row of a table's part. -/
theorem part_inv_rows {trace : Trace} {program : Spec.KeccakVm.Program} {publicInput : Spec.Bytes}
    (hF : TraceFacts trace program publicInput) (gamma p : E) {table : Spec.KeccakVm.Table}
    (ht : table ∈ Spec.KeccakVm.tables) :
    ∀ i < 2 ^ (partOf trace.shape gamma table p).r,
      (Spec.KeccakVm.tables.getD (partOf trace.shape gamma table p).t default).countColumns.foldl
        (fun acc c ↦ acc * ((trace.tables.getD table.opcode #[]).getD c #[]).getD i 0)
        ((invValsOf trace table.opcode).getD i 0) = 1 := by
  intro i hi
  rw [partOf_t]
  rw [partOf_r] at hi
  exact inv_row hF (opcode_lt ht) hi

/-- **A table's part of `Q_W` at `c2Of`'s arguments is exact and fits**: `numPart` is `Q · w_r`, the quotient's
coefficients `Q`'s. -/
theorem honest_part_exact {trace : Trace} {program : Spec.KeccakVm.Program} {publicInput : Spec.Bytes}
    (hF : TraceFacts trace program publicInput)
    (hok : coordOK (trace.shape.heights.getD Spec.KeccakVm.opSha3 0) = true)
    (hsmall : ∀ t < Spec.KeccakVm.nTables, trace.shape.heights.getD t 0 ≤ 24) (gamma p : E)
    {table : Spec.KeccakVm.Table} (ht : table ∈ Spec.KeccakVm.tables) :
    ∃ q : ℕ → E, (∀ a, (partOf trace.shape gamma table p).count ≤ a → q a = 0) ∧
      numPart (colsOfT trace) (invOfT trace) (qflockOf trace) (partOf trace.shape gamma table p) =
        nov 0 Spec.Membership.basisSize q * digitPoly (trace.shape.heights.getD table.opcode 0) ∧
      (constraintPartQuotient (partOf trace.shape gamma table p) (colsOfT trace table.opcode)
        (invOfT trace table.opcode) (qflockOf trace)).novel =
          Array.ofFn (n := T (prefixSizes (partOf trace.shape gamma table p).count
            ((partOf trace.shape gamma table p).r - 2))) (fun a ↦ q a.val) ∧
      (constraintPartQuotient (partOf trace.shape gamma table p) (colsOfT trace table.opcode)
        (invOfT trace table.opcode) (qflockOf trace)).holds = true ∧
      (constraintPartQuotient (partOf trace.shape gamma table p) (colsOfT trace table.opcode)
        (invOfT trace table.opcode) (qflockOf trace)).fits = true := by
  have hpt : (partOf trace.shape gamma table p).t = table.opcode := partOf_t _ _ _ _
  have hpr : (partOf trace.shape gamma table p).r = trace.shape.heights.getD table.opcode 0 := partOf_r _ _ _ _
  have hsm := hsmall _ (opcode_lt ht)
  have hc := partOf_count_add_pow_le trace.shape gamma p ht hsm
  obtain ⟨hC, hJ, hS, -⟩ := partOf_count trace.shape gamma p table
  rw [← hpr] at hC hJ hS hsm ⊢
  have hcols : colsOfT trace table.opcode =
      (trace.tables.getD table.opcode #[]).map (novelK (partOf trace.shape gamma table p).r) := by rw [hpr]; rfl
  have hinvT : invOfT trace table.opcode =
      novelK (partOf trace.shape gamma table p).r (invValsOf trace table.opcode) := by rw [hpr]; rfl
  have hr : (partOf trace.shape gamma table p).r ≤ 32 := by omega
  have hdegC : (2 ^ (partOf trace.shape gamma table p).r - 1) *
      (1 + (Spec.KeccakVm.tables.getD (partOf trace.shape gamma table p).t default).countColumns.length) <
        (partOf trace.shape gamma table p).count + 2 ^ (partOf trace.shape gamma table p).r := by
    rw [hpt, tables_getD ht]; exact hC
  unfold numPart
  rw [hpt, hcols, hinvT]
  by_cases hs : table.opcode = Spec.KeccakVm.opSha3
  · -- `SHA3`: its copies of Flock's columns.
    rw [ite_eq_left hs]
    have hsc : table.columns = Spec.KeccakVm.sha3Columns := by
      rw [table_columns_of ht _ hs]; rfl
    have hz : (trace.tables.getD table.opcode #[]).size = Spec.KeccakVm.sha3Columns.length := by
      rw [hF.table_width _ (opcode_lt ht), tables_getD ht]; unfold Spec.KeccakVm.Table.width; rw [hsc]
    exact constraintPartSha3_exact _ _ _ _ (partOf_copies_ne hs hsc) (by rw [hpr, hs]; exact hok) hr hc
      (usedCols_lt hF gamma p ht) (fun x hx ↦ by rw [hz]; exact (copy_row hF hsc (i := 0) (by positivity) hx).1)
      hdegC hJ (by rw [pow_pred_eq]; exact hS (partOf_copies_ne hs hsc)) (part_jump_rows hF gamma p)
      (part_inv_rows hF gamma p ht)
      (fun i hi x hx ↦ by
        rw [hs]
        rw [hpr, hs] at hi
        exact (copy_row hF hsc hi hx).2)
  · -- Every other table: no copies.
    rw [ite_eq_right hs]
    exact constraintPart_exact _ _ _ _ (partOf_copies_nil hs) hr hc (usedCols_lt hF gamma p ht) hdegC hJ
      (part_jump_rows hF gamma p) (part_inv_rows hF gamma p ht)

/-! ## The counts -/

theorem count_le_T {count r : ℕ} (hr : r ≤ 32) (hc : count + 2 ^ r ≤ 2 ^ 32) :
    count ≤ T (prefixSizes count (r - 2)) := by
  have hu1 := count_le_units count (r - 2)
  have hu2 := units_le count (r - 2)
  have hpow : 2 ^ (r - 2) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hu : units count (r - 2) < 2 ^ 64 := by
    have : 1 ≤ 2 ^ (r - 2) := Nat.one_le_two_pow
    have : units count (r - 2) ≤ units count (r - 2) * 2 ^ (r - 2) := Nat.le_mul_of_pos_right _ (by omega)
    have : (2 : ℕ) ^ 32 < 2 ^ 64 := by norm_num
    have : max count 1 ≤ count + 1 := by omega
    omega
  rw [T_prefixSizes hu]; exact hu1

theorem getD_of_ofFn {Tv count : ℕ} {q : ℕ → E} (hq : ∀ a, count ≤ a → q a = 0) (hcT : count ≤ Tv) (a : ℕ) :
    (Array.ofFn (n := Tv) fun x ↦ q x.val).getD a 0 = q a := by
  by_cases ha : a < Tv
  · rw [Base.Novel.getD_ofFn _ ha]
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simp; omega), Option.getD_none, hq a (by omega)]

/-- **A part's quotient's coefficients** at `c2Of`'s arguments (zero past them). -/
noncomputable def quoOfT (trace : Trace) (part : ConstraintPart) (a : ℕ) : E :=
  (constraintPartQuotient part (colsOfT trace part.t) (invOfT trace part.t) (qflockOf trace)).novel.getD a 0

/-- The table's term of `constraintCount`. -/
def countTerm (shape : Spec.Pi1.Shape) (t : Spec.KeccakVm.Table) : ℕ :=
  let r := shape.heights.getD t.opcode 0
  let n := 2 ^ r
  let most := Spec.Pi1.degree ((n - 1) * (1 + t.countColumns.length)) n
  let most := if t.opcode = Spec.KeccakVm.opJump then max most (Spec.Pi1.degree n 2) else most
  if t.opcode = Spec.KeccakVm.opSha3 then max most (Spec.Pi1.degree (r * (n / 2)) n) else most

theorem partOf_count_eq {shape : Spec.Pi1.Shape} {gamma p : E} {table : Spec.KeccakVm.Table}
    (ht : table ∈ Spec.KeccakVm.tables) : (partOf shape gamma table p).count = countTerm shape table + 1 := by
  by_cases hs : table.opcode = Spec.KeccakVm.opSha3
  · have hsc : table.columns = Spec.KeccakVm.sha3Columns := by rw [table_columns_of ht _ hs]; rfl
    have hne := partOf_copies_ne (shape := shape) (gamma := gamma) (p := p) hs hsc
    unfold partOf countTerm at *
    have hj : table.opcode ≠ Spec.KeccakVm.opJump := by rw [hs]; decide
    simp only [hs, sha3_ne_jump, ↓reduceIte] at hne ⊢
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right (by simpa using hne)]
  · unfold partOf countTerm
    by_cases hj : table.opcode = Spec.KeccakVm.opJump
    · simp only [hj, jump_ne_sha3, ↓reduceIte, Option.isSome_some, List.isEmpty_nil]
    · simp only [hj, hs, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, List.isEmpty_nil]

theorem constraintCount_step (shape : Spec.Pi1.Shape) (acc : ℕ) (t : Spec.KeccakVm.Table) :
    (let r := shape.heights.getD t.opcode 0
     let n := 2 ^ r
     let most := if t.opcode = Spec.KeccakVm.opJump then max acc (Spec.Pi1.degree n 2) else acc
     let most := max most (Spec.Pi1.degree ((n - 1) * (1 + t.countColumns.length)) n)
     if t.opcode = Spec.KeccakVm.opSha3 then max most (Spec.Pi1.degree (r * (n / 2)) n) else most) =
      max acc (countTerm shape t) := by
  unfold countTerm
  by_cases hj : t.opcode = Spec.KeccakVm.opJump
  · simp only [hj, jump_ne_sha3, ↓reduceIte]; omega
  · by_cases hs : t.opcode = Spec.KeccakVm.opSha3
    · simp only [hs, sha3_ne_jump, ↓reduceIte]; omega
    · simp only [hj, hs, ↓reduceIte]

theorem foldl_countTerm (shape : Spec.Pi1.Shape) : ∀ (l : List Spec.KeccakVm.Table) (acc : ℕ),
    acc ≤ l.foldl (fun acc t ↦ max acc (countTerm shape t)) acc ∧
      ∀ t ∈ l, countTerm shape t ≤ l.foldl (fun acc t ↦ max acc (countTerm shape t)) acc
  | [], acc => ⟨le_rfl, fun t ht ↦ by simp at ht⟩
  | t :: l, acc => by
    obtain ⟨h1, h2⟩ := foldl_countTerm shape l (max acc (countTerm shape t))
    rw [List.foldl_cons]
    refine ⟨(le_max_left _ _).trans h1, fun t' ht' ↦ ?_⟩
    rcases List.mem_cons.mp ht' with rfl | h
    · exact (le_max_right _ _).trans h1
    · exact h2 t' h

/-- **A table's part's count is at most `Q_W`'s.** -/
theorem partOf_count_le {shape : Spec.Pi1.Shape} {gamma p : E} {table : Spec.KeccakVm.Table}
    (ht : table ∈ Spec.KeccakVm.tables) : (partOf shape gamma table p).count ≤ Spec.Pi1.constraintCount shape := by
  rw [partOf_count_eq ht]
  unfold Spec.Pi1.constraintCount
  simp only [constraintCount_step]
  have := (foldl_countTerm shape Spec.KeccakVm.tables 0).2 table ht
  omega

theorem public_count_le (shape : Spec.Pi1.Shape) : 2 ^ shape.logMemory - 2 ≤ Spec.Pi1.constraintCount shape := by
  unfold Spec.Pi1.constraintCount Spec.Pi1.degree
  dsimp only
  omega

/-! ## `Q_W` -/

theorem mem_partsFrom {shape : Spec.Pi1.Shape} {gamma : E} : ∀ (l : List Spec.KeccakVm.Table) (p : E)
    (part : ConstraintPart), part ∈ AtT.partsFrom shape gamma l p →
      ∃ table ∈ l, ∃ p', part = partOf shape gamma table p'
  | [], _, _, h => by simp [AtT.partsFrom] at h
  | t :: l, p, part, h => by
    unfold AtT.partsFrom at h
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨t, by simp, p, rfl⟩
    · obtain ⟨table, hm, p', hp⟩ := mem_partsFrom l _ part h'
      exact ⟨table, List.mem_cons_of_mem _ hm, p', hp⟩

theorem mem_constraintParts {shape : Spec.Pi1.Shape} {gamma : E} {part : ConstraintPart}
    (h : part ∈ (constraintParts shape gamma).1) : ∃ table ∈ Spec.KeccakVm.tables, ∃ p', part = partOf shape gamma table p' := by
  rw [AtT.constraintParts_eq] at h
  exact mem_partsFrom _ _ part h

/-- A quotient that holds and fits has no coefficient from its count on. -/
theorem getD_zero_of_fits {q : Quot} (hh : q.holds = true) (hf : q.fits = true) {i : ℕ} (hi : q.count ≤ i) :
    q.novel.getD i 0 = 0 := by
  unfold Quot.fits at hf
  rw [hh] at hf
  simp only [↓reduceIte, List.all_eq_true, List.mem_range', beq_iff_eq] at hf
  by_cases hs : i < q.novel.size
  · exact hf i ⟨i - q.count, by omega, by omega⟩
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl

theorem foldl_add_sum {α : Type} (f : α → E) : ∀ (l : List α) (a : E),
    l.foldl (fun acc x ↦ acc + f x) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by rw [List.foldl_cons, foldl_add_sum f l, List.map_cons, List.sum_cons]; ring

/-- **A table's part at `c2Of`'s arguments**, with the quotient's own coefficients (`quoOfT`). -/
theorem honest_part_quo {trace : Trace} {program : Spec.KeccakVm.Program} {publicInput : Spec.Bytes}
    (hF : TraceFacts trace program publicInput)
    (hok : coordOK (trace.shape.heights.getD Spec.KeccakVm.opSha3 0) = true)
    (hsmall : ∀ t < Spec.KeccakVm.nTables, trace.shape.heights.getD t 0 ≤ 24) (gamma p : E)
    {table : Spec.KeccakVm.Table} (ht : table ∈ Spec.KeccakVm.tables) :
    numPart (colsOfT trace) (invOfT trace) (qflockOf trace) (partOf trace.shape gamma table p) =
        nov 0 Spec.Membership.basisSize (quoOfT trace (partOf trace.shape gamma table p)) *
          digitPoly (trace.shape.heights.getD table.opcode 0) ∧
      (constraintPartQuotient (partOf trace.shape gamma table p) (colsOfT trace table.opcode)
        (invOfT trace table.opcode) (qflockOf trace)).holds = true ∧
      (constraintPartQuotient (partOf trace.shape gamma table p) (colsOfT trace table.opcode)
        (invOfT trace table.opcode) (qflockOf trace)).fits = true := by
  obtain ⟨q, hq, hnum, hnov, hh, hf⟩ := honest_part_exact hF hok hsmall gamma p ht
  refine ⟨?_, hh, hf⟩
  rw [hnum]
  have hpr : (partOf trace.shape gamma table p).r = trace.shape.heights.getD table.opcode 0 := partOf_r _ _ _ _
  have hsm := hsmall _ (opcode_lt ht)
  obtain ⟨-, -, -, hU⟩ := partOf_count trace.shape gamma p table
  have hc : (partOf trace.shape gamma table p).count + 2 ^ (partOf trace.shape gamma table p).r ≤ 2 ^ 32 := by
    rw [hpr]
    have hn : 2 ^ trace.shape.heights.getD table.opcode 0 ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) hsm
    have h1 : (2 ^ trace.shape.heights.getD table.opcode 0 - 1) * (1 + table.countColumns.length) ≤
        2 ^ trace.shape.heights.getD table.opcode 0 * 87 :=
      Nat.mul_le_mul (Nat.sub_le _ _) (by have := countColumns_len ht; omega)
    have h2 : trace.shape.heights.getD table.opcode 0 * (2 ^ trace.shape.heights.getD table.opcode 0 / 2) ≤
        24 * 2 ^ trace.shape.heights.getD table.opcode 0 :=
      Nat.mul_le_mul hsm (Nat.div_le_self _ _)
    omega
  have hcT := count_le_T (by rw [hpr]; omega) hc
  have hn : nov 0 Spec.Membership.basisSize q =
      nov 0 Spec.Membership.basisSize (quoOfT trace (partOf trace.shape gamma table p)) :=
    Base.Novel.nov_congr 0 _ fun a _ ↦ by
      unfold quoOfT
      rw [partOf_t, hnov, getD_of_ofFn hq hcT]
  rw [hn]

/-- **`Q_W` at `c2Of`'s arguments is exact and fits**: each table's numerator is its quotient times `w_r`
(`quoOfT`), the public part's numerator its quotient times `w_1`, and `Q_W`, the sum of the parts, holds, fits
`constraintCount`, its coefficients the parts' sums. -/
theorem constraint_exact {trace : Trace} {program : Spec.KeccakVm.Program} {publicInput : Spec.Bytes}
    (hF : TraceFacts trace program publicInput)
    (hok : coordOK (trace.shape.heights.getD Spec.KeccakVm.opSha3 0) = true)
    (hsmall : ∀ t < Spec.KeccakVm.nTables, trace.shape.heights.getD t 0 ≤ 24)
    (hlm30 : trace.shape.logMemory ≤ 30) (gamma : E) :
    let lm := trace.shape.logMemory
    let memory := (List.range 4).map fun k ↦ novelK lm (trace.memory.getD k #[])
    let words := (List.range 4).map fun k ↦ Spec.Pi1.beWord ((trace.publicInput.drop (8 * k)).take 8)
    let lines := [(K.ofLane (words.getD 0 0), K.ofLane (words.getD 2 0)),
      (K.ofLane (words.getD 1 0), K.ofLane (words.getD 3 0)), (0, 0)]
    let publicPart := publicQuotient lm (memory.take 3) (constraintParts trace.shape gamma).2 lines
    let qp := fun a ↦ publicPart.novel.getD a 0
    let tableParts := (constraintParts trace.shape gamma).1.map fun part ↦
      constraintPartQuotient part (colsOfT trace part.t) (invOfT trace part.t) (qflockOf trace)
    (∀ table ∈ Spec.KeccakVm.tables, ∀ p,
      numPart (colsOfT trace) (invOfT trace) (qflockOf trace) (partOf trace.shape gamma table p) =
        nov 0 Spec.Membership.basisSize (quoOfT trace (partOf trace.shape gamma table p)) *
          digitPoly (trace.shape.heights.getD table.opcode 0)) ∧
      pubNum lm (memory.take 3) (constraintParts trace.shape gamma).2 lines =
        nov 0 Spec.Membership.basisSize qp * digitPoly 1 ∧
      (sumParts (tableParts ++ [publicPart]) (Spec.Pi1.constraintCount trace.shape)).holds = true ∧
      (sumParts (tableParts ++ [publicPart]) (Spec.Pi1.constraintCount trace.shape)).fits = true ∧
      ∀ a, (sumParts (tableParts ++ [publicPart]) (Spec.Pi1.constraintCount trace.shape)).novel.getD a 0 =
        ((constraintParts trace.shape gamma).1.map fun part ↦ quoOfT trace part a).sum + qp a := by
  intro lm memory words lines publicPart qp tableParts
  obtain ⟨q0, hq0, hnum0, hnov0, hh0, hf0⟩ := publicQuotient_honest hF hlm30 (constraintParts trace.shape gamma).2
  have hpq : ∀ a, qp a = q0 a := by
    intro a
    have hv := hF.valid
    have hcT : 2 ^ lm - 2 ≤ T (prefixSizes (2 ^ lm - 2) (lm - 2)) := count_le_T (by omega) (by
      have : 2 ^ lm ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hlm30
      have : (2 : ℕ) ^ 30 + 2 ^ 30 ≤ 2 ^ 32 := by norm_num
      omega)
    show (publicQuotient lm (memory.take 3) (constraintParts trace.shape gamma).2 lines).novel.getD a 0 = q0 a
    rw [hnov0, getD_of_ofFn hq0 hcT]
  -- The parts' facts.
  have hpart : ∀ part ∈ (constraintParts trace.shape gamma).1,
      (constraintPartQuotient part (colsOfT trace part.t) (invOfT trace part.t) (qflockOf trace)).holds = true ∧
      (constraintPartQuotient part (colsOfT trace part.t) (invOfT trace part.t) (qflockOf trace)).fits = true ∧
      part.count ≤ Spec.Pi1.constraintCount trace.shape := by
    intro part hp
    obtain ⟨table, ht, p', rfl⟩ := mem_constraintParts hp
    obtain ⟨-, hh, hf⟩ := honest_part_quo hF hok hsmall gamma p' ht
    rw [partOf_t]
    exact ⟨hh, hf, partOf_count_le ht⟩
  refine ⟨fun table ht p ↦ (honest_part_quo hF hok hsmall gamma p ht).1, ?_, ?_⟩
  · have hn : nov 0 Spec.Membership.basisSize q0 = nov 0 Spec.Membership.basisSize qp :=
      Base.Novel.nov_congr 0 _ fun a _ ↦ (hpq a).symm
    rw [hnum0, hn]
  · have hok' := sumParts_ok (tableParts ++ [publicPart]) (Spec.Pi1.constraintCount trace.shape) (fun q hq ↦ by
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨part, hp, rfl⟩ := List.mem_map.mp hq
        obtain ⟨hh, hf, hle⟩ := hpart part hp
        exact ⟨hh, fun i hi ↦ getD_zero_of_fits hh hf (le_trans hle hi)⟩
      · rw [List.mem_singleton] at hq
        subst hq
        exact ⟨hh0, fun i hi ↦ getD_zero_of_fits hh0 hf0 (le_trans (public_count_le trace.shape) hi)⟩)
    refine ⟨hok'.1, hok'.2, fun a ↦ ?_⟩
    rw [sumParts_getD, List.foldl_append, foldl_add_sum, foldl_add_sum, zero_add, List.map_singleton,
      List.sum_singleton, List.map_map]
    rfl

/-! ## `c2Of`'s arrays -/

/-- `c2Of`'s `tableNovel` at table `t` is `colsOfT`. -/
theorem tableNovel_getD (trace : Trace) {t : ℕ} (ht : t < Spec.KeccakVm.nTables) :
    ((Array.range Spec.KeccakVm.nTables).map fun t ↦
      (trace.tables.getD t #[]).map (novelK (trace.shape.heights.getD t 0))).getD t #[] = colsOfT trace t := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, ite_eq_left ht]
  rfl

/-- `c2Of`'s `inverses` at table `t` is `invOfT`. -/
theorem inverses_getD (trace : Trace) {t : ℕ} (ht : t < Spec.KeccakVm.nTables) :
    ((Array.range Spec.KeccakVm.nTables).map fun t ↦
      let r := trace.shape.heights.getD t 0
      let counters := (Spec.KeccakVm.tables.getD t default).countColumns
      novelK r (Array.ofFn (n := 2 ^ r) fun i ↦ (counters.foldl (fun acc c ↦ acc * trace.cell t c i.val) 1)⁻¹)).getD
        t #[] = invOfT trace t := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, ite_eq_left ht]
  rfl

/-- Every part's table is one of the six. -/
theorem constraintParts_t_lt {shape : Spec.Pi1.Shape} {gamma : E} {part : ConstraintPart}
    (h : part ∈ (constraintParts shape gamma).1) : part.t < Spec.KeccakVm.nTables := by
  obtain ⟨table, ht, p', rfl⟩ := mem_constraintParts h
  rw [partOf_t]
  exact opcode_lt ht

/-- **The deployed shapes meet `constraint_exact`'s bounds**: `SHA3`'s height (15 at 128 signatures, 11 at 8)
passes the coordinate check, every table's height is at most 24, the memory's log size at most 30. -/
theorem deployed_shape_facts {shape : Spec.Pi1.Shape} (hs : shape ∈ Security.Pi1.shapes) :
    coordOK (shape.heights.getD Spec.KeccakVm.opSha3 0) = true ∧
      (∀ t < Spec.KeccakVm.nTables, shape.heights.getD t 0 ≤ 24) ∧ shape.logMemory ≤ 30 := by
  simp only [Security.Pi1.shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · have h : Spec.Pi1.Data.reference.heights.getD Spec.KeccakVm.opSha3 0 = 15 := by decide
    exact ⟨by rw [h]; exact coordOK_15, by decide, by decide⟩
  · have h : Spec.Pi1.Data.bench8.heights.getD Spec.KeccakVm.opSha3 0 = 11 := by decide
    exact ⟨by rw [h]; exact coordOK_11, by decide, by decide⟩

/-- **`constraint_exact` at a deployed shape**: the trace's facts and its shape's sizes and heights those of a shape
of `Security.Pi1.shapes` (`traceOf_shape`) are all it takes. -/
theorem constraint_exact_deployed {trace : Trace} {program : Spec.KeccakVm.Program} {publicInput : Spec.Bytes}
    {shape : Spec.Pi1.Shape} (hF : TraceFacts trace program publicInput) (hs : shape ∈ Security.Pi1.shapes)
    (hh : trace.shape.heights = shape.heights) (hlm : trace.shape.logMemory = shape.logMemory) (gamma : E) :
    let lm := trace.shape.logMemory
    let memory := (List.range 4).map fun k ↦ novelK lm (trace.memory.getD k #[])
    let words := (List.range 4).map fun k ↦ Spec.Pi1.beWord ((trace.publicInput.drop (8 * k)).take 8)
    let lines := [(K.ofLane (words.getD 0 0), K.ofLane (words.getD 2 0)),
      (K.ofLane (words.getD 1 0), K.ofLane (words.getD 3 0)), (0, 0)]
    let publicPart := publicQuotient lm (memory.take 3) (constraintParts trace.shape gamma).2 lines
    let qp := fun a ↦ publicPart.novel.getD a 0
    let tableParts := (constraintParts trace.shape gamma).1.map fun part ↦
      constraintPartQuotient part (colsOfT trace part.t) (invOfT trace part.t) (qflockOf trace)
    (∀ table ∈ Spec.KeccakVm.tables, ∀ p,
      numPart (colsOfT trace) (invOfT trace) (qflockOf trace) (partOf trace.shape gamma table p) =
        nov 0 Spec.Membership.basisSize (quoOfT trace (partOf trace.shape gamma table p)) *
          digitPoly (trace.shape.heights.getD table.opcode 0)) ∧
      pubNum lm (memory.take 3) (constraintParts trace.shape gamma).2 lines =
        nov 0 Spec.Membership.basisSize qp * digitPoly 1 ∧
      (sumParts (tableParts ++ [publicPart]) (Spec.Pi1.constraintCount trace.shape)).holds = true ∧
      (sumParts (tableParts ++ [publicPart]) (Spec.Pi1.constraintCount trace.shape)).fits = true ∧
      ∀ a, (sumParts (tableParts ++ [publicPart]) (Spec.Pi1.constraintCount trace.shape)).novel.getD a 0 =
        ((constraintParts trace.shape gamma).1.map fun part ↦ quoOfT trace part a).sum + qp a := by
  obtain ⟨hok, hsmall, h30⟩ := deployed_shape_facts hs
  exact constraint_exact hF (by rw [hh]; exact hok) (by rw [hh]; exact hsmall) (by rw [hlm]; exact h30) gamma

end Pi1.Complete.Core.QuotHonest

end

/-- info: 'Pi1.Complete.Core.QuotHonest.honest_part_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.QuotHonest.honest_part_exact

/-- info: 'Pi1.Complete.Core.QuotHonest.honest_part_quo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.QuotHonest.honest_part_quo

/-- info: 'Pi1.Complete.Core.QuotHonest.constraint_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.QuotHonest.constraint_exact

/-- info: 'Pi1.Complete.Core.QuotHonest.partOf_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.QuotHonest.partOf_count_le

/-- info: 'Pi1.Complete.Core.QuotHonest.tableNovel_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.QuotHonest.tableNovel_getD

/-- info: 'Pi1.Complete.Core.QuotHonest.inverses_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.QuotHonest.inverses_getD

/-- info: 'Pi1.Complete.Core.QuotHonest.jump_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.QuotHonest.jump_row

/-- info: 'Pi1.Complete.Core.QuotHonest.inv_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.QuotHonest.inv_row

/-- info: 'Pi1.Complete.Core.QuotHonest.copy_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.QuotHonest.copy_row

/-- info: 'Pi1.Complete.Core.QuotHonest.deployed_shape_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.QuotHonest.deployed_shape_facts

/-- info: 'Pi1.Complete.Core.QuotHonest.constraint_exact_deployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.QuotHonest.constraint_exact_deployed
