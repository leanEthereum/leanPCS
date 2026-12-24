-- New here: the honest trace's facts (`TraceFacts`), but the copies and the bus.
module

public import Pi1.Complete.Core.Trace.Some
public import Pi1.Complete.Core.Trace.Inv
public import Pi1.Complete.Core.Trace.Place
public import Pi1.Complete.Core.Rel.TraceFacts

/-!
# The honest trace's facts

For a choice in scope, `traceOf`'s trace has every fact `Pi1.Complete.Core.TraceFacts` asks but `SHA3`'s copies and
the bus, which are taken here as hypotheses (`Copies`, `BusBalanced`): the sizes, the shape's validity, the nonzero
counters (padding rows included), `JUMP`'s constraints, the public input and the public lines (`traceFacts_of`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace

open LeanVM.Parameters LeanVM.Semantics Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Core

/-- `v ≤ 2 ^ log2Ceil v`. -/
theorem le_two_pow_log2Ceil (v : ℕ) : v ≤ 2 ^ log2Ceil v := by
  unfold log2Ceil
  split_ifs with h
  · simp; omega
  · have := Nat.lt_log2_self (n := v - 1)
    omega

/-- `SHA3`'s copies (`TraceFacts.copies`). -/
def Copies (trace : Trace) : Prop :=
  ∀ i < 2 ^ trace.shape.heights.getD opSha3 0, ∀ c < sha3Columns.length, ∀ slot,
    keccakSlot (sha3Columns.getD c "") = some slot →
      trace.cell opSha3 c i =
        (qflockOf trace).getD ((i <<< qflockRowBits) ||| slot) 0 + K.ofLane (keccakSlotOffset (sha3Columns.getD c ""))

/-- `getD` of an array is `getD` of its list. -/
theorem arr_getD_eq (a : Array K) (c : ℕ) : a.getD c 0 = a.toList.getD c 0 := by
  simp

/-- A placed table's cell: its active row's, or the padding row's. -/
theorem cell_placeTable {t r c i : ℕ} (rows : Array (Array K)) (hc : c < (tables.getD t default).width)
    (hi : i < 2 ^ r) :
    ((placeTable t r rows).getD c #[]).getD i 0 =
      match (rowAt rows.size r).getD i none with
      | some k => (rows.getD k #[]).getD c 0
      | none => paddingValue t c := by
  have hc' : c < (tables[t]?.getD default).width := by rwa [List.getD_eq_getElem?_getD] at hc
  unfold placeTable
  simp [Array.getD_eq_getD_getElem?, hc', hi]
  rfl

theorem paddingValue_counter {t c : ℕ} (h : c ∈ (tables.getD t default).countColumns) : paddingValue t c = 1 := by
  unfold paddingValue; simp only [h, ↓reduceIte]

/-- `JUMP`'s padding row is zero off its counters. -/
theorem jump_padding {c : ℕ} (hc : c ∉ [8, 9, 10, 11]) : paddingValue 4 c = 0 := by
  have h1 : c ∉ (tables.getD 4 default).countColumns := by
    rw [show (4 : ℕ) = ((4 : Fin 6) : ℕ) from rfl, countCols]
    simpa [KeccakVmProofs.Tables.counts] using hc
  unfold paddingValue
  simp only [h1, ↓reduceIte, show ¬ ((4 : ℕ) = opSha3) by decide, false_and]

theorem count_lt_width {t c : ℕ} (h : c ∈ (tables.getD t default).countColumns) :
    c < (tables.getD t default).width := by
  unfold Table.countColumns at h
  exact List.mem_range.mp (List.mem_filter.mp h).1

set_option maxRecDepth 100000 in
theorem jump_shape : (tables.getD opJump default).opcode = opJump ∧
    colIndex jumpColumns "b" = 13 ∧ colIndex jumpColumns "v_cond" = 5 ∧ colIndex jumpColumns "w" = 12 ∧
    (tables.getD opJump default).width = 14 := by
  decide +kernel

section Facts

variable {shape : Spec.Pi1.Shape} {program : Program} {publicInput : Spec.Bytes} {witness : Witness}

variable (sf : TraceState) in
/-- The trace's memory limb columns. -/
theorem memory_getD {k : ℕ} (hk : k < 3) :
    (traceOfState shape program publicInput witness sf).memory.getD k #[] =
      witness.memory.map fun v ↦ (limbs v).getD k 0 := by
  have : k ≠ 3 := by omega
  simp [traceOfState, Array.getD_eq_getD_getElem?, Array.getElem?_push, hk, this]

/-- The trace's memory final counts. -/
theorem memory_getD3 (sf : TraceState) :
    (traceOfState shape program publicInput witness sf).memory.getD 3 #[] =
      sf.memoryReads.map (envOf shape program witness).pow := by
  simp [traceOfState, Array.getD, Array.getElem_push]

variable (sf : TraceState) in
/-- The trace's table `t` is `sf`'s rows of `t`, placed at its height. -/
theorem tables_getD_traceOfState {t : ℕ} (ht : t < nTables) :
    (traceOfState shape program publicInput witness sf).tables.getD t #[] =
      placeTable t (shape.heights.getD t 0) (sf.rows.getD t #[]) := by
  simp [traceOfState, Array.getD, ht]

variable (sf : TraceState) in
/-- **The trace's cells**: an active row's value, or the padding row's. -/
theorem cell_traceOfState {t c i : ℕ} (ht : t < nTables) (hcw : c < (tables.getD t default).width)
    (hi : i < 2 ^ shape.heights.getD t 0) :
    (traceOfState shape program publicInput witness sf).cell t c i =
      match (rowAt (sf.rows.getD t #[]).size (shape.heights.getD t 0)).getD i none with
      | some k => ((sf.rows.getD t #[]).getD k #[]).getD c 0
      | none => paddingValue t c := by
  unfold Trace.cell
  rw [tables_getD_traceOfState sf ht, cell_placeTable _ hcw hi]

variable (sf : TraceState) in
/-- The trace's memory limbs are the witness memory's. -/
theorem memoryCell_traceOfState {k : ℕ} (hk : k < 3) (i : ℕ) :
    (traceOfState shape program publicInput witness sf).memoryCell k i = (limbs (witness.memory.getD i 0)).getD k 0 := by
  unfold Trace.memoryCell
  rw [memory_getD sf hk, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getD_eq_getD_getElem?]
  cases witness.memory[i]? with
  | some v => rfl
  | none => interval_cases k <;> rfl

/-- Every row of a state whose rows are all `RowOk` is `RowOk`, by index. -/
theorem rowOk_getD {sf : TraceState} (hrows : ∀ t, ∀ row ∈ (sf.rows.getD t #[]).toList, RowOk t row.toList)
    (t k : ℕ) (hk : k < (sf.rows.getD t #[]).size) : RowOk t ((sf.rows.getD t #[]).getD k #[]).toList := by
  apply hrows t
  simp only [Array.getD, hk, dite_true]
  exact Array.getElem_mem_toList hk

/-- **The counters are nonzero**, on the active rows (`RowOk`) and on the padding rows (`1`). -/
theorem counters_ne_traceOfState {sf : TraceState}
    (hrows : ∀ t, ∀ row ∈ (sf.rows.getD t #[]).toList, RowOk t row.toList)
    (hle : ∀ t < nTables, (sf.rows.getD t #[]).size ≤ 2 ^ shape.heights.getD t 0) :
    ∀ t < nTables, ∀ i < 2 ^ shape.heights.getD t 0, ∀ c ∈ (tables.getD t default).countColumns,
      (traceOfState shape program publicInput witness sf).cell t c i ≠ 0 := by
  intro t ht i hi c hcc
  rw [cell_traceOfState sf ht (count_lt_width hcc) hi]
  split
  · next k hk =>
    rw [arr_getD_eq]
    exact (rowOk_getD hrows t k (rowAt_lt (hle t ht) hk)).2.1 c hcc
  · rw [paddingValue_counter hcc]; exact one_ne_zero

/-- **`JUMP`'s constraints hold** on every row: an active row's by `RowOk`, the padding row's as zeros. -/
theorem jump_traceOfState {sf : TraceState}
    (hrows : ∀ t, ∀ row ∈ (sf.rows.getD t #[]).toList, RowOk t row.toList)
    (hle : (sf.rows.getD opJump #[]).size ≤ 2 ^ shape.heights.getD opJump 0) :
    ∀ i < 2 ^ shape.heights.getD opJump 0, (tables.getD opJump default).constraints
      ((List.range (tables.getD opJump default).width).map
        (rowValues (traceOfState shape program publicInput witness sf) opJump i)) = [0, 0] := by
  intro i hi
  set T := traceOfState shape program publicInput witness sf
  obtain ⟨hop, hb, hvc, hw, hwid⟩ := jump_shape
  have hjk : ∀ c ∈ [5, 12, 13], c < (tables.getD opJump default).width := by
    intro c hc; rw [hwid]; simp at hc; omega
  have hK : T.cell 4 13 i + T.cell 4 5 i * T.cell 4 12 i = 0 ∧ T.cell 4 5 i * (T.cell 4 13 i + 1) = 0 := by
    simp only [T]
    rw [cell_traceOfState sf (t := 4) (by decide) (hjk 13 (by simp)) hi,
      cell_traceOfState sf (t := 4) (by decide) (hjk 5 (by simp)) hi,
      cell_traceOfState sf (t := 4) (by decide) (hjk 12 (by simp)) hi]
    split
    · next k hk =>
      have := (rowOk_getD hrows 4 k (rowAt_lt hle hk)).2.2 rfl
      rw [arr_getD_eq, arr_getD_eq, arr_getD_eq]
      exact this
    · rw [jump_padding (by decide), jump_padding (by decide), jump_padding (by decide)]; simp
  unfold Table.constraints
  simp only [hop, ↓reduceIte]
  unfold jumpConstraints
  simp only [hb, hvc, hw, hwid]
  have hv : ∀ c < 14, ((List.range 14).map (rowValues T opJump i)).getD c 0 = ofK (T.cell 4 c i) := by
    intro c hc; simp [List.getD_eq_getElem?_getD, hc, rowValues, opJump]
  rw [hv 13 (by decide), hv 5 (by decide), hv 12 (by decide), ← ofK_mul, ← ofK_add, hK.1, ← ofK_one,
    ← ofK_add, ← ofK_mul, hK.2, ofK_zero]

/-- **The honest trace's facts**: for a valid execution fitting a valid shape, given `SHA3`'s copies and the bus,
`traceOf`'s trace satisfies `TraceFacts`. -/
theorem traceFacts_of (hv : KvHolds program publicInput witness) (hfit : Fits shape program witness = true)
    (hval : shape.validate = true) {trace : Trace}
    (htr : traceOf shape program publicInput witness = some trace) (hcopies : Copies trace)
    (hbus : BusBalanced trace program) : TraceFacts trace program publicInput := by
  obtain ⟨sf, hsf, hof, hc, hshape⟩ := traceOf_some hv hfit (length_of_traceOf htr)
  rw [hof, Option.some.injEq] at htr
  subst htr
  have hfit' := hfit
  simp only [Fits, Bool.and_eq_true, beq_iff_eq] at hfit'
  obtain ⟨⟨⟨hlb, hlm⟩, hlen6⟩, -⟩ := hfit'
  obtain ⟨⟨hsize, -⟩, ⟨hmin, -, hmsize, hw0, hw1⟩, -⟩ := hv
  have hp : PowOk (envOf shape program witness) := powOk_of (N := 2 ^ max shape.logMemory shape.logBytecode) rfl
  have hok : StateOk shape.logMemory shape.logBytecode sf :=
    traceRun_ok hp _ _ _ ⟨by simp [startOf], by simp [startOf], by simp [startOf],
      fun t r hr ↦ by simp [startOf, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at hr; split at hr <;>
        simp at hr⟩ hsf
  obtain ⟨hn, hmr, hbr, hrows⟩ := hok
  have hheights : (traceOfState shape program publicInput witness sf).shape.heights = shape.heights := by
    rw [hshape, ← heights_of_fits hfit]; rfl
  -- the rows of table `t` number `2^h` at most
  have hrowsle : ∀ t < nTables, (sf.rows.getD t #[]).size ≤ 2 ^ shape.heights.getD t 0 := by
    intro t ht
    have ht' : t < sf.rows.size := hn ▸ ht
    rw [← heights_of_fits hfit, ← hc, List.map_map, List.getD_eq_getElem _ _ (by simpa using ht')]
    simpa [Array.getD, ht'] using le_two_pow_log2Ceil _
  refine
    { valid := ?_, rows_le := ?_, tables_size := ?_, table_width := ?_, column_size := ?_, memory_size := ?_,
      bytecodeFinal_size := ?_, program_size := ?_, publicInput_eq := rfl,
      counters_ne := hheights ▸ counters_ne_traceOfState hrows hrowsle,
      jump := hheights ▸ jump_traceOfState hrows (hrowsle opJump (by decide)), copies := hcopies,
      publicLines := ?_, publicLine2 := ?_, bus := hbus }
  · -- the shape
    unfold Shape.validate at hval ⊢
    rw [hheights]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval ⊢
    refine ⟨⟨⟨?_, hval.1.1.2⟩, hval.1.2⟩, hval.2⟩
    · simp [hshape, counts, opcodes, nTables]
  · intro t ht
    have : (traceOfState shape program publicInput witness sf).shape.tableRows.getD t 0 =
        (sf.rows.getD t #[]).size := by
      simp [traceOfState, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, hn, ht]
    rw [this, hheights]; exact hrowsle t ht
  · simp [traceOfState, nTables]
  · intro t ht; rw [tables_getD_traceOfState sf ht]; simp [placeTable]
  · intro t ht c hcw
    have hcw' : c < (tables[t]?.getD default).width := by rwa [List.getD_eq_getElem?_getD] at hcw
    rw [tables_getD_traceOfState sf ht, hheights]
    unfold placeTable
    simp [Array.getD_eq_getD_getElem?, hcw']
  · refine ⟨by simp [traceOfState], fun k hk ↦ ?_⟩
    rw [hshape]
    by_cases h3 : k < 3
    · rw [memory_getD sf h3, Array.size_map, hmsize, hlm]
    · obtain rfl : k = 3 := by omega
      rw [memory_getD3, Array.size_map, hmr]
  · simp [traceOfState, hbr]
  · rw [hshape]; exact hlb ▸ hsize
  · -- the public lines
    intro k hk
    rw [memoryCell_traceOfState sf (by omega), memoryCell_traceOfState sf (by omega)]
    simp only [Array.getD_eq_getD_getElem?, hw0, hw1, Option.getD_some]
    interval_cases k <;> exact ⟨rfl, rfl⟩
  · rw [memoryCell_traceOfState sf (by decide), memoryCell_traceOfState sf (by decide)]
    simp only [Array.getD_eq_getD_getElem?, hw0, hw1, Option.getD_some]
    exact ⟨rfl, rfl⟩

end Facts

end Pi1.Complete.Core.Trace

end

/-- info: 'Pi1.Complete.Core.Trace.traceFacts_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.traceFacts_of
