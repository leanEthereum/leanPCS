-- New here: the honest trace's bus balances.
module

public import Pi1.Complete.Core.Trace.Bus.Place

/-!
# The bus of the honest trace

For a choice in scope (`KvHolds`, `Fits`), `traceOf`'s trace has a balanced bus (`busBalanced_of`): the run keeps the
balance from its start (`run_inv`), the placed tables' active rows are the run's rows (`placed_perm`), and the
boundary at the start and at the end are the memory's, the instructions' and the state's initial and final tuples.
-/

@[expose] public section


namespace Pi1.Complete.Core.Trace.Bus

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover

/-- A flat map of a list, by index. -/
theorem flatMap_by_index {β : Type} (l : List ℕ) (F : ℕ → List β) :
    l.flatMap F = (List.range l.length).flatMap fun k ↦ F (l.getD k 0) := by
  have : (List.range l.length).map (fun k ↦ l.getD k 0) = l := by
    apply List.ext_getElem
    · simp
    · intro k h1 h2; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  conv_lhs => rw [← this]
  rw [List.flatMap_map]

/-- Flat maps of the same list, entry by entry permuted. -/
theorem flatMap_perm {α β : Type} (F G : α → List β) :
    ∀ l : List α, (∀ a ∈ l, (F a).Perm (G a)) → (l.flatMap F).Perm (l.flatMap G)
  | [], _ => List.Perm.refl _
  | a :: l, h => by
    simp only [List.flatMap_cons]
    exact (h a List.mem_cons_self).append (flatMap_perm F G l fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

/-- `g^n` in `E` is `g^n` in `K`. -/
theorem gpow_eq_ofK (n : ℕ) : gpow n = ofK (g ^ n) := by
  show Spec.Pi1.gen ^ n = _
  rw [gen_eq_ofK]
  exact (map_pow (algebraMap K E) g n).symm

/-- An array's list, by index. -/
theorem toList_by_index {α : Type} (a : Array α) (d : α) : (List.range a.size).map (fun k ↦ a.getD k d) = a.toList := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1]

section Placed

variable {shape : Spec.Pi1.Shape} {program : Program} {publicInput : Spec.Bytes} {witness : Witness}

/-- **A placed table's active rows hold the run's rows**: at the `k`-th active position, the `k`-th row's columns. -/
theorem rowValues_placed (sf : TraceState) (hn : sf.rows.size = nTables)
    (hh : (sf.rows.toList.map (·.size)).map log2Ceil = shape.heights)
    (hrow : ∀ t, ∀ row ∈ (sf.rows.getD t #[]).toList, row.size = (tables.getD t default).width)
    {t : ℕ} (ht : t < nTables) {k : ℕ} (hk : k < (sf.rows.getD t #[]).size) :
    rowValues (traceOfState shape program publicInput witness sf) t
        ((activePositions (sf.rows.getD t #[]).size (shape.heights.getD t 0)).getD k 0) =
      fun c ↦ ofK (((sf.rows.getD t #[]).getD k #[]).getD c 0) := by
  set rows := sf.rows.getD t #[] with hrows
  set h := shape.heights.getD t 0 with hhdef
  have hh' : h = log2Ceil rows.size := by
    rw [hhdef, ← hh]
    simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, hrows,
      Array.getElem?_eq_getElem (show t < sf.rows.size by rw [hn]; exact ht)]
  have hle : rows.size ≤ 2 ^ h := by rw [hh']; exact le_pow_log2Ceil _
  have hlen : (activePositions rows.size h).length = rows.size := length_activePositions hle
  have hkl : k < (activePositions rows.size h).length := by rw [hlen]; exact hk
  have hget : (activePositions rows.size h).getD k 0 = (activePositions rows.size h)[k] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]
  have hp : (activePositions rows.size h)[k] < 2 ^ h := (mem_activePositions.mp (List.getElem_mem hkl)).1
  have hat := rowAt_get hkl
  have hmem : rows.getD k #[] ∈ rows.toList := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
    exact Array.getElem_mem_toList hk
  have hrowk : ((rows.getD k #[])).size = (tables.getD t default).width := hrow t _ hmem
  funext c
  rw [hget]
  unfold rowValues Trace.cell
  congr 1
  have htab : (traceOfState shape program publicInput witness sf).tables.getD t #[] = placeTable t h rows := by
    rw [hhdef, hrows]
    simp [traceOfState, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, nTables, show t < 6 from ht]
  rw [htab]
  by_cases hc : c < (tables.getD t default).width
  · rw [cell_placeTable rows hc hp, hat]
  · have h1 : (placeTable t h rows).getD c #[] = #[] := by
      simp [placeTable, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD] at hc ⊢
      simp [hc]
    have hsz : (rows.getD k #[]).size ≤ c := by omega
    rw [h1, @Array.getD_eq_getD_getElem? _ (rows.getD k #[]) c, Array.getElem?_eq_none hsz]
    rfl

/-- **The placed tables' tuples are the run's rows' tuples**, in another order. -/
theorem placed_perm (sf : TraceState) (hn : sf.rows.size = nTables)
    (hh : (sf.rows.toList.map (·.size)).map log2Ceil = shape.heights)
    (hrow : ∀ t, ∀ row ∈ (sf.rows.getD t #[]).toList, row.size = (tables.getD t default).width)
    (side : Flushes → List (List Form)) :
    ((tableTuples (traceOfState shape program publicInput witness sf) side).map pad16).Perm (sideOf sf side) := by
  unfold tableTuples sideOf
  rw [List.map_flatMap]
  refine flatMap_perm _ _ _ fun t ht ↦ ?_
  rw [List.mem_range] at ht
  set rows := sf.rows.getD t #[] with hrows
  set h := shape.heights.getD t 0 with hhdef
  have hh' : h = log2Ceil rows.size := by
    rw [hhdef, ← hh]
    simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, hrows,
      Array.getElem?_eq_getElem (show t < sf.rows.size by rw [hn]; exact ht)]
  have hle : rows.size ≤ 2 ^ h := by rw [hh']; exact le_pow_log2Ceil _
  have hlen : (activePositions rows.size h).length = rows.size := length_activePositions hle
  have hrowsT : (traceOfState shape program publicInput witness sf).shape.tableRows.getD t 0 = rows.size := by
    simp [traceOfState, List.getD_eq_getElem?_getD, hrows, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (show t < sf.rows.size by rw [hn]; exact ht)]
  have hhT : (traceOfState shape program publicInput witness sf).shape.heights.getD t 0 = h := by
    rw [hh']
    simp [traceOfState, Shape.heights, List.getD_eq_getElem?_getD, hrows, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (show t < sf.rows.size by rw [hn]; exact ht)]
  -- the active rows are the active positions
  have hperm : (activeRows (traceOfState shape program publicInput witness sf) t).Perm
      (activePositions rows.size h) := by
    unfold activeRows
    simp only [hhT, hrowsT]
    rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (nodup_activePositions _ _)]
    intro p
    rw [mem_activePositions]
    simp
  rw [List.map_flatMap]
  refine (List.Perm.flatMap_right _ hperm).trans ?_
  rw [flatMap_by_index, hlen, ← toList_by_index rows #[], List.flatMap_map]
  apply List.Perm.of_eq
  apply List.flatMap_congr
  intro k hk
  rw [List.mem_range] at hk
  rw [rowValues_placed sf hn hh hrow ht hk]
  simp only [rowTuples, List.map_map]
  rfl

/-- A memory word's tuple of the trace, from the witness's word. -/
theorem memoryTuple_eq (sf : TraceState) (hmsz : witness.memory.size = 2 ^ shape.logMemory) {i : ℕ}
    (hi : i < 2 ^ shape.logMemory) (c : K) :
    pad16 (memoryTuple (traceOfState shape program publicInput witness sf) i c) =
      mtT (g ^ i) c (witness.memory.getD i 0) := by
  have hl : ∀ k < 3, (traceOfState shape program publicInput witness sf).memoryCell k i =
      (limbs (witness.memory.getD i 0)).getD k 0 := by
    intro k hk
    unfold Trace.memoryCell
    rw [memory_getD sf hk]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem (show i < witness.memory.size
      by rw [hmsz]; exact hi)]
  simp only [memoryTuple, mtT, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, hl 0 (by omega), hl 1 (by omega), hl 2 (by omega), gk]
  rfl


/-! ## The environment and the start -/

/-- The trace's environment finds memory addresses by `g`'s powers. -/
theorem memIndexed_envOf (hm32 : shape.logMemory ≤ 32) : MemIndexed (envOf shape program witness) shape.logMemory := by
  intro a
  show (powerIndex ((gPowers (2 ^ max shape.logMemory shape.logBytecode)).extract 0
    (2 ^ shape.logMemory)))[a.lane]? = _
  rw [gPowers_extract (Nat.pow_le_pow_right (n := 2) (by norm_num) (le_max_left _ _))]
  exact powerIndex_gPowers hm32 a

/-- The trace's environment finds instructions by `g`'s powers. -/
theorem codeIndexed_envOf (hlb : program.logSize = shape.logBytecode) (hb32 : shape.logBytecode ≤ 32) :
    CodeIndexed (envOf shape program witness) := by
  intro a
  show (powerIndex ((gPowers (2 ^ max shape.logMemory shape.logBytecode)).extract 0
    (2 ^ shape.logBytecode)))[a.lane]? = gLog? program.logSize a
  rw [gPowers_extract (Nat.pow_le_pow_right (n := 2) (by norm_num) (le_max_right _ _)), hlb]
  exact powerIndex_gPowers hb32 a

/-- The start has no rows. -/
theorem rows_startOf (t : ℕ) : (startOf shape).rows.getD t #[] = #[] := by
  simp only [startOf, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-- **The start is balanced against itself** and has the run's sizes. -/
theorem start_inv (hlb : program.logSize = shape.logBytecode) :
    Sizes (envOf shape program witness) shape.logMemory (startOf shape) ∧
      Inv (envOf shape program witness) (startOf shape) (startOf shape) := by
  refine ⟨⟨by simp [startOf], by simp [startOf, envOf, hlb], by simp [startOf]⟩, ?_⟩
  have hside0 : ∀ side : Flushes → List (List Form), sideOf (startOf shape) side = [] := by
    intro side
    have hempty : ∀ t, (startOf shape).rows.getD t #[] = #[] := rows_startOf
    simp [sideOf, hempty]
  simp only [Inv, hside0, List.nil_append]; exact List.Perm.refl _

/-! ## The boundary at the start and at the end -/

/-- The memory's initial tuples are the start's. -/
theorem memList_start (sf : TraceState) (hmsz : witness.memory.size = 2 ^ shape.logMemory) :
    (List.range (2 ^ shape.logMemory)).map
      (fun i ↦ pad16 (memoryTuple (traceOfState shape program publicInput witness sf) i 1)) =
      memList (envOf shape program witness).memory (startOf shape).memoryReads := by
  unfold memList
  rw [show (startOf shape).memoryReads.size = 2 ^ shape.logMemory by simp [startOf]]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [memoryTuple_eq sf hmsz hi]
  simp [startOf, Array.getD_eq_getD_getElem?, hi, envOf]

/-- The memory's final tuples are the end's: the trace's final counts are the run's reads. -/
theorem memList_final (sf : TraceState) (hmsz : witness.memory.size = 2 ^ shape.logMemory)
    (hm : sf.memoryReads.size = 2 ^ shape.logMemory) (hpow : ∀ k, (envOf shape program witness).pow k = g ^ k) :
    (List.range (2 ^ shape.logMemory)).map (fun i ↦ pad16 (memoryTuple
      (traceOfState shape program publicInput witness sf) i
      ((traceOfState shape program publicInput witness sf).memoryCell 3 i))) =
      memList (envOf shape program witness).memory sf.memoryReads := by
  unfold memList
  rw [hm]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [memoryTuple_eq sf hmsz hi]
  unfold Trace.memoryCell
  rw [memory_getD3]
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem (show i < sf.memoryReads.size
    by rw [hm]; exact hi), hpow]
  rfl

/-- The instructions' initial tuples are the start's. -/
theorem bcList_start : (List.range (2 ^ shape.logBytecode)).map (fun i ↦ pad16 (bytecodeTuple program i 1)) =
    bcList (envOf shape program witness).program (startOf shape).bytecodeReads := by
  unfold bcList
  rw [show (startOf shape).bytecodeReads.size = 2 ^ shape.logBytecode by simp [startOf]]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  simp [btT, startOf, Array.getD_eq_getD_getElem?, hi, envOf]

/-- The instructions' final tuples are the end's: the trace's final counts are the run's fetches. -/
theorem bcList_final (sf : TraceState) (hlb : program.logSize = shape.logBytecode)
    (hb : sf.bytecodeReads.size = 2 ^ (envOf shape program witness).program.logSize)
    (hpow : ∀ k, (envOf shape program witness).pow k = g ^ k) :
    (List.range (2 ^ shape.logBytecode)).map (fun i ↦ pad16 (bytecodeTuple program i
      ((traceOfState shape program publicInput witness sf).bytecodeFinal.getD i 0))) =
      bcList (envOf shape program witness).program sf.bytecodeReads := by
  have hlbe : (envOf shape program witness).program.logSize = shape.logBytecode := hlb
  unfold bcList
  rw [hb, hlbe]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hib : i < sf.bytecodeReads.size := by rw [hb, hlbe]; exact hi
  simp [btT, traceOfState, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hib, hpow]
  rfl

end Placed

/-- The ordered state's tuples of a side are the run's, permuted. -/
theorem sideOf_ordered (s : TraceState) (side : Flushes → List (List Form)) :
    (sideOf s.ordered side).Perm (sideOf s side) := by
  unfold sideOf
  exact flatMap_perm _ _ _ fun t _ ↦ (ordered_rows_perm s t).flatMap_right _

/-- The ordered state keeps the bus's balance. -/
theorem Inv.ordered {env : TraceEnv} {s₀ s : TraceState} (h : Inv env s₀ s) : Inv env s₀ s.ordered := by
  unfold Inv at h ⊢
  exact (((sideOf_ordered s (·.push)).append_right _).trans h).trans
    ((sideOf_ordered s (·.pull)).symm.append_right (boundary env s))

/-- **The bus of the honest trace balances**: for a valid execution fitting the shape, the tuples `traceOf`'s trace
pushes are a permutation of those it pulls. -/
theorem busBalanced_of {shape : Spec.Pi1.Shape} {program : Program} {publicInput : Spec.Bytes} {witness : Witness}
    {trace : Trace} (hv : KvHolds program publicInput witness) (hfit : Fits shape program witness = true)
    (htr : traceOf shape program publicInput witness = some trace) : BusBalanced trace program := by
  obtain ⟨sf, ⟨s0, hsf, hsf0⟩, htr', hc, -⟩ := traceOf_some hv hfit (length_of_traceOf htr)
  rw [htr] at htr'
  cases htr'
  have hfit' := hfit
  simp only [Fits, Bool.and_eq_true, beq_iff_eq] at hfit'
  obtain ⟨⟨⟨hlb, hlm⟩, -⟩, -⟩ := hfit'
  obtain ⟨⟨hsize, hlb32⟩, ⟨-, hlm32, hmsize, -, -⟩, hrun⟩ := hv
  have hm32 : shape.logMemory ≤ 32 := by rw [← hlm]; exact hlm32
  have hpow : ∀ k, (envOf shape program witness).pow k = g ^ k :=
    pow_eq_of (N := 2 ^ max shape.logMemory shape.logBytecode) rfl
  have hrun' : run (envOf shape program witness).program shape.logMemory (envOf shape program witness).memory
      witness.steps State.initial = some (State.final program) := by rw [← hlm]; exact hrun
  -- The run keeps the balance from the start.
  obtain ⟨hinv0, hpcf0, hfpf0, hm0, hb0, hn0⟩ := run_inv (memIndexed_envOf hm32)
    (codeIndexed_envOf hlb (by rw [← hlb]; exact hlb32)) hpow hm32 hlb32 (startOf shape) witness.steps (startOf shape)
    s0 State.initial (State.final program) hrun' hsf rfl rfl (start_inv hlb).1 (start_inv hlb).2
  -- The trace's rows are the run's, `SHA3`'s permuted: the same facts.
  have hinv : Inv (envOf shape program witness) (startOf shape) sf := by rw [hsf0]; exact hinv0.ordered
  have hpcf : sf.pc = (State.final program).pc := by rw [hsf0]; exact hpcf0
  have hfpf : sf.fp = (State.final program).fp := by rw [hsf0]; exact hfpf0
  have hm : sf.memoryReads.size = 2 ^ shape.logMemory := by rw [hsf0]; exact hm0
  have hb : sf.bytecodeReads.size = 2 ^ (envOf shape program witness).program.logSize := by rw [hsf0]; exact hb0
  have hn : sf.rows.size = nTables := by rw [hsf0, ordered_rows_size]; exact hn0
  -- The placed tables' active rows are the run's rows.
  have hok : StateOk shape.logMemory shape.logBytecode sf :=
    hsf0 ▸ StateOk.ordered (traceRun_ok (powOk_of (N := 2 ^ max shape.logMemory shape.logBytecode) rfl)
      witness.steps (startOf shape) s0 ⟨by simp [startOf], by simp [startOf], by simp [startOf], fun t row hr ↦ by
        rw [rows_startOf] at hr; simp at hr⟩ hsf)
  have hrow : ∀ t, ∀ row ∈ (sf.rows.getD t #[]).toList, row.size = (tables.getD t default).width :=
    fun t row hr ↦ by have := (hok.2.2.2 t row hr).1; simpa using this
  have hh : (sf.rows.toList.map (·.size)).map log2Ceil = shape.heights := by
    rw [hc]; exact heights_of_fits hfit
  have hTP := placed_perm (program := program) (publicInput := publicInput) (witness := witness) sf hn hh hrow (·.push)
  have hTQ := placed_perm (program := program) (publicInput := publicInput) (witness := witness) sf hn hh hrow (·.pull)
  have hmsz : witness.memory.size = 2 ^ shape.logMemory := by rw [← hlm]; exact hmsize
  -- The boundary at the start and at the end.
  have hstI : pad16 (stateTuple 1) = stT (startOf shape).pc (startOf shape).fp := by
    simp [stT, stateTuple, startOf]
  have hstF : pad16 (stateTuple (gpow (2 ^ shape.logBytecode - 1))) = stT sf.pc sf.fp := by
    rw [hpcf, hfpf, gpow_eq_ofK]
    simp [stT, stateTuple, State.final, Program.finalPc, gk, hlb]
  unfold BusBalanced pushedTuples pulledTuples
  simp only [Inv, boundary] at hinv
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def]
  have e1 : (traceOfState shape program publicInput witness sf).shape.logMemory = shape.logMemory := rfl
  have e2 : (traceOfState shape program publicInput witness sf).shape.logBytecode = shape.logBytecode := rfl
  rw [e1, e2, memList_start sf hmsz, memList_final sf hmsz hm hpow, bcList_start (witness := witness),
      bcList_final sf hlb hb hpow, hstI,
    hstF]
  rw [List.perm_iff_count] at hinv hTP hTQ ⊢
  intro x
  have a1 := hinv x
  have a2 := hTP x
  have a3 := hTQ x
  simp only [List.count_append, List.count_cons, List.count_nil] at a1 a2 a3 ⊢
  omega

end Pi1.Complete.Core.Trace.Bus

end
