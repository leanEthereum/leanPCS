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

set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Trace.Bus

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Core Pi1.Complete.Core.Trace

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
  show gen ^ n = _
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
  have hle : rows.size ≤ 2 ^ h := by rw [hh']; exact le_two_pow_log2Ceil _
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
  have hle : rows.size ≤ 2 ^ h := by rw [hh']; exact le_two_pow_log2Ceil _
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

end Placed

end Pi1.Complete.Core.Trace.Bus

end
