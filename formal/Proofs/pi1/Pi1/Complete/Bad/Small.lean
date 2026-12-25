-- New here: the count of the pulled tuples, and of the degenerate `t`, at the deployed shapes.
module

public import Pi1.Complete.Bad.Hits.Reduce
public import Pi1.Complete.TraceShape
public import Pi1.Sound.Inst.Parts
public import Pi1.Sound.Link.Shapes

/-!
# The honest trace is small

At the deployed shapes the bus pulls fewer than `2^30` tuples (`pulled_length_le_of_shape`): the tables' pull
tuples on their active rows (at most `2^16` rows of at most `28` pulls each, six tables), the memory's `2^20` cells
at most, the bytecode's `2^18` instructions, the final state; so `β` is degenerate for at most `2^30` values
(`Core.badBeta_card`). The degenerate `t` are the points of `V_R`, `R = digitCount` at most `26` there (`digitCount_le`).
Together: `PulledSmall` (`pulledSmall`).
-/

@[expose] public section

namespace Pi1.Complete.Bad

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1
open Pi1.Sound.Code (digitCount)

/-- Each table pulls at most `28` tuples a row. -/
theorem pulls_le (t : Nat) (ht : t < nTables) : ((KeccakVm.tables.getD t default).flushes.pull).length ≤ 28 := by
  have : t < 6 := ht
  interval_cases t <;> decide +kernel

/-- A table's active rows: at most `2^height`. -/
theorem length_activeRows (trace : Trace) (t : Nat) :
    (Core.activeRows trace t).length ≤ 2 ^ trace.shape.heights.getD t 0 := by
  unfold Core.activeRows
  exact (List.length_filter_le _ _).trans (by simp)

/-- **The tables' pull tuples**: at most `6 · 2^16 · 28` when every height is at most `16`. -/
theorem length_tableTuples (trace : Trace) (hh : ∀ t < nTables, trace.shape.heights.getD t 0 ≤ 16) :
    (Core.tableTuples trace (·.pull)).length ≤ nTables * (2 ^ 16 * 28) := by
  unfold Core.tableTuples
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (2 ^ 16 * 28) ?_).trans (by simp)
  intro n hn
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn
  rw [List.mem_range] at ht
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ 28 ?_).trans ?_
  · intro k hk
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hk
    simpa using pulls_le t ht
  · simp only [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((length_activeRows trace t).trans
      (Nat.pow_le_pow_right (by norm_num) (hh t ht)))

/-- **Fewer than `2^30` pulled tuples** when every height is at most `16`, the memory at most `2^20` cells and the
bytecode at most `2^18` instructions. -/
theorem pulled_length_le (trace : Trace) (program : Spec.KeccakVm.Program)
    (hh : ∀ t < nTables, trace.shape.heights.getD t 0 ≤ 16) (hm : trace.shape.logMemory ≤ 20)
    (hb : trace.shape.logBytecode ≤ 18) : (Core.pulledTuples trace program).length + 1 ≤ 2 ^ 30 := by
  unfold Core.pulledTuples
  simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
  have h1 := length_tableTuples trace hh
  have h2 : 2 ^ trace.shape.logMemory ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hm
  have h3 : 2 ^ trace.shape.logBytecode ≤ 2 ^ 18 := Nat.pow_le_pow_right (by norm_num) hb
  have h6 : nTables = 6 := rfl
  rw [h6] at h1
  omega

/-- The deployed shapes' heights are at most `16`, their memory at most `2^20` cells, their bytecode `2^18`. -/
theorem shape_small {S : Shape} (hS : S ∈ shapes) :
    (∀ t < nTables, S.heights.getD t 0 ≤ 16) ∧ S.logMemory ≤ 20 ∧ S.logBytecode ≤ 18 := by
  rcases Pi1.shape_cases hS with rfl | rfl
  · refine ⟨fun t ht ↦ ?_, by decide, by decide⟩
    have : t < 6 := ht
    interval_cases t <;> decide +kernel
  · refine ⟨fun t ht ↦ ?_, by decide, by decide⟩
    have : t < 6 := ht
    interval_cases t <;> decide +kernel

/-- **Fewer than `2^30` pulled tuples** on a trace with a deployed shape's heights and sizes (the honest trace's:
`traceOf` keeps them). -/
theorem pulled_length_le_of_shape {S : Shape} (hS : S ∈ shapes) (trace : Trace) (program : Spec.KeccakVm.Program)
    (hh : trace.shape.heights = S.heights) (hm : trace.shape.logMemory = S.logMemory)
    (hb : trace.shape.logBytecode = S.logBytecode) : (Core.pulledTuples trace program).length + 1 ≤ 2 ^ 30 := by
  obtain ⟨h1, h2, h3⟩ := shape_small hS
  exact pulled_length_le trace program (fun t ht ↦ hh ▸ h1 t ht) (hm ▸ h2) (hb ▸ h3)

/-- The count of `t`'s digits at the deployed shapes: at most `26`. -/
theorem digitCount_le {S : Shape} (hS : S ∈ shapes) : digitCount S ≤ 26 := by
  rcases Pi1.shape_cases hS with rfl | rfl
  · rw [digitCount, Pi1.Sound.Link.heap_reference]; decide +kernel
  · rw [digitCount, Pi1.Sound.Link.heap_bench8]; decide +kernel

/-- **The honest trace is small** (`PulledSmall`): at the deployed shapes `digitCount ≤ 26`, and the honest trace
(`traceAt`, the deployment's heights and sizes: `traceOf_shape`) pulls fewer than `2^30` tuples. -/
theorem pulledSmall : PulledSmall := by
  intro deployment hd
  refine ⟨digitCount_le hd, fun choice _ trace ht ↦ ?_⟩
  obtain ⟨hm, hb, hh⟩ := traceOf_shape (show traceOf _ _ _ _ = some trace from ht)
  exact pulled_length_le_of_shape hd trace deployment.program hh hm hb

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.pulled_length_le_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.pulled_length_le_of_shape

/-- info: 'Pi1.Complete.Bad.pulledSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.pulledSmall
