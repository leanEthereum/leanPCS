-- New here: the honest trace's shape facts the verifier's prefix needs, from the choice alone.
module

public import Pi1.Complete.Core.Trace.Inv
public import Pi1.Complete.Core.Trace.Some
public import Pi1.Basic

/-!
# The honest trace's shape

For a valid execution fitting a valid shape, `traceOf`'s trace has a valid shape with the deployment's heights and
logarithms, its six row counts each at most `2^height`, and the statement's public input (`traceSizes_of`): what the
verifier's prefix reads of it, with no fact about its rows' contents.
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace

open LeanVM.Parameters LeanVM.Semantics Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Core

/-- **The honest trace's shape facts.** -/
theorem traceSizes_of {shape : Shape} {program : Program} {publicInput : Spec.Bytes} {witness : Witness}
    (hv : KvHolds program publicInput witness) (hfit : Fits shape program witness = true)
    (hval : shape.validate = true) {trace : Trace}
    (htr : traceOf shape program publicInput witness = some trace) :
    trace.shape.validate = true ∧ trace.shape.tableRows.length = nTables ∧
      (∀ t < nTables, trace.shape.tableRows.getD t 0 ≤ 2 ^ trace.shape.heights.getD t 0) ∧
      trace.shape.heights = shape.heights ∧ trace.shape.logMemory = shape.logMemory ∧
      trace.shape.logBytecode = shape.logBytecode ∧ trace.publicInput = publicInput := by
  obtain ⟨sf, hsf, hof, hc, hshape⟩ := traceOf_some hv hfit (length_of_traceOf htr)
  rw [hof, Option.some.injEq] at htr
  subst htr
  have hp : PowOk (envOf shape program witness) := powOk_of (N := 2 ^ max shape.logMemory shape.logBytecode) rfl
  have hok : StateOk shape.logMemory shape.logBytecode sf :=
    traceRun_ok hp _ _ _ ⟨by simp [startOf], by simp [startOf], by simp [startOf],
      fun t r hr ↦ by simp [startOf, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at hr; split at hr <;>
        simp at hr⟩ hsf
  obtain ⟨hn, -, -, -⟩ := hok
  have hheights : (traceOfState shape program publicInput witness sf).shape.heights = shape.heights := by
    rw [hshape, ← heights_of_fits hfit]; rfl
  have hsizeT : ∀ t < nTables, shape.heights.getD t 0 = log2Ceil (sf.rows.getD t #[]).size := by
    intro t ht
    have ht' : t < sf.rows.size := hn ▸ ht
    rw [← heights_of_fits hfit, ← hc, List.map_map, List.getD_eq_getElem _ _ (by simpa using ht')]
    simp [Array.getD, ht']
  have hrowsle : ∀ t < nTables, (sf.rows.getD t #[]).size ≤ 2 ^ shape.heights.getD t 0 := by
    intro t ht; rw [hsizeT t ht]; exact le_pow_log2Ceil _
  refine ⟨?_, ?_, ?_, hheights, by rw [hshape], by rw [hshape], rfl⟩
  · unfold Shape.validate at hval ⊢
    rw [hheights]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval ⊢
    refine ⟨⟨⟨?_, hval.1.1.2⟩, hval.1.2⟩, hval.2⟩
    · simp [hshape, counts, opcodes, nTables]
  · simp [hshape, counts, opcodes, nTables]
  · intro t ht
    have : (traceOfState shape program publicInput witness sf).shape.tableRows.getD t 0 =
        (sf.rows.getD t #[]).size := by
      simp [traceOfState, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, hn, ht]
    rw [this, hheights]; exact hrowsle t ht

end Pi1.Complete.Core.Trace

end

/-- info: 'Pi1.Complete.Core.Trace.traceSizes_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.traceSizes_of
