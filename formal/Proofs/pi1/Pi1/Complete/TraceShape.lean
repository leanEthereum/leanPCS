-- New here: what the placed trace keeps of the shape it is placed at.
module

public import Spec.Pi1.Prover
public import Mathlib.Tactic

/-!
# The placed trace's shape

`Spec.Pi1.Prover.traceOf` places a trace at a shape: the trace's own shape carries the execution's row counts, which
may differ from the shape's, but its memory's and bytecode's sizes and its tables' heights are the shape's
(**`traceOf_shape`**). So `C1`'s stack, which depends on those only, is the shape's (**`c1Shape_traceOf`**).
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover

/-- `C1`'s shape depends on the memory's and the bytecode's sizes and the heights only. -/
theorem c1Shape_congr {s s' : Shape} (h1 : s.logMemory = s'.logMemory) (h2 : s.logBytecode = s'.logBytecode)
    (h3 : s.heights = s'.heights) : c1Shape s = c1Shape s' := by
  unfold c1Shape c1Columns
  rw [h1, h2, h3]

/-- **The placed trace keeps the shape's sizes and heights.** -/
theorem traceOf_shape {shape : Shape} {program : KeccakVm.Program} {publicInput : Bytes}
    {witness : KeccakVm.Witness} {trace : Trace} (h : traceOf shape program publicInput witness = some trace) :
    trace.shape.logMemory = shape.logMemory ∧ trace.shape.logBytecode = shape.logBytecode ∧
      trace.shape.heights = shape.heights := by
  unfold traceOf at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, s, _, _, hg, rfl⟩ := h
  refine ⟨rfl, rfl, ?_⟩
  by_contra hn
  simp only [Shape.heights] at hn hg
  simp only [List.map_map] at hn
  exact hn (by simpa using hg)

/-- **`C1`'s shape at the placed trace is the shape's.** -/
theorem c1Shape_traceOf {shape : Shape} {program : KeccakVm.Program} {publicInput : Bytes}
    {witness : KeccakVm.Witness} {trace : Trace} (h : traceOf shape program publicInput witness = some trace) :
    c1Shape trace.shape = c1Shape shape :=
  let ⟨h1, h2, h3⟩ := traceOf_shape h
  c1Shape_congr h1 h2 h3

end Pi1.Complete

end

/-- info: 'Pi1.Complete.c1Shape_traceOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.c1Shape_traceOf
