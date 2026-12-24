-- New here: the honest trace of a valid execution exists.
module

public import Pi1.Complete.Core.Trace.Run

/-!
# The honest trace exists

For a valid execution (`Spec.KeccakVm.KvHolds`) that fits the shape (`Spec.Pi1.Fits`), `traceOf` returns a trace,
whose shape has the deployment's sizes and the execution's row counts, of the deployment's heights
(`traceOf_some`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover

/-- The execution's row counts, in table order. -/
def counts (program : Program) (witness : Witness) : List ℕ := opcodes.map (witness.count program)

/-- What `Fits` says of the heights. -/
theorem heights_of_fits {shape : Spec.Pi1.Shape} {program : Program} {witness : Witness}
    (h : Fits shape program witness = true) : (counts program witness).map log2Ceil = shape.heights := by
  simp only [Fits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨-, -⟩, hlen⟩, hall⟩ := h
  apply List.ext_getElem
  · simp [counts, hlen]
  · intro i h1 h2
    have hi : i < (opcodes.zip shape.heights).length := by simp [List.length_zip, ← hlen]; simpa [counts] using h1
    have := hall _ (List.getElem_mem hi)
    simp only [List.getElem_zip, beq_iff_eq] at this
    simpa [counts] using this

/-- **The honest trace exists**: for a valid execution that fits the shape, `traceOf` returns a trace whose shape
has the shape's sizes and the execution's row counts. -/
theorem traceOf_some {shape : Spec.Pi1.Shape} {program : Program} {publicInput : Spec.Bytes} {witness : Witness}
    (hv : KvHolds program publicInput witness) (hfit : Fits shape program witness = true) :
    ∃ tr, traceOf shape program publicInput witness = some tr ∧
      tr.shape = ⟨shape.logMemory, shape.logBytecode, counts program witness⟩ := by
  have hfit' := hfit
  simp only [Fits, Bool.and_eq_true, beq_iff_eq] at hfit'
  obtain ⟨⟨⟨hlb, hlm⟩, hlen⟩, -⟩ := hfit'
  obtain ⟨⟨hsize, hlb32⟩, ⟨-, hlm32, hmsize, -, -⟩, hrun⟩ := hv
  have hlen' : shape.heights.length = nTables := by rw [← hlen]; rfl
  have hg : program.logSize = shape.logBytecode ∧ program.code.size = 2 ^ shape.logBytecode ∧
      witness.logMemory = shape.logMemory ∧ witness.memory.size = 2 ^ shape.logMemory ∧
      shape.heights.length = nTables :=
    ⟨hlb, hlb ▸ hsize, hlm, hlm ▸ hmsize, hlen'⟩
  set lm := shape.logMemory
  set lb := shape.logBytecode
  set powers := gPowers (2 ^ max lm lb)
  set env : TraceEnv := ⟨program, witness.memory, powerIndex (powers.extract 0 (2 ^ lm)),
    powerIndex (powers.extract 0 (2 ^ lb)), powers⟩ with henv
  have hmi : MemIndexed env lm := by
    intro a
    simp only [henv, powers, gPowers_extract (Nat.pow_le_pow_right (by norm_num) (le_max_left lm lb))]
    exact powerIndex_gPowers (by rw [← hlm]; exact hlm32) a
  have hci : CodeIndexed env := by
    intro a
    simp only [henv, powers, gPowers_extract (Nat.pow_le_pow_right (by norm_num) (le_max_right lm lb)), hlb]
    exact powerIndex_gPowers (by rw [← hlb]; exact hlb32) a
  have hrun' : run env.program lm env.memory witness.steps State.initial = some (State.final program) := by
    rw [← hlm]; exact hrun
  obtain ⟨sf, hsf, -, -, hn, hcount⟩ := traceRun_of_run hmi hci witness.steps
    ⟨1, 1, Array.replicate (2 ^ lm) 0, Array.replicate (2 ^ lb) 0, Array.replicate nTables #[]⟩ State.initial _
    hrun' rfl rfl (by simp)
  have hc : sf.rows.toList.map (·.size) = counts program witness := by
    apply List.ext_getElem
    · simp [hn, counts, opcodes, nTables]
    · intro i h1 h2
      simp only [List.length_map, Array.length_toList, hn, nTables] at h1
      simp only [List.getElem_map, Array.getElem_toList]
      have key : ∀ op : Spec.KeccakVm.Opcode, (sf.rows.getD op.index #[]).size = witness.count program op := by
        intro op
        rw [hcount op]
        simp only [Array.getD, Array.size_replicate, nTables]
        have : op.index < 6 := by cases op <;> decide
        simp [this, Witness.count, hlm, env]
      interval_cases i
      · simpa [Array.getD, hn, nTables, counts, opcodes, Spec.KeccakVm.Opcode.index] using key .xor
      · simpa [Array.getD, hn, nTables, counts, opcodes, Spec.KeccakVm.Opcode.index] using key .mulNative
      · simpa [Array.getD, hn, nTables, counts, opcodes, Spec.KeccakVm.Opcode.index] using key .setConstant
      · simpa [Array.getD, hn, nTables, counts, opcodes, Spec.KeccakVm.Opcode.index] using key .deref
      · simpa [Array.getD, hn, nTables, counts, opcodes, Spec.KeccakVm.Opcode.index] using key .jump
      · simpa [Array.getD, hn, nTables, counts, opcodes, Spec.KeccakVm.Opcode.index] using key .sha3
  have hh : (sf.rows.toList.map (·.size)).map log2Ceil = shape.heights := by
    rw [hc]; exact heights_of_fits hfit
  refine ⟨_, ?_, ?_⟩
  · unfold traceOf
    simp only [hg, and_self, guard_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    rw [show traceRun _ witness.steps _ = some sf from hsf]
    simp only [Option.bind_some, hh, guard_true]
    rfl
  · simp [hc]

end Pi1.Complete.Core.Trace

end

/-- info: 'Pi1.Complete.Core.Trace.traceOf_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.traceOf_some
