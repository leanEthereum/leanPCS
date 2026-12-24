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
    simp only [List.getElem_zip] at this
    simpa [counts] using this

/-- `traceOf`'s environment. -/
def envOf (shape : Spec.Pi1.Shape) (program : Program) (witness : Witness) : TraceEnv :=
  ⟨program, witness.memory,
    powerIndex ((gPowers (2 ^ max shape.logMemory shape.logBytecode)).extract 0 (2 ^ shape.logMemory)),
    powerIndex ((gPowers (2 ^ max shape.logMemory shape.logBytecode)).extract 0 (2 ^ shape.logBytecode)),
    gPowers (2 ^ max shape.logMemory shape.logBytecode)⟩

/-- `traceOf`'s start. -/
def startOf (shape : Spec.Pi1.Shape) : TraceState :=
  ⟨1, 1, Array.replicate (2 ^ shape.logMemory) 0, Array.replicate (2 ^ shape.logBytecode) 0,
    Array.replicate nTables #[]⟩

/-- `traceOf`'s trace from the run's last state. -/
def traceOfState (shape : Spec.Pi1.Shape) (program : Program) (publicInput : Spec.Bytes) (witness : Witness)
    (s : TraceState) : Trace :=
  ⟨⟨shape.logMemory, shape.logBytecode, s.rows.toList.map (·.size)⟩,
    (Array.range nTables).map (fun t ↦ placeTable t (shape.heights.getD t 0) (s.rows.getD t #[])),
    (Array.range 3).map (fun k ↦ witness.memory.map fun v ↦ (limbs v).getD k 0) ++
      #[s.memoryReads.map (envOf shape program witness).pow],
    s.bytecodeReads.map (envOf shape program witness).pow, publicInput⟩

/-- **`traceOf` unfolded**, its sizes checked. -/
theorem traceOf_eq {shape : Spec.Pi1.Shape} {program : Program} {publicInput : Spec.Bytes} {witness : Witness}
    (hg : program.logSize = shape.logBytecode ∧ program.code.size = 2 ^ shape.logBytecode ∧
      witness.logMemory = shape.logMemory ∧ witness.memory.size = 2 ^ shape.logMemory ∧
      shape.heights.length = nTables ∧ publicInput.length = 32) :
    traceOf shape program publicInput witness =
      (traceRun (envOf shape program witness) witness.steps (startOf shape)).bind fun s ↦
        (guard ((s.rows.toList.map (·.size)).map log2Ceil = shape.heights) : Option Unit).bind fun _ ↦
          some (traceOfState shape program publicInput witness s) := by
  unfold traceOf
  have hc := eq_true hg
  simp only [guard, hc, ↓reduceIte]
  rfl

/-- A trace is made only of a 32-byte public input (`traceOf`'s first guard). -/
theorem length_of_traceOf {shape : Spec.Pi1.Shape} {program : Program} {publicInput : Spec.Bytes}
    {witness : Witness} {trace : Trace} (h : traceOf shape program publicInput witness = some trace) :
    publicInput.length = 32 := by
  unfold traceOf at h
  by_contra hne
  simp [guard, hne] at h

/-- **The honest trace exists**: for a valid execution that fits the shape, `traceOf` returns a trace whose shape
has the shape's sizes and the execution's row counts. -/
theorem traceOf_some {shape : Spec.Pi1.Shape} {program : Program} {publicInput : Spec.Bytes} {witness : Witness}
    (hv : KvHolds program publicInput witness) (hfit : Fits shape program witness = true)
    (hpi : publicInput.length = 32) :
    ∃ sf, traceRun (envOf shape program witness) witness.steps (startOf shape) = some sf ∧
      traceOf shape program publicInput witness = some (traceOfState shape program publicInput witness sf) ∧
      sf.rows.toList.map (·.size) = counts program witness ∧
      (traceOfState shape program publicInput witness sf).shape =
        ⟨shape.logMemory, shape.logBytecode, counts program witness⟩ := by
  have hfit' := hfit
  simp only [Fits, Bool.and_eq_true, beq_iff_eq] at hfit'
  obtain ⟨⟨⟨hlb, hlm⟩, hlen⟩, -⟩ := hfit'
  obtain ⟨⟨hsize, hlb32⟩, ⟨-, hlm32, hmsize, -, -⟩, hrun⟩ := hv
  have hlen' : shape.heights.length = nTables := by rw [← hlen]; rfl
  have hg : program.logSize = shape.logBytecode ∧ program.code.size = 2 ^ shape.logBytecode ∧
      witness.logMemory = shape.logMemory ∧ witness.memory.size = 2 ^ shape.logMemory ∧
      shape.heights.length = nTables ∧ publicInput.length = 32 :=
    ⟨hlb, hlb ▸ hsize, hlm, hlm ▸ hmsize, hlen', hpi⟩
  have hext : ∀ x, x ≤ max shape.logMemory shape.logBytecode →
      (gPowers (2 ^ max shape.logMemory shape.logBytecode)).extract 0 (2 ^ x) = gPowers (2 ^ x) :=
    fun x hx ↦ gPowers_extract (Nat.pow_le_pow_right (n := 2) (by norm_num) hx)
  let env := envOf shape program witness
  have hmi : MemIndexed env shape.logMemory := by
    intro a
    show (powerIndex ((gPowers (2 ^ max shape.logMemory shape.logBytecode)).extract 0
      (2 ^ shape.logMemory)))[a.lane]? = _
    rw [hext _ (le_max_left _ _)]
    exact powerIndex_gPowers (show shape.logMemory ≤ 32 by rw [← hlm]; exact hlm32) a
  have hci : CodeIndexed env := by
    intro a
    show (powerIndex ((gPowers (2 ^ max shape.logMemory shape.logBytecode)).extract 0
      (2 ^ shape.logBytecode)))[a.lane]? = gLog? program.logSize a
    rw [hext _ (le_max_right _ _), hlb]
    exact powerIndex_gPowers (show shape.logBytecode ≤ 32 by rw [← hlb]; exact hlb32) a
  have hrun' : run env.program shape.logMemory env.memory witness.steps State.initial =
      some (State.final program) := by
    rw [← hlm]; exact hrun
  obtain ⟨sf, hsf, -, -, hn, hcount⟩ := traceRun_of_run hmi hci witness.steps (startOf shape) State.initial _
    hrun' rfl rfl (by simp [startOf])
  have hc : sf.rows.toList.map (·.size) = counts program witness := by
    apply List.ext_getElem
    · simp [hn, counts, opcodes, nTables]
    · intro i h1 h2
      simp only [List.length_map, Array.length_toList, hn, nTables] at h1
      simp only [List.getElem_map, Array.getElem_toList]
      have key : ∀ op : Spec.KeccakVm.Opcode, (sf.rows.getD op.index #[]).size = witness.count program op := by
        intro op
        rw [hcount op]
        simp only [Array.getD]
        simp [Witness.count, hlm, env, startOf, envOf]
      interval_cases i
      · simpa [Array.getD, hn, nTables, counts, opcodes, Spec.KeccakVm.Opcode.index] using key .xor
      · simpa [Array.getD, hn, nTables, counts, opcodes, Spec.KeccakVm.Opcode.index] using key .mulNative
      · simpa [Array.getD, hn, nTables, counts, opcodes, Spec.KeccakVm.Opcode.index] using key .setConstant
      · simpa [Array.getD, hn, nTables, counts, opcodes, Spec.KeccakVm.Opcode.index] using key .deref
      · simpa [Array.getD, hn, nTables, counts, opcodes, Spec.KeccakVm.Opcode.index] using key .jump
      · simpa [Array.getD, hn, nTables, counts, opcodes, Spec.KeccakVm.Opcode.index] using key .sha3
  have hh : (sf.rows.toList.map (·.size)).map log2Ceil = shape.heights := by
    rw [hc]; exact heights_of_fits hfit
  refine ⟨sf, hsf, ?_, hc, by simp [traceOfState, hc]⟩
  rw [traceOf_eq hg, show traceRun (envOf shape program witness) witness.steps (startOf shape) = some sf from hsf]
  have hc := eq_true hh
  simp only [Option.bind_some, guard, hc, ↓reduceIte]
  rfl

end Pi1.Complete.Core.Trace

end

/-- info: 'Pi1.Complete.Core.Trace.traceOf_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.traceOf_some

/-- info: 'Pi1.Complete.Core.Trace.length_of_traceOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.length_of_traceOf
