module

public import VerifierCircuit.Statement
public import VerifierCircuit.Proof.BusOffsetsRange

/-! # Guards of the capacity statement

At the deployed capacity `LeanVM.Parameters.Whir.maxLogStack`, `Statement.Admitted` holds for each program of `2^19`
instructions, whose bytecode has `2^23` words (`admitted_deployed`). It rejects a capacity above
`LeanVM.Parameters.Whir.maxLogStack` (`not_admitted_above`) and a capacity below the stack log 20 of the smallest class
of such a program (`not_admitted_below_floor`). `fits` rejects a proof that the stock verifier admits with a
stack log above the capacity and accepts a small one (`fits_guard`).

The kernel does not evaluate a stack log through `stackOffsets`, which sorts with `List.mergeSort`, so the stack logs
come from the closed form of `placementsOf_stack`.
-/

@[expose] public section

namespace VerifierCircuit.Proof.ComposeU

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM LeanVM.Arithmetization
open LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Verifier (Layout buildLayout tableLogFloors)
open VerifierCircuit.Statement (Admitted)
open Security.Pi1 (fits)

/-- The stack log of a stock layout in closed form. -/
private theorem stackLog_closed {code : List K} {m : Nat} {rows : List Nat} {L : Layout}
    (built : buildLayout code m rows = some L) :
    L.stackLog = max LeanVM.Parameters.Whir.minLogStack (bitLength
      (((stackGroups L.logMemory L.logBytecode L.tableLogHeights).map fun g => g.1 * 2 ^ g.2).sum - 1)) := by
  obtain ⟨_, -, -, -, -, -, -, -, -, stack, memory, bytecode, -⟩ := buildLayout_parts built
  rw [stack, (placementsOf_stack _ _ _).1, memory, bytecode]

/-- `buildLayout` with the stack log in closed form, which the kernel evaluates. -/
private theorem buildLayout_closed (code : List K) : buildLayout code = fun m rows =>
    (buildLayout code m rows).map fun L => { L with stackLog := max LeanVM.Parameters.Whir.minLogStack (bitLength
      (((stackGroups L.logMemory L.logBytecode L.tableLogHeights).map fun g => g.1 * 2 ^ g.2).sum - 1)) } := by
  funext m rows
  cases built : buildLayout code m rows with
  | none => rfl
  | some L => exact congrArg some (by dsimp only; rw [← stackLog_closed built])

/-- The smallest class of a program of `2^19` instructions has the stack log 20. -/
private theorem floor_layout {p : LeanIsaProgram} (size : p.logSize = 19) :
    ∃ L, buildLayout (bytecodeWords p) minLogMem (tableLogFloors.map (2 ^ ·)) = some L ∧ L.stackLog = 20 := by
  have length : (bytecodeWords p).length = 2 ^ 23 := by
    simp only [bytecodeWords, List.length_flatMap, List.length_map, List.length_finRange, size]
    decide
  have log : LeanVM.Protocol.Verifier.log2Strict (2 ^ 23) = some 23 := by decide +kernel
  have exists_layout : ∃ L, buildLayout (bytecodeWords p) minLogMem (tableLogFloors.map (2 ^ ·)) = some L := by
    unfold buildLayout
    rw [length, log]
    exact ⟨_, rfl⟩
  obtain ⟨L, built⟩ := exists_layout
  obtain ⟨n, logLength, -, -, -, -, -, -, heights, -, memory, bytecode, -⟩ := buildLayout_parts built
  rw [length, log, Option.some_inj] at logLength
  refine ⟨L, built, ?_⟩
  rw [stackLog_closed built, memory, bytecode, heights, ← logLength]
  decide +kernel

private theorem admitted_iff {p : LeanIsaProgram} (size : p.logSize = 19) (cap : Nat) :
    Admitted p cap ↔ cap ≤ LeanVM.Parameters.Whir.maxLogStack ∧ 20 ≤ cap := by
  obtain ⟨L, built, stack⟩ := floor_layout size
  simp [Admitted, built, stack]

/-- The smallest class of a program of `2^19` instructions is admitted at capacity 20. -/
theorem admitted_floor (p : LeanIsaProgram) (size : p.logSize = 19) : Admitted p 20 :=
  (admitted_iff size 20).mpr (by decide)

/-- At the deployed capacity each program of `2^19` instructions, a bytecode of `2^23` words, is admitted. -/
theorem admitted_deployed (p : LeanIsaProgram) (size : p.logSize = 19) :
    Admitted p LeanVM.Parameters.Whir.maxLogStack :=
  (admitted_iff size _).mpr (by decide)

/-- No program is admitted at a capacity above `LeanVM.Parameters.Whir.maxLogStack`. -/
theorem not_admitted_above (p : LeanIsaProgram) :
    ¬ Admitted p (LeanVM.Parameters.Whir.maxLogStack + 1) :=
  fun admitted => absurd admitted.1 (by decide)

/-- A program of `2^19` instructions is not admitted at a capacity below the stack log 20 of its smallest class. -/
theorem not_admitted_below_floor (p : LeanIsaProgram) (size : p.logSize = 19) : ¬ Admitted p 19 :=
  fun admitted => absurd ((admitted_iff size 19).mp admitted).2 (by decide)

/-- The proof bytes that announce `sizes`. Each size is a scalar, its low word in eight little-endian bytes and then
two zero words. -/
private def sizeBytes (sizes : List Nat) : Bytes :=
  sizes.flatMap fun v => (List.range 8).map (fun i => (v >>> (8 * i)).toUInt8) ++ List.replicate 16 0

/-- A program of one instruction. -/
private def single : LeanIsaProgram := ⟨0, by decide, fun _ => .xor 0 0 0⟩

/-- For a program of one instruction, `fits` at the capacity 27 rejects a proof that announces a memory log of 25,
which the stock verifier admits with the stack log 28, and accepts a proof that announces the smallest sizes. -/
theorem fits_guard : ∃ (p : LeanIsaProgram) (wide small : Bytes) (layout : Layout) (rate : Nat),
    LeanVM.Protocol.Verifier.announcedLayoutAndRate (bytecodeWords p) wide = some (layout, rate) ∧ layout.stackLog = 28
        ∧
    fits p 27 wide = false ∧ fits p 27 small = true := by
  have run : (LeanVM.Protocol.Verifier.announcedLayoutAndRate (bytecodeWords single) (sizeBytes [25, 1, 1, 1, 1, 1,
                                                                                                  512, 1])).map
        (fun a => (a.1.stackLog, a.2)) = some (28, 1) ∧
      fits single 27 (sizeBytes [25, 1, 1, 1, 1, 1, 512, 1]) = false ∧
      fits single 27 (sizeBytes [1, 1, 1, 1, 1, 1, 512, 1]) = true := by
    unfold fits LeanVM.Protocol.Verifier.announcedLayoutAndRate LeanVM.Protocol.Verifier.readAnnouncedSizes
    rw [buildLayout_closed]
    decide +kernel
  obtain ⟨announced, wide, small⟩ := run
  obtain ⟨⟨layout, rate⟩, layoutRate, sizes⟩ := Option.map_eq_some_iff.mp announced
  exact ⟨single, _, _, layout, rate, layoutRate, congrArg Prod.fst sizes, wide, small⟩

end VerifierCircuit.Proof.ComposeU
