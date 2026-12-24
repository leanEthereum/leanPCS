-- New here: what π1's relations at `t` need of the honest prover's placed trace.
module

public import Spec.Pi1.Prover

/-!
# The placed trace's facts

**`TraceFacts trace program publicInput`** is the interface between the placed trace of an execution
(`Spec.Pi1.Prover.traceOf`, whose facts `Core.Trace` proves from `KvHolds`) and the relations the verifier states at `t`
(`Pi1.Complete.Core.Rel`): what the quotients, the heap and the values at `t` need of the trace, and nothing of the
execution itself.

* **sizes**: the shape is valid, its row counts fit their heights; six tables, each of its `width` columns of
  `2^height` values; the memory's four columns of `2^logMemory`; the bytecode's final counts of `2^logBytecode`;
  the trace's public input the statement's;
* **the counters** of every row (padding rows included) are nonzero (`Q_W`'s counter identity);
* **`JUMP`'s constraints** hold on every row (`b + v_cond · w = 0`, `v_cond · (b + 1) = 0`);
* **`SHA3`'s copies**: every lane column of every row is `q_flock`'s port word of its block plus its constant
  (`END_BIT` on `in_16`), `q_flock` the words `qflockOf` builds from the trace;
* **the public lines**: the memory's limb `k` holds the public input's word `k` at cell `0` and word `k + 2` at cell
  `1` (limb `2`: zero);
* **the bus balances** (`BusBalanced`), each tuple padded to the bus's sixteen entries: the tuples pushed (each
  table's push tuples on its active rows, each memory cell's and instruction's initial tuple (count `1`), the initial
  state `(1, 1)`) are a permutation of the tuples pulled (each table's pull tuples on its active rows, each memory
  cell's and instruction's final tuple, the final state `(g^(2^logBytecode − 1), 1)`).

The fingerprints of a tuple `u` are `β + Σ_s w_s u_s` (`Spec.Pi1.Prover.fingerprintAt`, `memoryPrint`,
`bytecodePrint`, `statePrint`), so a balanced bus gives equal products of fingerprints for every `β` and weights.
-/

@[expose] public section

namespace Pi1.Complete.Core

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm

/-! ## The bus's tuples -/

/-- Row `i` of table `t` as `E` values, column by column. -/
def rowValues (trace : Trace) (t i : Nat) : Nat → E := fun c ↦ ofK (trace.cell t c i)

/-- A tuple of forms evaluated on a row. -/
def tupleAt (tuple : List Form) (col : Nat → E) : List E := tuple.map (formAt · col)

/-- Table `t`'s active rows (`isActive`), in order. -/
def activeRows (trace : Trace) (t : Nat) : List Nat :=
  let r := trace.shape.heights.getD t 0
  (List.range (2 ^ r)).filter fun i ↦ isActive i (trace.shape.tableRows.getD t 0) r

/-- **The tables' tuples** of one side (`Flushes.push` or `.pull`) on their active rows. -/
def tableTuples (trace : Trace) (side : Flushes → List (List Form)) : List (List E) :=
  (List.range nTables).flatMap fun t ↦
    (activeRows trace t).flatMap fun i ↦
      (side (KeccakVm.tables.getD t default).flushes).map fun tuple ↦ tupleAt tuple (rowValues trace t i)

/-- **A memory cell's tuple** (`Bus::memory`): `SEP_MEM`, the address `g^i`, the count, the three limbs. -/
def memoryTuple (trace : Trace) (i : Nat) (count : K) : List E :=
  [sepMem, ofK (KeccakVm.gk i), ofK count] ++ (List.range 3).map fun k ↦ ofK (trace.memoryCell k i)

/-- **An instruction's tuple** (`Bus::bytecode`): its sixteen slots, slot `2` the count. -/
def bytecodeTuple (program : KeccakVm.Program) (i : Nat) (count : K) : List E :=
  (List.range 16).map fun s ↦ ofK (if s = 2 then count else tupleSlotOf program.tuples s i)

/-- **A state's tuple** (`Bus::state`): `SEP_STATE`, the pc, the frame pointer `1`. -/
def stateTuple (pc : E) : List E := [sepState, pc, 1]

/-- **The tuples pushed**: the tables' push tuples, every memory cell's and instruction's initial tuple, the initial
state. -/
def pushedTuples (trace : Trace) (program : KeccakVm.Program) : List (List E) :=
  tableTuples trace (·.push) ++
    (List.range (2 ^ trace.shape.logMemory)).map (fun i ↦ memoryTuple trace i 1) ++
    (List.range (2 ^ trace.shape.logBytecode)).map (fun i ↦ bytecodeTuple program i 1) ++
    [stateTuple 1]

/-- **The tuples pulled**: the tables' pull tuples, every memory cell's and instruction's final tuple, the final
state. -/
def pulledTuples (trace : Trace) (program : KeccakVm.Program) : List (List E) :=
  tableTuples trace (·.pull) ++
    (List.range (2 ^ trace.shape.logMemory)).map (fun i ↦ memoryTuple trace i (trace.memoryCell 3 i)) ++
    (List.range (2 ^ trace.shape.logBytecode)).map
      (fun i ↦ bytecodeTuple program i (trace.bytecodeFinal.getD i 0)) ++
    [stateTuple (gpow (2 ^ trace.shape.logBytecode - 1))]

/-- A tuple as the bus carries it: its sixteen entries, the missing ones zero (a table's tuple has fewer forms than
the bytecode's sixteen slots; the fingerprints ignore the zeros, `fingerprint_pad16`). -/
def pad16 (u : List E) : List E := (List.range 16).map fun s ↦ u.getD s 0

/-- **The bus balances**: the tuples pushed are a permutation of the tuples pulled, each as the bus carries it
(`pad16`). -/
def BusBalanced (trace : Trace) (program : KeccakVm.Program) : Prop :=
  ((pushedTuples trace program).map pad16).Perm ((pulledTuples trace program).map pad16)

/-! ## The facts -/

/-- **The placed trace's facts** (see the module's documentation). -/
structure TraceFacts (trace : Trace) (program : KeccakVm.Program) (publicInput : Bytes) : Prop where
  valid : trace.shape.validate = true
  rows_le : ∀ t < nTables, trace.shape.tableRows.getD t 0 ≤ 2 ^ trace.shape.heights.getD t 0
  tables_size : trace.tables.size = nTables
  table_width : ∀ t < nTables, (trace.tables.getD t #[]).size = (KeccakVm.tables.getD t default).width
  column_size : ∀ t < nTables, ∀ c < (KeccakVm.tables.getD t default).width,
    ((trace.tables.getD t #[]).getD c #[]).size = 2 ^ trace.shape.heights.getD t 0
  memory_size : trace.memory.size = 4 ∧ ∀ k < 4, (trace.memory.getD k #[]).size = 2 ^ trace.shape.logMemory
  bytecodeFinal_size : trace.bytecodeFinal.size = 2 ^ trace.shape.logBytecode
  program_size : program.code.size = 2 ^ trace.shape.logBytecode
  publicInput_eq : trace.publicInput = publicInput
  counters_ne : ∀ t < nTables, ∀ i < 2 ^ trace.shape.heights.getD t 0,
    ∀ c ∈ (KeccakVm.tables.getD t default).countColumns, trace.cell t c i ≠ 0
  jump : ∀ i < 2 ^ trace.shape.heights.getD opJump 0,
    (KeccakVm.tables.getD opJump default).constraints
      ((List.range (KeccakVm.tables.getD opJump default).width).map (rowValues trace opJump i)) = [0, 0]
  copies : ∀ i < 2 ^ trace.shape.heights.getD opSha3 0, ∀ c < sha3Columns.length, ∀ slot,
    keccakSlot (sha3Columns.getD c "") = some slot →
      trace.cell opSha3 c i =
        (qflockOf trace).getD ((i <<< qflockRowBits) ||| slot) 0 + K.ofLane (keccakSlotOffset (sha3Columns.getD c ""))
  publicLines : ∀ k < 2,
    trace.memoryCell k 0 = K.ofLane (beWord ((publicInput.drop (8 * k)).take 8)) ∧
    trace.memoryCell k 1 = K.ofLane (beWord ((publicInput.drop (8 * (k + 2))).take 8))
  publicLine2 : trace.memoryCell 2 0 = 0 ∧ trace.memoryCell 2 1 = 0
  bus : BusBalanced trace program

end Pi1.Complete.Core

end
