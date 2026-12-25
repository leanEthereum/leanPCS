module

public import Spec.Verifier.Lib
public import Std.Data.HashMap

/-!
# The witness of an execution, executable

The run of a trace through the address indices (`powIndex`, `gLogIn`: a word's index looked up in a
hash map), recording each state stepped from, its bytecode slot and the instruction fetched there
(`runSteps`); then the six opcode tables' rows in one pass over the steps, each read carrying its
cell's count so far, the counters stepping by `g` in place (`rowsOf`). The address indices and the
public boundary are the knowledge extractor's too (`lean_vm`,
`LeanPcs/Protocol/Extraction/Fast/Address.lean`, `candidateExecutionTable_eq`).
-/

@[expose] public section

namespace LeanPcs.WhirProver

open Spec.Field LeanPcs.Semantics LeanPcs.Arithmetization
open LeanPcs.Protocol.Verifier

/-! ## The run -/

/-! ## The rows -/

/-- The rows built so far: the six tables' rows, the memory cells' and the bytecode slots'
counters (`g^n` after `n` reads). -/
structure Rows where
  /-- The six opcode tables' rows, in the ensemble's order. -/
  tabs : Array (Array (Array K))
  /-- The memory cells' counters, by index. -/
  mem : Array K
  /-- The bytecode slots' counters, by index. -/
  bc : Array K

end LeanPcs.WhirProver

end
