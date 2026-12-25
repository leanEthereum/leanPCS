module

public import Spec.Verifier.Lib
public import Std.Data.HashMap

/-!
# The witness of an execution, executable

`Rows`: the rows the witness builder carries, the six opcode tables' rows and the memory cells'
and bytecode slots' counters (`g^n` after `n` reads).
-/

@[expose] public section

namespace LeanPcs.WhirProver

open Spec.Field LeanPcs.Semantics LeanPcs.Arithmetization
open LeanPcs.Protocol.Verifier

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
