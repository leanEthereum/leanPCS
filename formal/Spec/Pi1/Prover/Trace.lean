module

public import Spec.Pi1.Prover.Setup

/-!
# π1-rec4's prover: the placed trace of an execution

`crates/leanvm/univariate/src/prover/trace.rs` (`Trace`, `Trace::place`, `placement`) and leanVM `9d50c92a3`'s trace
(`dump_keccak/trace_dump.rs`): the Keccak VM's execution of the program on the witness's memory, its tables' rows
(the executed rows at `domain::active_positions`, the padding rows elsewhere, their counters `1`), the memory's limbs
and final counts, the bytecode's final counts.

STUB(WP-π1c fork T): `traceOf` is a placeholder.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters LeanVM.Semantics

/-- **The placed trace** (the Rust's `Trace`, `placed`): the shape (its row counts the execution's), each table's
columns (opcode order, column order of `KeccakVm.tables`) as `2^height` values in the verifier's row order, the
memory's three limbs and its final counts (`2^logMemory` each), the bytecode's final counts (`2^logBytecode`), the
public input. -/
structure Trace where
  shape : Shape
  tables : Array (Array (Array K))
  memory : Array (Array K)
  bytecodeFinal : Array K
  publicInput : Bytes
  deriving Inhabited

/-- **The placed trace** of the witness's execution of the program, if it fits the shape (`Fits`). STUB. -/
def traceOf (_shape : Shape) (_program : KeccakVm.Program) (_publicInput : Bytes) (_witness : KeccakVm.Witness) :
    Option Trace :=
  none

end Spec.Pi1

end
