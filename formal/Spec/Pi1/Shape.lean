module

public import Spec.KeccakVm.Holds

/-!
# π1: the shape

`crates/leanvm/univariate/src/verifier.rs`'s `Shape`: the sizes a verifier is built for (the proof announces none):
the memory's and the bytecode's log sizes and the six tables' row counts (`XOR`, `MUL`, `SET`, `DEREF`, `JUMP`,
`SHA3`).
-/

@[expose] public section

namespace Spec.Pi1

/-- **A shape** (`Shape`): `log_memory`, `log_bytecode`, `table_rows`. -/
structure Shape where
  logMemory : Nat
  logBytecode : Nat
  tableRows : List Nat
  deriving Inhabited, DecidableEq

end Spec.Pi1

end
