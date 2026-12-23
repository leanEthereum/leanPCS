module

public import Spec.KeccakVm.Holds

/-!
# π1: the shape

`crates/leanvm/univariate/src/verifier.rs`'s `Shape`: the sizes a contract is built for.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Pi1

/-- **A shape** (`Shape`): the memory and bytecode sizes, each table's rows. -/
structure Shape where
  logMemory : Nat
  logBytecode : Nat
  tableRows : List Nat
  deriving Inhabited, DecidableEq

end Spec.Pi1

end
