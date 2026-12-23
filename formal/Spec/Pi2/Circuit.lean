module

public import Spec.Pi1.Record

/-!
# π2: the circuit

`crates/leanvm/rec/src/circuit`'s intermediate form: formulas, pairs, ports, reads, linear terms, the digest.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Pi2

open LeanVM.Parameters

/-- **The row width**: D8t's rows of 8 (`keccak8`) or S32's rows of 32 (`keccak32`). -/
inductive Rows where
  | eight
  | thirtyTwo
  deriving Inhabited, DecidableEq

/-- The row width's log. -/
def Rows.logWidth : Rows → Nat
  | .eight => 3
  | .thirtyTwo => 5

/-- **A compiled circuit**: its positions, row width, formulas, the copy pairs, the ports. STUB(WP-S4) -/
structure Circuit where
  rows : Rows
  logPositions : Nat
  usedPositions : Nat
  pairs : Array (Nat × Nat)
  deriving Inhabited

/-- The circuit's digest (the IV binds it). STUB(WP-S4) -/
opaque Circuit.digest (circuit : Circuit) : Bytes

end Spec.Pi2

end
