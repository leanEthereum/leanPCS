module

public import Spec.Membership.Relation

/-!
# Membership: the circuit

`crates/membership/quotient/src/circuit.rs` (`circuit::membership`): one χ gate on bits, 3,878,615 of `2^22` rows,
the public values packed into eight pinned `K`-words.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Membership

open LeanVM.Parameters

/-- The deployed circuit's rows, as a power of two. -/
def logRows : Nat := 22

/-- The rows the deployed circuit uses (`usedR`). -/
def usedRows : Nat := 3878615

/-- **A circuit**: its size, its gates and wiring, its pinned words. STUB(WP-S2) -/
structure Circuit where
  logRows : Nat
  usedRows : Nat
  /-- The wiring, a permutation of the cells. STUB(WP-S2) -/
  sigma : Array Nat
  deriving Inhabited

/-- The membership circuit at `2^logRows` rows (`circuit::membership`). STUB(WP-S2) -/
opaque membership (logRows : Nat) : Circuit

/-- The circuit's honest cells of a witness for a statement. STUB(WP-S2) -/
opaque cells (circuit : Circuit) (statement : Statement) (witness : Witness) : Array K

end Spec.Membership

end
