module

public import Spec.Membership.Half

/-!
# Membership: the index

`crates/membership/quotient/src/v5z/index.rs`: the index tables `σ_u`, `σ_v` and their commitment, a constant of the
contract.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Membership

open LeanVM.Parameters

/-- **The index**: the wiring's tables. STUB(WP-S2) -/
structure Index where
  sigmaU : Array K
  sigmaV : Array K
  deriving Inhabited

/-- The index of a circuit (`Index::new`). STUB(WP-S2) -/
opaque Index.of (circuit : Circuit) : Index

/-- The index's commitment (`Index::commitment`), a constant of the deployed contract. STUB(WP-S2) -/
opaque indexCommitment (index : Index) : LeanPcs.Commitment

end Spec.Membership

end
