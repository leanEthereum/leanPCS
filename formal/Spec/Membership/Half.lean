module

public import Spec.Membership.Circuit

/-!
# Membership: the half domain

`crates/membership/quotient/src/half.rs`: v5c's placement of the cells on the half domain (`cell_at`), the padded
wiring `σ` and the peeling of the copy argument.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Membership

open LeanVM.Parameters

/-- The position of cell `col` of row `row` on the half domain (`half::cell_at`). STUB(WP-S2) -/
opaque cellAt (logRows row col : Nat) : Nat

/-- The padded wiring: `σ` with the padding rows' cells (`half::padded_sigma`). STUB(WP-S2) -/
opaque paddedSigma (circuit : Circuit) : Array Nat

/-- The peeling order of the copy argument's cycles. STUB(WP-S2) -/
opaque peel (circuit : Circuit) : List Nat

end Spec.Membership

end
