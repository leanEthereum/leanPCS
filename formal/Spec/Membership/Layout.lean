module

public import Spec.Membership.Index

/-!
# Membership: the pruned masked layouts

`crates/pcs_claim/src/mask.rs`, `crates/membership/quotient/src/v5z/layout.rs`: `W` in the `h, a` layout (`2^26`
words, 42 of 64 lanes masked) and `T` in the kernel layout with partner lanes (`2^28`, 35 lanes, masks at `r = 9`);
a claim on the data is a claim on the table at the embedded point.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Membership

open LeanVM.Parameters

/-- **A masked layout**: the data's and the table's variables, the masked lanes. STUB(WP-S2) -/
structure MaskedLayout where
  dataVars : Nat
  tableVars : Nat
  maskedLanes : List Nat
  deriving Inhabited

/-- `T`'s mask rounds (`r = 9`). -/
def tMaskRounds : Nat := 9

/-- `W`'s layout. STUB(WP-S2) -/
opaque wLayout : MaskedLayout

/-- `T`'s layout. STUB(WP-S2) -/
opaque tLayout : MaskedLayout

/-- The table of data and masks. STUB(WP-S2) -/
opaque MaskedLayout.embed (layout : MaskedLayout) (data masks : Array K) : Array K

/-- The table's point of a point of the data (`embed_point`). STUB(WP-S2) -/
opaque MaskedLayout.embedPoint (layout : MaskedLayout) (point : List E) : List E

end Spec.Membership

end
