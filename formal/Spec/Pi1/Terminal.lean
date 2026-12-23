module

public import Spec.Pi1.Flock

/-!
# π1: the Keccak-f block's terminal

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters

/-- The terminal check of the Keccak-f block at the final point. STUB(WP-S3) -/
opaque terminal (point : List E) (values : List E) : Bool

end Spec.Pi1

end
