module

public import Spec.Pi1.Shape

/-!
# π1: the domain

`crates/leanvm/univariate/src/domain.rs`.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters

/-- The constraint quotient's domain, as a power of two (`Shape::quotient_bits`). STUB(WP-S3) -/
opaque quotientBits (shape : Shape) : Nat

/-- The domain's point of index `i`. STUB(WP-S3) -/
opaque point (shape : Shape) (i : Nat) : E

end Spec.Pi1

end
