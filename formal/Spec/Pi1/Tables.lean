module

public import Spec.Pi1.Domain

/-!
# π1: commitments and columns

`crates/leanvm/univariate/src/claims.rs`: the three commitments and their columns.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Pi1

/-- π1's commitments (`claims::Commitment`). -/
inductive Commitment where
  | c1
  | c2
  | setup
  deriving Inhabited, DecidableEq

/-- A column of a commitment (`claims::Column`). STUB(WP-S3) -/
structure Column where
  commitment : Commitment
  index : Nat
  deriving Inhabited, DecidableEq

end Spec.Pi1

end
