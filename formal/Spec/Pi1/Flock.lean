module

public import Spec.Pi1.Transcript

/-!
# π1: Flock's verifier

Flock's verifier on the Keccak-f block (`crates/leanvm/statement`'s Flock verifier, `leanvm/flock`).

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters

/-- Flock's reduction: its claims on the block's columns, or `none`. STUB(WP-S3) -/
opaque flockReduce (shape : Shape) (channel : KeccakChannel) : Option (List (Column × List E × E) × KeccakChannel)

end Spec.Pi1

end
