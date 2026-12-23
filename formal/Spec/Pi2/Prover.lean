module

public import Spec.Pi2.Verifier
public import Spec.Schemes.LeanPcsProver

/-!
# π2v10: the honest prover

`crates/leanvm/rec/src/pi2/prover.rs`, for completeness.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Pi2

/-- **A proof**: the transcript, and each own claim's bytes with its opening. -/
structure Proof where
  transcript : Bytes
  openings : List (Bytes × Bytes)
  deriving Inhabited

/-- The honest prover of a fold on π1's proof (its public input and stream). STUB(WP-RC) -/
opaque prove (fold : Fold) (circuit : Circuit) (publicInput pi1Stream : Bytes) : Option Proof

end Spec.Pi2

end
