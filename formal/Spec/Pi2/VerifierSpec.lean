module

public import Spec.Pi2.Compile

/-!
# π2: the verifier's view of a circuit

`crates/leanvm/rec/src/pi2/verifier.rs`'s `Spec::of`: groups, indicator runs, port terms, κ terms (none in D8t), the
stacks' variables.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Pi2

/-- **The verifier's view** of a circuit. STUB(WP-S4) -/
structure VerifierSpec where
  logPositions : Nat
  groups : List (List Nat)
  deriving Inhabited

/-- The view of a circuit (`Spec::of`). STUB(WP-S4) -/
opaque VerifierSpec.of (circuit : Circuit) : VerifierSpec

/-- The stacks' variables (`stack_vars`). STUB(WP-S4) -/
opaque stackVars (logN : Nat) : Nat × Nat × Nat

end Spec.Pi2

end
