module

public import Test.Pi1Prover.Dump

/-!
# π1's prover against the Rust: the Batch phase

STUB(WP-π1c): the phase's checks against the dump.
-/

@[expose] public section

namespace Pi1Prover.BatchPhase

/-- The phase's checks; `true` if all hold. STUB. -/
def check (_d : Dump) : IO Bool := do
  IO.println "skip Batch: not yet written"
  pure true

end Pi1Prover.BatchPhase

end
