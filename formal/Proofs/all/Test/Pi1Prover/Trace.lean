module

public import Test.Pi1Prover.Dump

/-!
# π1's prover against the Rust: the Trace phase

STUB(WP-π1c): the phase's checks against the dump.
-/

@[expose] public section

namespace Pi1Prover.TracePhase

/-- The phase's checks; `true` if all hold. STUB. -/
def check (_d : Dump) : IO Bool := do
  IO.println "skip Trace: not yet written"
  pure true

end Pi1Prover.TracePhase

end
