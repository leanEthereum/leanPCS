module

public import Spec.Evm.Graph

/-!
# Running a graph

A PIOP contract in EIP-8141's pure context: the graph run on the calldata `claim ‖ transcript`; it returns the 40-byte
statement or reverts (`none`). The contract's bytecode computes this function (`crates/evm_link`'s assembler, trusted
by tests).

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Evm

/-- **The outcome** of a call: it returns data or reverts. -/
inductive Outcome where
  | revert
  | returned (data : Bytes)
  deriving Inhabited, DecidableEq

/-- **The graph run on calldata**: `some statement` if every check passes (input length, zero and nonzero values),
`none` (revert) otherwise. STUB(WP-S1) -/
opaque run (graph : Graph) (calldata : Bytes) : Option Bytes

/-- The outcome of a call of the contract of `graph` (`run`). -/
def call (graph : Graph) (calldata : Bytes) : Outcome :=
  match run graph calldata with
  | some data => .returned data
  | none => .revert

end Spec.Evm

end
