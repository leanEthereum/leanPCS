module

public import Spec.Membership.Layout

/-!
# Membership: the transcript

`crates/membership/quotient/src/transcript.rs`: the 256-bit Keccak-256 chain over the label and the proof's scalars,
and a root's two scalars (`root_halves`).

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Membership

open LeanVM.Parameters

/-- **The chain**: its state, the proof's bytes left. STUB(WP-S2) -/
structure Chain where
  state : Bytes
  rest : Bytes
  deriving Inhabited

/-- The chain started on a label, reading `proof` (`VerifierChain::new`). STUB(WP-S2) -/
opaque Chain.init (label proof : Bytes) : Chain

/-- Read a scalar of the proof and absorb it. STUB(WP-S2) -/
opaque Chain.read (chain : Chain) : Option (E × Chain)

/-- Draw a challenge. STUB(WP-S2) -/
opaque Chain.challenge (chain : Chain) : E × Chain

/-- A 40-byte root as two scalars (`root_halves`). STUB(WP-S2) -/
opaque rootHalves (root : LeanPcs.Digest320) : E × E

end Spec.Membership

end
