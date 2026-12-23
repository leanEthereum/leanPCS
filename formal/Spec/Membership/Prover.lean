module

public import Spec.Membership.Verifier
public import Spec.Chacha
public import Spec.Schemes.LeanPcsProver

/-!
# Membership: the honest prover

`crates/membership/quotient/src/v5z/prover.rs`: the coins (ChaCha12 under the KDF), the cells, the padding rows, the
masks; the commitments and openings by leanPCS's prover.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Membership

open LeanVM.Parameters

/-- **A proof**: the frame's transcript, and each claim's bytes with its opening. -/
structure Proof where
  transcript : Bytes
  openings : List (Bytes × Bytes)
  deriving Inhabited

/-- The honest prover on a 32-byte OS seed (`prove`). STUB(WP-S2) -/
opaque prove (index : Index) (statement : Statement) (witness : Witness) (seed : Bytes) : Option Proof

end Spec.Membership

end
