module

public import Spec.Pi1.Verifier
public import Spec.Evm.Graph

/-!
# π1: the recorded verifier

The verifier is generic over a scalar; on the recording scalar it records the graph π2's circuit is compiled from
(`contract::record_verifier`).

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Pi1

/-- π1-rec4's recorded graph at a shape and a setup commitment (`record_verifier_with`). STUB(WP-S3) -/
opaque record (shape : Shape) (setup : LeanPcs.Commitment) : Evm.Graph

end Spec.Pi1

end
