module

public import Spec.Pi1.Terminal
public import Spec.Frame.Frame

/-!
# π1-rec4: the verifier

`crates/leanvm/univariate/src/verifier.rs` (`reduce`, variant `KECCAK_REC4`) and `contract.rs`
(`expected_claims`): the stream reduced to three leanPCS claims (on `C1`, `C2` and the setup).

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters

/-- The contract's name (`contract::NAME`). -/
def name : Bytes := ascii "leanVM-univar-v1"

/-- **What the reduction leaves**: the roots read, and one claim a commitment. STUB(WP-S3) -/
structure Reduced where
  roots : List LeanPcs.Digest320
  claims : List (Commitment × List E × E)
  deriving Inhabited

/-- **π1-rec4's verifier** down to its claims (`reduce` at `KECCAK_REC4`, the wide draws). STUB(WP-S3) -/
opaque reduceWithK4 (shape : Shape) (iv publicInput stream : Bytes) : Option Reduced

/-- The three claims' bytes (`contract::expected_claims`). STUB(WP-S3) -/
opaque claims (shape : Shape) (setup : LeanPcs.Commitment) (reduced : Reduced) : List Bytes

/-- The contract's IV (`contract_iv`). STUB(WP-S3) -/
opaque contractIv (shape : Shape) (programIv : Bytes) (setup : LeanPcs.Commitment) : Bytes

end Spec.Pi1

end
