module

public import Spec.Membership.Transcript

/-!
# Membership: the verifier

`crates/membership/quotient/src/v5z/verifier.rs`: the label `membership-v5d ‖ index ‖ resolved claim`, the reduction
to three claims (on `W`, the index, `T`) and the revealed values `X, C, V + Y`; the PIOP contract's function on
`claim ‖ transcript` (346 bytes), which returns `pcs_statement` of the three claims.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Membership

open LeanVM.Parameters

/-- The transcript's name (`v5z::NAME`). -/
def name : Bytes := ascii "membership-v5d"

/-- The rows supported (`MIN_LOG_ROWS`, `MAX_LOG_ROWS`). -/
def minLogRows : Nat := 14
def maxLogRows : Nat := 22

/-- **A claim** on a commitment: a point and a value. -/
structure Claim where
  point : List E
  value : E
  deriving Inhabited

/-- The commitments a proof names. -/
structure Commitments where
  witness : LeanPcs.Commitment
  table : LeanPcs.Commitment
  deriving Inhabited

/-- A proof's three claims: on `W`, on the index, on `T`. -/
structure Claims where
  witness : Claim
  wiring : Claim
  copy : Claim
  deriving Inhabited

/-- **What the reduction leaves** (`Reduced`): the roots' scalars, the out-of-domain answers, the three claims and the
revealed values `X, C, V + Y`. -/
structure Reduced where
  roots : (E × E) × (E × E)
  oods : E × E
  claims : Claims
  revealed : E × E × E
  deriving Inhabited

/-- The label (`verifier::label`). STUB(WP-S2) -/
opaque label (index : LeanPcs.Commitment) (statement : Statement) : Bytes

/-- The reduction on a proof's bytes (`verifier::reduce`). STUB(WP-S2) -/
opaque reduce (index : LeanPcs.Commitment) (statement : Statement) (proof : Bytes) (logRows : Nat) : Option Reduced

/-- The verifier down to the commitments and the three claims (`verifier::verify`). STUB(WP-S2) -/
opaque verify (index : LeanPcs.Commitment) (statement : Statement) (proof : Bytes) (logRows : Nat) :
    Option (Commitments × Claims)

/-- The three claims' bytes, in order `W`, index, `T` (`Claims::pcs_claims`). STUB(WP-S2) -/
opaque Claims.pcsClaims (claims : Claims) (index : LeanPcs.Commitment) (commitments : Commitments) : List Bytes

/-- **The PIOP contract's function**: on `claim ‖ transcript`, the statement `pcs_statement` of the three claims, or
`none`. STUB(WP-S2) -/
opaque verifyFrame (input : Bytes) : Option Bytes

end Spec.Membership

end
