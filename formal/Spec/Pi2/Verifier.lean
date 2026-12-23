module

public import Spec.Pi2.VerifierSpec
public import Spec.Frame.Frame

/-!
# π2v10: the verifier

`crates/leanvm/rec/src/pi2/verifier.rs`: the transcript over the resolved claim, π1's three claim hashes first, then
π2's stream; the fold by values (D8t, `reduce`) or by sumcheck (S32, `reduceSumcheck`, `σ(t)` solved from the last
round); the claims and the statement returned.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Pi2

open LeanVM.Parameters

/-- **The fold**: by the fold values (D8t) or by a sumcheck (S32) (`Fold`). -/
inductive Fold where
  | values
  | sumcheck
  deriving Inhabited, DecidableEq

/-- The transcript's name (`NAME`). -/
def name : Bytes := ascii "leanvm-rec-pi2v10"

/-- The transcript's name with the sumcheck fold (`NAME_SUMCHECK`). -/
def nameSumcheck : Bytes := ascii "leanvm-rec-pi2v10-sumcheck"

/-- The fold's transcript name. -/
def Fold.name : Fold → Bytes
  | .values => Spec.Pi2.name
  | .sumcheck => nameSumcheck

/-- The fold's row width: D8t's rows of 8, S32's of 32. -/
def Fold.rows : Fold → Rows
  | .values => .eight
  | .sumcheck => .thirtyTwo

/-- π2's own claims: three (`CLAIMS`), four with the sumcheck fold (`W` twice). -/
def Fold.ownClaims : Fold → Nat
  | .values => 3
  | .sumcheck => 4

/-- **What the reduction leaves**: π1's three claim hashes, π2's commitments and own claims. STUB(WP-S4) -/
structure Reduced where
  pi1ClaimHashes : List Bytes
  commitments : List LeanPcs.Commitment
  claims : List Bytes
  deriving Inhabited

/-- The verifier with the fold values (D8t's, `reduce`). STUB(WP-S4) -/
opaque reduce (spec : VerifierSpec) (setup : LeanPcs.Commitment) (claim : Frame.ResolvedClaim) (transcript : Bytes) :
    Option Reduced

/-- The verifier with the sumcheck fold (S32's, `reduce_sumcheck`). STUB(WP-S4) -/
opaque reduceSumcheck (spec : VerifierSpec) (setup : LeanPcs.Commitment) (claim : Frame.ResolvedClaim)
    (transcript : Bytes) : Option Reduced

/-- The verifier of a fold. -/
def reduceWith : Fold → VerifierSpec → LeanPcs.Commitment → Frame.ResolvedClaim → Bytes → Option Reduced
  | .values => reduce
  | .sumcheck => reduceSumcheck

/-- The statement a reduction returns: `pcs_statement` of π1's claims' hashes and π2's claims. STUB(WP-S4) -/
opaque Reduced.statement (reduced : Reduced) : Bytes

/-- **The PIOP contract's function** of a fold at the deployment: on `claim ‖ transcript`, the statement, or `none`.
STUB(WP-S4) -/
opaque verifyFrame (fold : Fold) (input : Bytes) : Option Bytes

end Spec.Pi2

end
