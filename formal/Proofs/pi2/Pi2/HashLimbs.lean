-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import LeanPCS.Spec.Pi2.Stream

/-!
# A claim hash's five scalars

`hashLimbs`: the five scalars π2's verifier reads of a claim hash (`Spec.Pi2`'s `readPublic`, `.hash`: eight bytes
each, big-endian), which the soundness proof (`Pi2.Sound`) and the contract's replay (`Pi2.Contract`) share.
-/

open LeanPCS

@[expose] public section

namespace Pi2

open Spec Spec.Pi2 Spec.Field

/-- A claim hash's five scalars, as π2's verifier reads them (`readPublic`'s `.hash`). -/
def hashLimbs (b : Bytes) : List E := (List.range 5).map fun k ↦ ofK (beK (slice b (8 * k) (8 * k + 8)))

end Pi2

end
