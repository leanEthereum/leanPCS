-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q): `HonestClaims5` at the deployed degenerate sets, from the evaluated check
-- `WiringCheck5` and `HonestIface` (the honest second message consistent; `HonestQ5.lean`).
import Completeness5.BadS
import Completeness5.ReadW
import Completeness5.ReadT
import Completeness5.Scalars
import Soundness5.SigmaEq

/-!
# The honest claims at the deployed degenerate sets

**`honestClaims5_deployed`**: `HonestClaims5 alphaBad (badS alphaBad)` from `WiringCheck5` and `HonestIface`; with
`card_alphaBad_le` (`|alphaBad| ≤ 2^24 + 4`, `Bad.lean`) and `card_badS_le` (`|badS alphaBad α| ≤ 5 · 2^23 + 12`,
`BadS.lean`). The padded wirings agree by Soundness5's kernel proof (`paddedSigma_agree`).
-/

set_option autoImplicit false

namespace PcsQuotient5.C5

theorem indexIface : IndexIface := indexIface_of (paddedSigmaAgrees_of paddedSigma_agree)

/-- **The honest tables satisfy the claims off `alphaBad` and `badS alphaBad`**, given `WiringCheck5` and the honest
second message's consistency (`HonestIface`). -/
theorem honestClaims5_deployed (hW : WiringCheck5) (hH : HonestIface) : HonestClaims5 alphaBad (badS alphaBad) :=
  honestClaims5_of indexIface hH scalarIface valsIface readWIface readIndexIface readTIface alphaBad
    (not_badAlpha hW)

end PcsQuotient5.C5

/-- info: 'PcsQuotient5.C5.honestClaims5_deployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.C5.honestClaims5_deployed
