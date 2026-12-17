-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-M): `accepts_of_claims5` at the deployed index.
import PcsBridge5.Accepts
import PcsBridge5.Index
import PcsBridge5.CellsRead

/-!
# The bridge at the deployed index

**`accepts_of_claims5_deployed`**: `accepts_of_claims5` at `index5` (the committed wiring table's `σ_u, σ_v`), in the
form `Soundness5.claimsMatch5_of` takes (`hacc`).
-/

namespace PcsBridge5

open LeanVM.Parameters LeanVM.Protocol PcsQuotient5

/-- **The claims hold of tables only if `Kc5`'s verifier accepts their polynomials**, at the deployed index. -/
theorem accepts_of_claims5_deployed (stmt : PcsQuotient.Statement) (α s c0 c23 r : E) (vals : Fin 4 → E)
    (nU nV : E) (cl : PcsQuotient.Claims) (qW : Column 26) (qT : Column 28)
    (h : claimsAt5 22 stmt α s c0 c23 r vals nU nV = some cl)
    (hW : WhirBridge.Pcs.colEval qW cl.witness.point = cl.witness.value)
    (hσ : WhirBridge.Pcs.colEval wiringCol5 cl.wiring.point = cl.wiring.value)
    (hT : WhirBridge.Pcs.colEval qT cl.copy.point = cl.copy.value) :
    Kc5.Accepts5 y3 index5 (Kc5Deployed.stmtOf stmt) (readW5 qW).1 (readT5 qT).1 α s vals nU nV c0 c23 r :=
  accepts_of_claims5 index5 index5_sigmaU index5_sigmaV h qW qT hW hσ hT

end PcsBridge5
