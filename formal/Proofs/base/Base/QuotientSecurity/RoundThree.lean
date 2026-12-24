-- Ported from b928045d:formal/legacy/QuotientSecurity/RoundThree.lean: leanVM module style, imports renamed to `Base.*`,
-- declarations unchanged. Its origin, as the legacy header gave it:
-- Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6,
-- file formal/quotient/QuotientSecurity/RoundThree.lean. MIT OR Apache-2.0; see AGENTS.md.
module

public import Base.QuotientSecurity.Protocol

@[expose] public section

/-!
# The third challenge

If the identities do not hold at `t`, then whatever five values the prover sends, the verifier's
claims are true for at most three `ρ`.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace QuotientSecurity

variable {F : Type*} [Field F] [DecidableEq F] [CharP F 2] [Fintype F] (P : Params F)

namespace Params

/-- The four values an honest prover sends at `t`. -/
noncomputable def opened (g : Witness F) (t : F) : Fin 4 → F :=
  fun j => ((g j).comp rowPoly).eval t

end Params

end QuotientSecurity

end
