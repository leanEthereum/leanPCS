-- Ported from b928045d:formal/legacy/QuotientSecurity/Completeness.lean: leanVM module style, imports renamed to `Base.*`,
-- declarations unchanged. Its origin, as the legacy header gave it:
-- Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6,
-- file formal/quotient/QuotientSecurity/Completeness.lean. MIT OR Apache-2.0; see AGENTS.md.
module

public import Base.QuotientSecurity.Protocol

@[expose] public section

/-!
# Completeness

The honest second message exists and is consistent with the first, and then the verifier's four
claims are true at every challenge it does not reject. So for an honest prover the verdict is a
function of the challenges and of the five values sent: this is what lets a simulator give it.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace QuotientSecurity

variable {F : Type*} [Field F] [DecidableEq F] [CharP F 2] [Fintype F]

variable (P : Params F)

namespace Params

variable {P}

end Params

end QuotientSecurity

end
