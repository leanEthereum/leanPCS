-- Ported from b928045d:formal/legacy/QuotientSecurity/RoundOne.lean: leanVM module style, imports renamed to `Base.*`,
-- declarations unchanged. Its origin, as the legacy header gave it:
-- Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6,
-- file formal/quotient/QuotientSecurity/RoundOne.lean. MIT OR Apache-2.0; see AGENTS.md.
module

public import Base.QuotientSecurity.Protocol
public import Mathlib

@[expose] public section

/-!
# The first challenge

If the cells of the first message do not satisfy the relation, few triples `(α, β, γ)` admit a
consistent second message: at most `(4 N + words) q^2`.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace QuotientSecurity

variable {F : Type*} [Field F] [DecidableEq F] [CharP F 2] [Fintype F] (P : Params F)

namespace Params

/-- The number of cells. -/
abbrev nCells : ℕ := Fintype.card (P.T × Fin 4)

end Params

end QuotientSecurity

end
