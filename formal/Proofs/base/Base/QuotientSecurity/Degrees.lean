-- Ported from b928045d:formal/legacy/QuotientSecurity/Degrees.lean: leanVM module style, imports renamed to `Base.*`,
-- declarations unchanged. Its origin, as the legacy header gave it:
-- Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6,
-- file formal/quotient/QuotientSecurity/Degrees.lean. MIT OR Apache-2.0; see AGENTS.md.
module

public import Base.QuotientSecurity.Protocol

@[expose] public section

/-!
# The degree of the two identities

A table has a size, so the polynomials of the messages have bounded degrees, and so do the two
identities: this is what the second challenge's error is counted in.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace QuotientSecurity

variable {F : Type*} [Field F] [DecidableEq F] (P : Params F)

namespace Params

/-- Bounds on the degrees of the fixed polynomials and of what the two messages hold. -/
structure Bounds where
  /-- The four row polynomials of the first message. -/
  witness : ℕ
  /-- The five polynomials of the second message. -/
  quotient : ℕ
  /-- The wiring polynomial, the public weight, and the two vanishing polynomials. -/
  sigma : ℕ
  pub : ℕ
  cells : ℕ
  rows : ℕ
  hSigma : P.sigmaPoly.natDegree ≤ sigma
  hPub : ∀ γ, (P.pub γ).natDegree ≤ pub
  hCells : P.vCells.natDegree ≤ cells
  hRows : P.vRows.natDegree ≤ rows

variable {P} (B : P.Bounds)

end Params

end QuotientSecurity

end
