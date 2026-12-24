-- Ported from b928045d:formal/legacy/Kc3/Cells.lean: leanVM module style, imports renamed to `Base.*`,
-- declarations unchanged. Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `formal/QuotientSecurity/Cells.lean` (itself from leanVM, branch PCS-openings-aggregation, commit
-- 651453c6) to `Kc3.Params`.
module

public import Base.Kc3.Protocol

@[expose] public section

/-!
# The polynomials on the cells

`Kc3`'s polynomials read on the cells: a row is the same at its four cells (`rowPoly_eval_shift`), so the cells'
polynomial at a cell is that cell's value (`cellPoly_zero_eval_pt`); the denominators there; the two cofactors
`Z / Z_R` and `Z / Z_P` vanish on every cell but a row's first, resp. a pinned one; the pins' interpolant takes the
statement at the pins; and so `Z g` at a cell (`errAt`) is a nonzero multiple of the gate's error at a row's first
cell, of the pin's error at a pinned cell, and zero elsewhere.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Kc3

open QuotientSecurity QuotientSecurity.Params

variable {F : Type*} [Field F] [DecidableEq F] [CharP F 2] (P : Params F)

namespace Params

theorem pinPt_injective : Function.Injective P.pinPt := by
  intro k l h
  have := P.pt_injective h
  exact P.pins.injective (congrArg Prod.fst this)

/-- The pins' interpolant takes the statement at the pins. -/
theorem pinPoly_eval_pin (stmt : Stmt F) (k : Fin pinCount) : (P.pinPoly stmt).eval (P.pinPt k) = stmt k :=
  Lagrange.eval_interpolate_at_node _ P.pinPt_injective.injOn (Finset.mem_univ k)

end Params

end Kc3

end
