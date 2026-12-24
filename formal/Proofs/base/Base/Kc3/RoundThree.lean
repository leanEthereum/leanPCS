-- Ported from b928045d:formal/legacy/Kc3/RoundThree.lean: leanVM module style, imports renamed to `Base.*`,
-- declarations unchanged. Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- The third challenge, in the style of `formal/QuotientSecurity/RoundThree.lean` (adapted from leanVM, branch
-- PCS-openings-aggregation, commit 651453c6).
module

public import Base.Kc3.RoundTwo
public import Base.Kc3.Conic

@[expose] public section

/-!
# The third challenge

If the identity does not hold at `t`, the verifier's claims hold for at most three `ρ` whatever the prover sends
(`card_round3_le`): with the row's true values and the true `next`, the copy claim **is** the identity at `t`
(`consistentAt_of_accepts`), so it fails for every `ρ`; with another `next` the wiring claim fails; with other
values the witness claim, on the row polynomials' conic, passes for at most two `ρ` (`Conic.lean`).
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Kc3

open QuotientSecurity QuotientSecurity.Params

variable {F : Type*} [Field F] [DecidableEq F] [CharP F 2] (P : Params F)

namespace Params

/-- The four values an honest prover's row polynomials take at `t`. -/
noncomputable def opened (g : Witness F) (t : F) : Fin 4 → F := fun j => ((g j).comp rowPoly).eval t

variable [Fintype F]

end Params

end Kc3

end
