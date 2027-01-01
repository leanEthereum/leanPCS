module

public import LeanPCS.Spec.Membership.Index

/-!
# Completeness: the evaluated check `wiringCheck`

`Index::new`'s second check on the deployed index, the hypothesis of membership's completeness and zero knowledge: the
`b` correction's denominator `d₀ + d₁ α + d₂ α²` (`Spec.Membership.Index.bDenominator`) is not the zero polynomial.
Alone in its module, so that `lake exe eip-check-wiring` evaluates this definition and compiles no proof module.
-/

open LeanPCS

@[expose] public section

namespace Membership.Completeness

open Spec.Membership

/-- **The evaluated check** (`Index::new`'s second check): the `b` correction's denominator `d₀ + d₁ α + d₂ α²` is not
the zero polynomial. Evaluated by `lake exe eip-check-wiring`, which compiles its body (`check_eq`): no code here, so
that no program importing this module evaluates it, with the statement's slow forms, when it starts. -/
noncomputable def wiringCheck : Bool :=
  let d := (deployedIndex ()).bDenominator
  d.1 != 0 || d.2.1 != 0 || d.2.2 != 0

end Membership.Completeness

end
