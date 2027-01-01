module

public import Membership.Completeness.Wiring
public import Test.Fast.Membership

/-!
# The evaluated check `wiringCheck`

`lake exe eip-check-wiring` evaluates `Membership.Completeness.wiringCheck`, the hypothesis `wiring` of
`EipFormal.MembershipHypotheses` (membership's completeness and zero knowledge): `Index::new`'s second check on the
deployed index (`deployedIndex`, the membership circuit at `2^22` rows), the `b` correction's denominator
`d₀ + d₁ α + d₂ α²` (`Spec.Membership.Index.bDenominator`) not the zero polynomial. It evaluates `check`, which is
`wiringCheck` by definition (`check_eq`), compiled here with the fast forms of `Test/Fast/Membership.lean`; it prints
the denominator's coefficients and exits `0` exactly when `wiringCheck = true`.
-/

open LeanPCS

open Spec Spec.Membership Spec.Field

/-- `wiringCheck`'s body on the denominator. -/
def check (d : K × K × K) : Bool := d.1 != 0 || d.2.1 != 0 || d.2.2 != 0

/-- The runner's check is `wiringCheck`. -/
theorem check_eq : check (deployedIndex ()).bDenominator = Membership.Completeness.wiringCheck := rfl

public def main : IO UInt32 := do
  let d := (deployedIndex ()).bDenominator
  IO.println s!"the b correction's denominator: d0 = {d.1.lane}, d1 = {d.2.1.lane}, d2 = {d.2.2.lane}"
  let ok := check d
  IO.println s!"wiringCheck: {if ok then "true" else "FALSE"}"
  return if ok then 0 else 1
