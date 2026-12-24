module

public import Spec.Membership.Index
public import Test.Fast.Membership

/-!
# The evaluated check `wiringCheck`

`lake exe eip-check-wiring` evaluates `Index::new`'s second check on the deployed index (`deployedIndex`, the
membership circuit at `2^22` rows): the `b` correction's denominator `d₀ + d₁ α + d₂ α²`
(`Spec.Membership.Index.bDenominator`) is not the zero polynomial. That is the Bool
`Membership.Completeness.wiringCheck`, the hypothesis of membership's completeness
(`Membership.Completeness.completeness_of_needs`): it exits `0` exactly when `wiringCheck = true`.
-/

open Spec Spec.Membership

public def main : IO UInt32 := do
  let d := deployedIndex.bDenominator
  let ok := d.1 != 0 || d.2.1 != 0 || d.2.2 != 0
  IO.println s!"the b correction's denominator: d0 = {d.1.lane}, d1 = {d.2.1.lane}, d2 = {d.2.2.lane}"
  IO.println s!"wiringCheck: {if ok then "true" else "FALSE"}"
  return if ok then 0 else 1
