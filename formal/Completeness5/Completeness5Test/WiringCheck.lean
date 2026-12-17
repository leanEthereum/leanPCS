-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q): the runner of v5z's completeness checks, in the style of
-- `formal/Statement/PcsQuotientTest/WiringCheck.lean`.
import Completeness5.Check

/-!
# `lake exe membership-v5z-wiring-check`

Evaluates `PcsQuotient5.C5.wiringCheck5B` on the deployed half circuit (the `b` correction's denominator, a nonzero
quadratic in `α`: `Completeness5.Bad`'s `WiringCheck5`) and `PcsQuotient5.C5.paddedSigmaB` (the prover's padded
wiring is WP-K1's: `Completeness5.Bad`'s `PaddedSigmaCheck`), prints the coefficients, and exits with `1` if either
fails. Not part of the proofs.
-/

open PcsQuotient PcsQuotient5 PcsQuotient5.C5

def main : IO UInt32 := do
  let c := HalfCircuit.of (membership 22)
  let cs := (List.range 5).map fun k ↦ (ddCoef c k).lane
  let top := (c.sigmaCoeffs.1.getD (2 ^ 23 - 1) 0 * c.sigmaCoeffs.2.getD (2 ^ 23 - 1) 0).lane
  IO.println s!"c_0..c_4 = {cs}, c_u c_v = {top}"
  let w := wiringCheck5B c
  IO.println s!"wiringCheck5B = {w}"
  let p := paddedSigmaB
  IO.println s!"paddedSigmaB = {p}"
  return if w && p then 0 else 1
