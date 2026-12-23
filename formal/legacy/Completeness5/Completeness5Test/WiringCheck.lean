-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q): the runner of v5z's completeness checks, in the style of
-- `formal/Statement/PcsQuotientTest/WiringCheck.lean`.
import Completeness5.Check

/-!
# `lake exe membership-v5z-wiring-check`

Evaluates `PcsQuotient5.C5.wiringCheck5B` on the deployed half circuit (the `b` correction's denominator, a nonzero
quadratic in `α`: `Completeness5.Bad`'s `WiringCheck5`; v5c: `D_v = (α + y + 1 + γ)(α + σ_v)`, `σ_v` the successor's
label of the `ṽ`-cell at `y + 1`), prints the coefficients, and exits with `1` if it fails.
Not part of the proofs.
-/

open PcsQuotient PcsQuotient5 PcsQuotient5.C5

def main : IO UInt32 := do
  let c := HalfCircuit.of (membership5 22)
  let s := sigArrs c
  let cs := (List.range 5).map fun k ↦ (ddCoefWith s.1 s.2 k).lane
  IO.println s!"c_0..c_4 = {cs}"
  let w := wiringCheck5B c
  IO.println s!"wiringCheck5B = {w}"
  return if w then 0 else 1
