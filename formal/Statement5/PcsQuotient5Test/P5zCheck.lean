-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import PcsQuotient5.Half

/-!
# `membership-p5z-check`: the deployed pole condition, evaluated

`PcsQuotient5.P5zChecked`: `peel` on the membership circuit's padded wiring (`2^22` rows), compiled. Prints the
peeling's counts (`half::peel`'s: 4,194,315 terms, all resolved, 315,690 at double poles) and exits `0` when it is
complete.
-/

open PcsQuotient PcsQuotient5

def main : IO UInt32 := do
  let sigma := paddedSigma (membership 22)
  let p := peel sigma
  IO.println s!"terms {p.terms}, resolved {p.resolved}, at double poles {p.atDoublePoles}, unseeded {seeded sigma}"
  IO.println s!"P5zChecked: {p.complete}"
  return if p.complete then 0 else 1
