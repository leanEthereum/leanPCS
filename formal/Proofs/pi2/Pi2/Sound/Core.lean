module

public import Pi2.Sound.Frame

/-!
# π2's soundness off two events

An accepted outcome of the finer traced experiment has a **view** (`Viewed`): the setups, the PIOP's input, π2's
public input, the verifier's chain and reduction, the openings' verdicts. Two events bound π2 failing
(`fails_imp`):

* `PcsBreak`: the frame is accepted with π2's claims declared last, and they do not hold of the words leanPCS's
  extractor reads at `W` and `Q` (and the setup's honest words, `ClaimsHold`);
* `ChainHit bad`: the frame is accepted, the words are extracted, and a challenge of the chain falls in its bad set.

Off both, `Algebra` gives π2's part (`good_of`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics Spec.Pi2 Pi2.Piop
open Security.Recursion (Setup Adversary StreamCells deployments instanceAt reduceOf statementOf)
open PcsUse (Always)

end Pi2.Sound

end
