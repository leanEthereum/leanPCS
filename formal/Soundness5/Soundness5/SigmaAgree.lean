-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-M): the two transcriptions of v5z's padded wiring, tied by an evaluated check.
import PcsQuotient5.Half
import Kc5Circuit.Padded

/-!
# The two padded wirings agree (evaluated)

v5z's padded wiring (`half::padded_sigma`) is transcribed twice: `PcsQuotient5.paddedSigma` (`Statement5`, the Rust's
loop: each padding cell spliced out of its cycle, then fixed), which `HalfCircuit.of` and so the Statement's prover
use, and `Kc5Circuit.paddedSigma` (the Statement's `wiring` of the rows with the padding rows free), on which
`Kc5Deployed.deployedParams5`, its pole condition and the soundness theorem's index are built. Each is
differential-tested against the Rust. **`PaddedSigmaAgree`** says they are equal on the deployed circuit; the kernel
cannot evaluate it (`2^24` entries), `lake exe membership-sigma-agree` does (compiled). It is also **proved**, by
program reasoning on the loop, for any circuit whose used rows read only used rows (`SigmaEq.paddedSigma_eq`,
`SigmaEq.lean`; the deployed instance `PcsQuotient5.paddedSigmaAgree`, `SigmaEqEnd.lean`): the evaluated run is a
cross-check, no theorem rests on it.
-/

namespace PcsQuotient5

open PcsQuotient

/-- **The two padded wirings of the deployed circuit are equal.** -/
def PaddedSigmaAgree : Prop := paddedSigma (membership 22) = Kc5Circuit.paddedSigma (membership 22)

instance : Decidable PaddedSigmaAgree := inferInstanceAs (Decidable (_ = _))

end PcsQuotient5
