-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import Soundness5.Extractor
import Soundness5.Security
import Soundness5.VH
import Soundness5.VHDuplex
import Soundness5.VHCost
import Soundness5.Chain
import Soundness5.Setup
import Soundness5.DExp
import Soundness5.Verifier

/-!
# `Soundness5` (WP-M of `docs/LEAN_V5Z_PLAN.md`): v5z's knowledge soundness end to end

* `Extractor.lean`: v5z's extractor (`PcsQuotient5.extractor5`, computable).
* `Security.lean`: the setup, the verifier, the experiment, `KnowledgeSoundness5`.
-/
