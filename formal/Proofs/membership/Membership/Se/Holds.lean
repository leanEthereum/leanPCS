-- New here: membership's simulation-extractability.
module

public import Membership.Se.Reduction

/-!
# Membership v5d's simulation-extractability

**`simExtractable_holds`**: `Security.Membership.SimExtractable` for knowledge soundness's extractor
(`Soundness.membershipExtractor`) and membership's simulator (`simulator`). An adversary of at most `Q` calls and `k`
requests for simulated proofs wins with probability at most what its reduction (`reduction`) breaks knowledge
soundness in the simulator's world with (`se_le_ideal`), at most `ksBound (Q + c) + (Q + c + 2^22)² / 2^508` for its
`Q + c` calls (`idealExperiment_le`), `c` the setup's `5 · 2^19 + 24` when `k ≥ 1`, none when `k = 0` (no proof
asked, no setup run again): within `seBound k Q`.
-/

@[expose] public section

set_option warningAsError false -- WIP

set_option warningAsError false -- WIP

namespace Membership.Se

open Security.Membership (seBound ksBound)

/-- **Membership v5d's simulation-extractability.** -/
theorem simExtractable_holds :
    Security.Membership.SimExtractable Soundness.membershipExtractor Membership.Zk.Compose.simulator := by
  sorry

end Membership.Se

end
