module

public import Membership.Soundness.Deployed
public import Membership.Soundness.FrameBound
public import Membership.Soundness.PcsBound
public import Membership.Soundness.ChainBound

/-!
# Membership v5g's knowledge soundness

The PCS layer's three bounds hold at leanPCS's extractor (`needs_holds`: `frame_le`, `pcs_le`, `chain_le`), so
**`knowledgeSoundness_holds`**: `Security.Membership.KnowledgeSoundness membershipExtractor`, with no hypothesis: an
adversary of at most `Q` calls of `π`, `π⁻¹` makes an accepted frame from which the extractor finds no witness with
probability at most `ksBound Q`, the sum of its terms (`Security.Membership`: the chain's, the states', the frame's
`h40`, the openings', the index's and the model's).
-/

open LeanPCS

@[expose] public section

namespace Membership.Soundness

/-- **The PCS layer's three bounds**, at leanPCS's extractor. -/
theorem needs_holds : Needs LeanPcs.pcsExtractor where
  frame := frame_le
  pcs := pcs_le
  chain := chain_le

/-- **Membership v5g's knowledge soundness.** -/
theorem knowledgeSoundness_holds : Security.Membership.KnowledgeSoundness membershipExtractor :=
  knowledgeSoundness needs_holds

end Membership.Soundness

end
