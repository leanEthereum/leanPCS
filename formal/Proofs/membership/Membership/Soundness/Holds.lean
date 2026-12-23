module

public import Membership.Soundness.Deployed
public import Membership.Soundness.FrameBound
public import Membership.Soundness.PcsBound
public import Membership.Soundness.ChainBound

/-!
# Membership v5d's knowledge soundness

The PCS layer's three bounds hold at leanPCS's extractor (`needs_holds`: `frame_le`, `pcs_le`, `chain_le`), so
**`knowledgeSoundness_holds`**: `Security.Membership.KnowledgeSoundness membershipExtractor`, with no hypothesis: an
adversary of at most `Q` calls of `π`, `π⁻¹` makes an accepted frame from which the extractor finds no witness with
probability at most `ksBound Q = (Q + 2^33)/2^126 + (Q + 2^33)²/2^255 + 3 · extractionBound (Q + 2^33)`.
-/

@[expose] public section

namespace Membership.Soundness

/-- **The PCS layer's three bounds**, at leanPCS's extractor. -/
theorem needs_holds : Needs LeanPcs.pcsExtractor where
  frame := frame_le
  pcs := pcs_le
  chain := chain_le

/-- **Membership v5d's knowledge soundness.** -/
theorem knowledgeSoundness_holds : Security.Membership.KnowledgeSoundness membershipExtractor :=
  knowledgeSoundness needs_holds

end Membership.Soundness

/-- info: 'Membership.Soundness.needs_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.needs_holds

/-- info: 'Membership.Soundness.knowledgeSoundness_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.knowledgeSoundness_holds

end
