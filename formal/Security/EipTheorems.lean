module

public import Security.Membership
public import Security.Recursion
public import Security.Contracts

/-!
# Every end statement

`Security.EipTheorems`: leanPCS's end statements (`Security.LeanPcsTheorems`), membership's, π1-rec4's, the recursion's
for both folds, and the contracts', at the given extractors and simulators.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Security

/-- **Every end statement** of `formal/`. STUB(WP-Sec): its fields may grow (pre-proof and multi-proof zero knowledge,
simulation-extractability). -/
structure EipTheorems (pcsExtractor : LeanPcs.CommitmentExtractor) (pcsSimulator : LeanPcs.Simulator)
    (membershipExtractor : Membership.Extractor) (membershipSimulator : Membership.Simulator)
    (pi1Extractor : Pi1.Extractor) (recursionExtractor : Recursion.Extractor) : Prop where
  leanPcs : LeanPcsTheorems pcsExtractor pcsSimulator
  membershipKnowledgeSoundness : Membership.KnowledgeSoundness membershipExtractor
  membershipCompleteness : Membership.Completeness
  membershipZeroKnowledge : Membership.ZeroKnowledge membershipSimulator
  membershipContract : Contracts.MembershipContractIsVerifier
  pi1KnowledgeSoundness : Pi1.KnowledgeSoundness pi1Extractor
  pi1Completeness : Pi1.Completeness
  recursionKnowledgeSoundness : ∀ fold, Recursion.KnowledgeSoundnessReduction fold recursionExtractor
  recursionCompleteness : ∀ fold, Recursion.Completeness fold
  pi2Contracts : ∀ fold, Contracts.Pi2ContractIsVerifier fold

end Security

end
