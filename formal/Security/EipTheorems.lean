module

public import Security.Membership
public import Security.Recursion
public import Security.Contracts

/-!
# Every end statement

`Security.EipTheorems`: leanPCS's end statements (`Security.LeanPcsTheorems`), membership's, π1-rec4's, the recursion's
for both folds, and the contracts', at the given extractors and simulators.
-/

@[expose] public section

namespace Security

/-- **Every end statement** of `formal/`, at leanPCS's extractor and simulator, membership's extractor and simulator
(stateful, as leanPCS's), π1-rec4's extractor, and where π2's witness holds π1's stream (π2's extractor in the
recursion's reduction is leanPCS's, read there). -/
structure EipTheorems (pcsExtractor : LeanPcs.CommitmentExtractor) (pcsSimulator : LeanPcs.Simulator)
    (membershipExtractor : Membership.Extractor) (membershipSimulator : Membership.Simulator)
    (pi1Extractor : Pi1.Extractor) (pi2StreamCells : Recursion.StreamCells) : Prop where
  /-- leanPCS: extraction, completeness, and in its zero-knowledge layout completeness and zero knowledge. -/
  leanPcs : LeanPcsTheorems pcsExtractor pcsSimulator
  /-- Membership: an accepted frame yields a witness, but with probability about `Q · 2^-126`. -/
  membershipKnowledgeSoundness : Membership.KnowledgeSoundness membershipExtractor
  /-- Membership: the honest frame is accepted. -/
  membershipCompleteness : Membership.Completeness
  /-- Membership: one proof is simulated from the statement, the simulator answering every call of `π`, `π⁻¹`,
  within about `2^-86 + Q · 2^-119`. -/
  membershipZeroKnowledge : Membership.ZeroKnowledge membershipSimulator
  /-- Membership: likewise when the statement is chosen after calls of the permutation. -/
  membershipZeroKnowledgePre : Membership.ZeroKnowledgePre membershipSimulator
  /-- Membership: likewise for several proofs, on one state of the simulator. -/
  membershipZeroKnowledgeMulti : Membership.ZeroKnowledgeMulti membershipSimulator
  /-- Membership: knowledge soundness while the simulator answers every call and gives simulated proofs, for a frame of
  a statement no simulated proof was asked for. -/
  membershipSimExtractable : Membership.SimExtractable membershipExtractor membershipSimulator
  /-- Membership's contract is its verifier. -/
  membershipContract : Contracts.MembershipContractIsVerifier
  /-- Membership's verifier in the games is the deployed one. -/
  membershipModel : Contracts.MembershipModelIsDeployed
  /-- π1-rec4: an accepted proof yields a valid execution, but with probability about `Q · 2^-136`. -/
  pi1KnowledgeSoundness : Pi1.KnowledgeSoundness pi1Extractor
  /-- π1-rec4 as the recursion runs it, accepted by its recorded graph: the same, but with probability about
  `Q · 2^-136` plus the merge hazard's `hazardBound Q`. -/
  pi1RecordedKnowledgeSoundness : Pi1.RecordedKnowledgeSoundness pi1Extractor
  /-- π1-rec4: the honest proof is accepted. -/
  pi1Completeness : Pi1.Completeness
  /-- The recursion, each fold: a break is π2's (148 bits as `Q/ε`) or one of two explicit adversaries' (π1's, by its
  recorded graph, and an `h40` collision). -/
  recursionKnowledgeSoundness : ∀ fold,
    Recursion.KnowledgeSoundnessReduction fold pi1Extractor pcsExtractor pi2StreamCells
  /-- The recursion, each fold: the honest frame is accepted unless π1's honest run fails on its own. -/
  recursionCompleteness : ∀ fold, Recursion.Completeness fold
  /-- π2's contract of each fold is its verifier. -/
  pi2Contracts : ∀ fold, Contracts.Pi2ContractIsVerifier fold
  /-- π2's verifier of each fold in the games is the deployed one. -/
  pi2Model : ∀ fold, Contracts.Pi2ModelIsDeployed fold

end Security

end
