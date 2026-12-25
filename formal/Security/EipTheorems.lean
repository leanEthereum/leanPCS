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
recursion's reduction is leanPCS's, read there). Bounds in the random-permutation model; "bits" are `log₂(Q/ε)` at
`Q = 2^64`. -/
structure EipTheorems (pcsExtractor : LeanPcs.CommitmentExtractor) (pcsSimulator : LeanPcs.Simulator)
    (membershipExtractor : Membership.Extractor) (membershipSimulator : Membership.Simulator)
    (pi1Extractor : Pi1.Extractor) (pi2StreamCells : Recursion.StreamCells) : Prop where
  /-- leanPCS: extraction, completeness, and in its zero-knowledge layout completeness and zero knowledge. -/
  leanPcs : LeanPcsTheorems pcsExtractor pcsSimulator
  /-- Membership: an accepted frame yields a witness, but with probability at most `ksBound Q` (126 bits; `2^-93` at
  `Q = 0`). -/
  membershipKnowledgeSoundness : Membership.KnowledgeSoundness membershipExtractor
  /-- Membership: the honest frame is accepted. -/
  membershipCompleteness : Membership.Completeness
  /-- Membership: one proof is simulated from the statement, the simulator answering every call of `π`, `π⁻¹`,
  within `zkBound Q = (Q + 2^33)/2^119 + (Q + 2^33)²/2^195 + 2^-123` (`2^-86` at `Q = 0`, the quadratic term ahead
  from `Q ≈ 2^76`), for uniform coins. -/
  membershipZeroKnowledge : Membership.ZeroKnowledge membershipSimulator
  /-- Membership: likewise when the statement is chosen after calls of the permutation. -/
  membershipZeroKnowledgePre : Membership.ZeroKnowledgePre membershipSimulator
  /-- Membership: likewise for `k` proofs, on one state of the simulator, within `zkMultiBound k Q` (about
  `k (k + 1) · 2^-86` at `Q = 0`). -/
  membershipZeroKnowledgeMulti : Membership.ZeroKnowledgeMulti membershipSimulator
  /-- Membership: knowledge soundness while the simulator answers every call and gives simulated proofs, for a frame
  none of whose check's calls is answered from what a simulated proof programmed (the simulator's own predicate,
  `Simulator.fromProof`): a frame reusing a simulated proof's commitments or openings is outside the statement. No
  freshness of the statement is asked. -/
  membershipSimExtractable : Membership.SimExtractable membershipExtractor membershipSimulator
  /-- Membership's contract (`Spec.Evm.run` of its recorded graph) is its verifier. -/
  membershipContract : Contracts.MembershipContractIsVerifier
  /-- Membership's verifier in the games is the deployed one, at the constant index commitment (that it is the
  honest one is evaluated, not in the theorem). -/
  membershipModel : Contracts.MembershipModelIsDeployed
  /-- π1-rec4: an accepted proof on a 32-byte public input yields a valid execution, for programs in scope (the last
  instruction not a `JUMP`), but with probability at most `ksBound Q` (136 bits; `2^-94.4` at `Q = 0`). -/
  pi1KnowledgeSoundness : Pi1.KnowledgeSoundness pi1Extractor
  /-- π1-rec4 as the recursion runs it, accepted by its recorded graph: the same, with the merge hazard's
  `hazardBound Q` added. -/
  pi1RecordedKnowledgeSoundness : Pi1.RecordedKnowledgeSoundness pi1Extractor
  /-- π1-rec4: the honest proof is accepted. -/
  pi1Completeness : Pi1.Completeness
  /-- The recursion, each fold, every program: a break is π2's (`pi2Bound`: 148.19 bits in D8t, 148.61 in S32) or one
  of two explicit adversaries' (π1's, by its recorded graph, and an `h40` collision), both at Keccak-f[1600] itself:
  a reduction, those two terms bounded by no theorem. -/
  recursionKnowledgeSoundness : ∀ fold,
    Recursion.KnowledgeSoundnessReduction fold pi1Extractor pcsExtractor pi2StreamCells
  /-- The recursion, each fold: the honest frame is rejected with probability at most `completenessBound fold Q` plus
  that of π1's honest run at Keccak-f[1600] failing on its own (a term no theorem bounds). -/
  recursionCompleteness : ∀ fold, Recursion.Completeness fold
  /-- π2's contract of each fold (`Spec.Evm.run` of its recorded graph, at 128 signatures) is its verifier. -/
  pi2Contracts : ∀ fold, Contracts.Pi2ContractIsVerifier fold
  /-- π2's verifier of each fold in the games is the deployed one, at 128 signatures and the constant setup
  commitments. -/
  pi2Model : ∀ fold, Contracts.Pi2ModelIsDeployed fold

end Security

end
