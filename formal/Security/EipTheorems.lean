module

public import Security.Membership
public import Security.Recursion
public import Security.Contracts

/-!
# Every end statement

`Security.EipTheorems`: leanPCS's end statements (`Security.LeanPcsTheorems`), membership's (`MembershipTheorems`),
π1-rec4's (`Pi1Theorems`), the recursion's for both folds with π2's contracts (`RecursionTheorems`), at the given
extractors and simulators. Each part is its own structure, so that each is proved from the hypotheses it uses alone
(`EipFormal`).
-/

@[expose] public section

namespace Security

/-- **Membership's end statements**, at its extractor and simulator (stateful, as leanPCS's). -/
structure MembershipTheorems (extractor : Membership.Extractor) (simulator : Membership.Simulator) : Prop where
  /-- An accepted frame yields a witness, but with probability at most `Membership.ksBound Q` (126 bits; `2^-93` at
  `Q = 0`). -/
  knowledgeSoundness : Membership.KnowledgeSoundness extractor
  /-- The honest frame is rejected with probability at most `Membership.completenessBound Q`. -/
  completeness : Membership.Completeness
  /-- One proof is simulated from the statement, the simulator answering every call of `π`, `π⁻¹`, within
  `Membership.zkBound Q = (Q + 2^33)/2^119 + (Q + 2^33)²/2^195 + 2^-123` (`2^-86` at `Q = 0`, the quadratic term
  ahead from `Q ≈ 2^76`), for uniform coins. -/
  zeroKnowledge : Membership.ZeroKnowledge simulator
  /-- Likewise when the statement is chosen after calls of the permutation. -/
  zeroKnowledgePre : Membership.ZeroKnowledgePre simulator
  /-- Likewise for `k` proofs, on one state of the simulator, within `Membership.zkMultiBound k Q` (about
  `k (k + 1) · 2^-86` at `Q = 0`). -/
  zeroKnowledgeMulti : Membership.ZeroKnowledgeMulti simulator
  /-- Knowledge soundness while the simulator answers every call and gives simulated proofs, for a frame none of
  whose check's calls is answered from what a simulated proof programmed (the simulator's own predicate,
  `Membership.Simulator.fromProof`): a frame reusing a simulated proof's commitments or openings is outside the
  statement. No freshness of the statement is asked. -/
  simExtractable : Membership.SimExtractable extractor simulator
  /-- The contract (`Spec.Evm.run` of its recorded graph) is its verifier. -/
  contract : Contracts.MembershipContractIsVerifier
  /-- The verifier in the games is the deployed one (proved), and the deployed index commitment the games' honest one
  (evaluated: the hypothesis `index` restated). -/
  model : Contracts.MembershipModelIsDeployed

/-- **π1-rec4's end statements**, at its extractor, at both reference shapes and every program in scope
(`Pi1.Deployment.Valid`), on 32-byte public inputs. -/
structure Pi1Theorems (extractor : Pi1.Extractor) : Prop where
  /-- An accepted proof on a 32-byte public input yields a valid execution, but with probability at most
  `Pi1.ksBound Q` (144 bits; `2^-96.0` at `Q = 0`). -/
  knowledgeSoundness : Pi1.KnowledgeSoundness extractor
  /-- As the recursion runs it, accepted by its recorded graph: the same, but with probability `Pi1.ksBound Q` plus the
  merge hazard's `Pi1.hazardBound Q`. -/
  recordedKnowledgeSoundness : Pi1.RecordedKnowledgeSoundness extractor
  /-- The honest proof is rejected with probability at most `Pi1.completenessBound Q`. -/
  completeness : Pi1.Completeness

/-- **The recursion's end statements**, each fold, at π1-rec4's extractor, leanPCS's extractor and where π2's witness
holds π1's stream (π2's extractor in the reduction is leanPCS's, read there). -/
structure RecursionTheorems (pi1Extractor : Pi1.Extractor) (pcsExtractor : Security.LeanPcs.CommitmentExtractor)
    (pi2StreamCells : Recursion.StreamCells) : Prop where
  /-- Each fold, every program: a break is π2's (`Recursion.pi2Bound`: 148.19 bits in D8t, 148.61 in S32)
  or one of two explicit adversaries' (π1's, by its recorded graph, and an `h40` collision), both at Keccak-f[1600]
  itself: a reduction, those two terms bounded by no theorem. -/
  knowledgeSoundness : ∀ fold, Recursion.KnowledgeSoundnessReduction fold pi1Extractor pcsExtractor pi2StreamCells
  /-- Each fold: the honest frame is rejected with probability at most `Recursion.completenessBound fold Q` plus that
  of π1's honest run at Keccak-f[1600] failing on its own (a term no theorem bounds). -/
  completeness : ∀ fold, Recursion.Completeness fold
  /-- π2's contract of each fold (`Spec.Evm.run` of its recorded graph, at 128 signatures) is its verifier. -/
  pi2Contracts : ∀ fold, Contracts.Pi2ContractIsVerifier fold
  /-- π1's deployed setup commitments are the games' honest ones at a program in scope: evaluated (the hypothesis
  `pi1Setups` restated), not proved. -/
  pi1Setups : Contracts.Pi1SetupsAreDeployed
  /-- π2's verifier of each fold in the games is the deployed one at 128 signatures (proved from the evaluated
  `graph`, `instances`), and its deployed setup commitment the games' honest one at π1's deployed setup commitment
  (evaluated: the hypothesis `pi2Setups` carried to the games' circuit). -/
  pi2Model : ∀ fold, Contracts.Pi2ModelIsDeployed fold

/-- **Every end statement** of `formal/`, at leanPCS's extractor and simulator, membership's extractor and simulator,
π1-rec4's extractor, and where π2's witness holds π1's stream. Bounds in the random-permutation model; "bits" are
`log₂(Q/ε)` at `Q = 2^64`. -/
structure EipTheorems (pcsExtractor : Security.LeanPcs.CommitmentExtractor) (pcsSimulator : Security.LeanPcs.Simulator)
    (membershipExtractor : Membership.Extractor) (membershipSimulator : Membership.Simulator)
    (pi1Extractor : Pi1.Extractor) (pi2StreamCells : Recursion.StreamCells) : Prop where
  /-- leanPCS: extraction, completeness, and in its zero-knowledge layout completeness and zero knowledge. -/
  leanPcs : LeanPcsTheorems pcsExtractor pcsSimulator
  /-- Membership. -/
  membership : MembershipTheorems membershipExtractor membershipSimulator
  /-- π1-rec4. -/
  pi1 : Pi1Theorems pi1Extractor
  /-- The recursion and π2's contracts. -/
  recursion : RecursionTheorems pi1Extractor pcsExtractor pi2StreamCells

end Security

end
