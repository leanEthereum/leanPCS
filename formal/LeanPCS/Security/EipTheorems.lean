module

public import LeanPCS.Security.Membership
public import LeanPCS.Security.Contracts

/-!
# Membership's end statements

`Security.MembershipTheorems`: membership's end statements at its extractor and simulator, one structure, so that it
is proved from the hypotheses it uses alone (`EipFormal`). The end statements of the whole of `formal/` are
`Security.Middle.EipTheorems`.
-/

@[expose] public section

namespace LeanPCS.Security

/-- **Membership's end statements**, at its extractor and simulator (stateful, as leanPCS's). -/
structure MembershipTheorems (extractor : Membership.Extractor) (simulator : Membership.Simulator) : Prop where
  /-- An accepted frame yields a witness, but with probability at most `Membership.ksBound Q` (157.3 bits). -/
  knowledgeSoundness : Membership.KnowledgeSoundness extractor
  /-- The honest frame is rejected with probability at most `Membership.completenessBound Q`. -/
  completeness : Membership.Completeness
  /-- One proof is simulated from the statement, the simulator answering every call of `π`, `π⁻¹`, within
  `Membership.zkBound Q = 28/2^128 + (Q + 2^35)/2^166 + (Q + 2^90)²/2^397` (156.2 bits, `2^-123.2` a
  proof), for uniform coins. -/
  zeroKnowledge : Membership.ZeroKnowledge simulator
  /-- Likewise when the statement is chosen after calls of the permutation. -/
  zeroKnowledgePre : Membership.ZeroKnowledgePre simulator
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

end LeanPCS.Security

end
