module

public import LeanPCS.Security.Middle.Honest
public import LeanPCS.Security.EipTheorems

/-! # The middle proof and the three-layer chain

Each layer has its theorems in its own model. U's theorems are in the stock system's own model (`StockTheorems`). M's
statement is `Relation d.program i`, and M's extractor must return the stock proof U (`MiddleTheorems`). π2 on M ends
at an accepted run of M's recorded reading at Keccak-f[1600] (`ChainTheorems`, `OuterReduction`). The composition of the
layers is not a theorem (`formal/LIMITATIONS.md`). M and the chain have no zero knowledge statement.
-/

@[expose] public section

namespace LeanPCS.Security.Middle

open Spec

/-- The constants and the two contract graphs delivered for a program. -/
structure Release where
  /-- The program's Fiat-Shamir IV. -/
  programIv : Keccak.Digest256
  /-- The root of M's fixed table `F`. -/
  fixedRoot : Root
  /-- The root of π2's setup σ in each fold. -/
  sigma : Spec.Pi2.Fold → Root
  /-- The contract's recorded graph in each fold. -/
  contract : Spec.Pi2.Fold → Spec.Evm.Graph

/-- Facts to discharge about the deployed data. Both roots are commitments to the actual tables, and π2's instance at
the released roots has the fold, no inner claim and three hashed claims. -/
def ModelIsDeployed (d : Deployment) (r : Release) : Prop :=
  r.programIv = d.programIv ∧
  Contracts.keccakCommitment d.fixedShape d.fixedWords = some r.fixedRoot ∧
  ∀ fold, let inst := d.instanceAt fold ⟨r.fixedRoot, r.sigma fold, []⟩
    Contracts.keccakCommitment inst.circuit.setupShape (Spec.Pi2.setupWords inst.circuit) = some (r.sigma fold) ∧
    inst.spec.fold = fold ∧ inst.innerCalls = [] ∧ inst.circuit.reads = [.hash, .hash, .hash]

/-- **M's end theorems**, at M's extractor `extract`. -/
structure MiddleTheorems (m : Protocol) (extract : Extractor) : Prop where
  /-- M's circuit gives an accepted U from a witness, and a witness from an accepted U within the capacity. -/
  circuit : CircuitCorrect m.program m.capacity m.satisfied m.serialize
  /-- M accepts while its extractor gives no U that the stock verifier accepts, with probability at most
  `ksBound Q`. -/
  knowledgeSoundness : KnowledgeSoundness m .verifier extract
  /-- The same for M's recorded reading, which π2 runs. -/
  recordedKnowledgeSoundness : KnowledgeSoundness m .recorded extract
  /-- The honest proof of an accepted U within the capacity is rejected with probability at most
  `completenessBound Q`. -/
  completeness : Completeness m

/-- **U's end theorems**, in the stock system's own model, for the fixed program. -/
structure StockTheorems (d : Deployment) (stock : StockExtractor) (base : StockProver) : Prop where
  /-- An accepted U whose extractor gives no valid execution has probability at most
  `(Q + 2^14)/2^128 + (Q + 2^14)²/2^255`. -/
  knowledgeSoundness : StockKnowledgeSoundness d.program stock
  /-- The honest U of an execution that the deployment admits is rejected with probability at most
  `(Q + 2^52)/2^320 + (Q + 2^82)²/2^508`. -/
  completeness : StockCompleteness d base

/-- **π2's end theorems on M**, in both folds. -/
structure ChainTheorems (d : Deployment) (r : Release) (pcs : LeanPcs.CommitmentExtractor) (base : StockProver)
    (outer : OuterProver) : Prop where
  /-- The released constants are the games' (evaluated: the hypothesis `model` restated). -/
  model : ModelIsDeployed d r
  /-- Each fold's contract (`Spec.Evm.run` of its recorded graph) is π2's verifier on M at the released roots. -/
  contract : ∀ fold, Contracts.ContractIsVerifier (Evm.run (r.contract fold))
    (d.instanceAt fold ⟨r.fixedRoot, r.sigma fold, []⟩).verifyFrame
  /-- π2 on M in each fold, at `Recursion.pi2Bound`. -/
  outerReduction : ∀ fold, OuterReduction d fold pcs
  /-- The honest chain of U, M and π2 in each fold fails with probability at most `Recursion.completenessBound` and
  the probabilities that the honest runs of U and M fail. -/
  completeness : ∀ fold, ChainCompleteness d fold base outer

/-- Every end statement of `formal/` for one fixed program and its deployments in both folds. -/
structure EipTheorems (d : Deployment) (r : Release) (pcs : LeanPcs.CommitmentExtractor)
    (pcsSim : LeanPcs.Simulator) (member : Membership.Extractor) (memberSim : Membership.Simulator)
    (extract : Extractor) (stockExtract : StockExtractor) (base : StockProver) (outer : OuterProver) : Prop where
  /-- leanPCS's end theorems (`LeanPCS/Security/LeanPcs.lean`). -/
  leanPcs : LeanPcsTheorems pcs pcsSim
  /-- Membership's end theorems (`LeanPCS/Security/EipTheorems.lean`). -/
  membership : MembershipTheorems member memberSim
  /-- U's end theorems. -/
  stock : StockTheorems d stockExtract base
  /-- M's end theorems. -/
  middle : MiddleTheorems d.toProtocol extract
  /-- π2's end theorems on M. -/
  chain : ChainTheorems d r pcs base outer

end LeanPCS.Security.Middle
end
