module

public import LeanPcs.Zk.Step.MerkleFollows
public import LeanPcs.Zk.Stop.Program
public import LeanPcs.Zk.Alg.Layout

/-!
# The real game beside the Merkle-lazy game

`Coupled.game`: the real world (`realWorldStopWith`) and the Merkle-lazy world on the honest table
(`lazyWorldWith`) give the same bit, from related caches, until the log turns bad.

The commitment (`Coupled.zkCommit`) plants a tree beside each tree built, one for each attempt,
and relates the committed tables (`CommitRel`); the opening (`Coupled.zkProve`) walks the prover's
script (`Coupled.walk`) and runs the verifier's run on the same proof.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs.Natural (claimSeedWith_natural oodPointWith_natural)

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open LeanPcs.WhirProver (Script findNonceBelow stackWordFast grindTries)
open LeanPcs.Prover
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open scoped ENNReal

variable {α γ δ : Type}

end LeanPcs.Zk

end
