module

public import LeanPcs.Zk.Step.MerkleGame
public import VCVio.ProgramLogic.Relational.SimulateQ.Coupling

/-!
# `H1` and the Merkle-lazy world agree until a bad event

`merkleLazy_untilBad`: `romWorld` and the Merkle-lazy world on the honest table output `true`
with probabilities within that of the bad events `M1` or `M2` of the Merkle-lazy world's log.

The real game and the Merkle-lazy game are coupled (`Coupled.game`); the log does not change what
the Merkle-lazy world computes (`relTriple_runR_runL`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open scoped ENNReal

/-! ## The log is not read -/

section Erase

variable {α : Type}

end Erase

/-! ## The step -/

end LeanPcs.Zk

end
