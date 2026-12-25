module

public import LeanPcs.Zk.Hybrids
public import VCVio.EvalDist.Monad.Disagreement.Measure

/-!
# The Merkle-lazy world as a commitment stage and the rest

`lazyWorldWith` reads as `lazyHead` (the distinguisher's choice, the masks and the commitment,
which may be refused) followed by `lazyTail` (everything after). The two worlds of the refusals'
step (`total` false or true) share the head and differ in the tail only when the commitment is
refused (`lazyTail_eq`), so their outputs are within the probability of that refusal
(`refuseClose_of_head`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

section Split

variable {M : Type → Type} [Monad M] (ops : LazyOps M)

end Split

/-! ## The run in the random-oracle model -/

end LeanPcs.Zk

end
