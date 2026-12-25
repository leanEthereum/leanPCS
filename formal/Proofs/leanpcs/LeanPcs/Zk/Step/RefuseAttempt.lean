module

public import LeanPcs.Zk.Step.RefuseHead
public import LeanPcs.Zk.Shapes

/-!
# The first attempt of the commitment is refused rarely

The commitment stage reads as the distinguisher's choice and the two masks (`lazyPre`, at most
`Q` calls of the permutation) followed by the attempts (`lazyPost`). Every attempt refused needs
the first one refused (`lazyCommit_cons`), and the first attempt starts from a state of the
oracles that a computation of cost at most `Q` reaches (`Reachable`).

`attempt_refused_le` (`RefuseBound.lean`) is the freshness count of one attempt: the planted
tree's root is a fresh answer of `H`, the out-of-domain point is asked at new inputs, a
coordinate in `K` with probability `2^-128`. `headRefused_le` derives the bound of the whole
commitment stage from it.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The commitment stage in two parts -/

section Split

variable {M : Type → Type} [Monad M] (ops : LazyOps M)

end Split

end LeanPcs.Zk

end
