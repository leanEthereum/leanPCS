-- New here: π1's quotient identities at `t` on the honest stacks (completeness).
module

public import Pi1.Complete.Core.Rel.AtT.Digits
public import Pi1.Complete.Core.Rel.AtT.Chunks
public import Pi1.Complete.Core.Rel.AtT.Tree
public import Pi1.Complete.Core.Rel.AtT.Leaf
public import Pi1.Complete.Core.Rel.AtT.Constraint
public import Pi1.Complete.Core.Rel.AtT.Constraint.Steps
public import Pi1.Complete.Core.Rel.AtT.Constraint2
public import Pi1.Complete.Core.Rel.AtT.Constraint.Parts
public import Pi1.Complete.Core.Rel.AtT.Constraint.Honest
public import Pi1.Complete.Core.Rel.AtT.Constraint.Sha3

/-!
# The quotient identities at `t`

The verifier's relations at `t` that state a quotient's identity hold at every `t` once the quotient is exact
(numerator = quotient · vanishing polynomial): the digits and the novel basis (`Digits`), a quotient's chunks
(`Chunks`: `quotientTerms_sum`, `chunkValues_eval`), the heap's tree (`Tree`: `tree_holds`), the root and the blocks'
leaves (`Leaf`: `root_holds`, `leafAlg_plain`), the constraint relation (`Constraint`).
-/
