-- New here: π1's relations at `t` on the honest prover's stacks (completeness, the algebra of `C2` and the values).
module

public import Pi1.Complete.Core.Rel.TraceFacts
public import Pi1.Complete.Core.Rel.Holds
public import Pi1.Complete.Core.Rel.Statement
public import Pi1.Complete.Core.Rel.Bad
public import Pi1.Complete.Core.Rel.Count
public import Pi1.Complete.Core.Rel.Quot
public import Pi1.Complete.Core.Rel.Values
public import Pi1.Complete.Core.Rel.AtT
public import Pi1.Complete.Core.Rel.Heap
public import Pi1.Complete.Core.Rel.Assemble
public import Pi1.Complete.Core.Rel.QuotHonest

/-!
# The relations at `t` on the honest stacks

The placed trace's facts (`TraceFacts`, the interface with the trace's own proof), a relation holding on the stacks
(`RelationHolds`), the honest relations at `t` and their degenerate challenges (`honestRelations`, `BadBeta`,
`BadT`), and the claim `RelationsAtT`. The heap of `C2`, made and right: `Rel.Heap` (`HeapProof.heapOf_spec`).
-/
