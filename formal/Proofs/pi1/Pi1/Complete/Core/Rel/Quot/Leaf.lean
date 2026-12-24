-- New here: the leaf quotients are exact (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Leaf.Common
public import Pi1.Complete.Core.Rel.Quot.Leaf.Memory
public import Pi1.Complete.Core.Rel.Quot.Leaf.Bytecode
public import Pi1.Complete.Core.Rel.Quot.Leaf.Table
public import Pi1.Complete.Core.Rel.Quot.Leaf.Block
public import Pi1.Complete.Core.Rel.Quot.Leaf.All

/-!
# The leaf quotients

Each block of the heap with leaves has a leaf quotient in `C2`: the memory's (`Leaf.Memory`), the bytecode's
(`Leaf.Bytecode`), each table's (`Leaf.Table`). Each is exact and fits on the honest trace's heap (`HeapFacts`).
-/
