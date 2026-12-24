-- New here: the relations at `t`, assembled from their pieces (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Place
public import Pi1.Complete.Core.Rel.Assemble.Read
public import Pi1.Complete.Core.Rel.Assemble.C2
public import Pi1.Complete.Core.Rel.Assemble.Columns
public import Pi1.Complete.Core.Rel.Assemble.Reads
public import Pi1.Complete.Core.Rel.Assemble.Block
public import Pi1.Complete.Core.Rel.Assemble.Heap
public import Pi1.Complete.Core.Rel.Assemble.Fits
public import Pi1.Complete.Core.Rel.Assemble.Chunks
public import Pi1.Complete.Core.Rel.Assemble.All
public import Pi1.Complete.Core.Rel.Assemble.Value
public import Pi1.Complete.Core.Rel.Assemble.C1

/-!
# The relations at `t`, assembled

`C2`'s columns read back (`Place`, `Read`: a column the prover placed from its novel coefficients reads, at the digits
of `x`, as its polynomial at `x`). `RelationsAtT` itself (`Assemble.Final`, `relationsAtT`) is imported by
`Pi1.Complete.Final` only: it reads the evaluated checks of `Phase.Count` and `Glue.Flushes`.
-/
