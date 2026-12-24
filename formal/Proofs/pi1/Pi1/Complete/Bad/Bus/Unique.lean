-- New here: two traces bound to one bus message have the same degenerate β's, unless a call collides.
module

public import Pi1.Complete.Bad.Bus.Unique.Sponge
public import Pi1.Complete.Bad.Bus.Unique.Edges
public import Pi1.Complete.Bad.Bus.Unique.Hash
public import Pi1.Complete.Bad.Bus.Unique.Tree
public import Pi1.Complete.Bad.Bus.Unique.Root
public import Pi1.Complete.Bad.Bus.Unique.Code
public import Pi1.Complete.Bad.Bus.Unique.Commit
public import Pi1.Complete.Bad.Bus.Unique.Words
public import Pi1.Complete.Bad.Bus.Unique.Bound

/-!
# One trace a bus message

SHAKE256-320 at a function as the kit's sponge, its calls logged (`Unique.Sponge`); a collision of recorded calls as a
binding collision (`Unique.Edges`); one message a SHAKE256-320 digest (`Unique.Hash`).
-/
