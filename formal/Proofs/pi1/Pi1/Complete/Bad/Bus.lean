-- New here: the bus draw bound to the honest trace (WP-π1c fork BIND2).
module

public import Pi1.Complete.Bad.Bus.Coll
public import Pi1.Complete.Bad.Bus.Draw
public import Pi1.Complete.Bad.Bus.Main
public import Pi1.Complete.Bad.Bus.Unique
public import Pi1.Complete.Bad.Bus.Recorded
public import Pi1.Complete.Bad.Bus.Ordered
public import Pi1.Complete.Bad.Bus.First
public import Pi1.Complete.Bad.Bus.Keyed

/-!
# The bus draw's binding

The binding's collision events and their count (`Bus.Coll`); the honest calls recorded (`Bus.Recorded`:
`honestRecorded`); one trace a bus message at given sizes (`Bus.Unique`: `treeUniqueKeyed`); the tree before the bus
draw (`Bus.Ordered`: `treeOrdered_of_first`); the bus draw bound to the honest trace (`Bus.Keyed`: `busBound_of`).
-/
