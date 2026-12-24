-- New here: the bus draw bound to the honest trace (WP-π1c fork BIND2).
module

public import Pi1.Complete.Bad.Bus.Coll
public import Pi1.Complete.Bad.Bus.Draw
public import Pi1.Complete.Bad.Bus.Main
public import Pi1.Complete.Bad.Bus.Recorded
public import Pi1.Complete.Bad.Bus.Ordered
public import Pi1.Complete.Bad.Bus.Unique
public import Pi1.Complete.Bad.Bus.First

/-!
# The bus draw's binding

The binding's collision events and their count (`Bus.Coll`); the honest calls recorded (`Bus.Recorded`:
`honestRecorded`); the tree before the bus draw and π1-rec4's completeness from the binding (`Bus.Ordered`:
`treeOrdered_of_first`, `completeness_of_tree`).
-/
