-- New here: the phases' facts and the glue from the deterministic core to completeness.
module

public import Pi1.Complete.Phase.Writer
public import Pi1.Complete.Phase.Order
public import Pi1.Complete.Phase.Count
public import Pi1.Complete.Phase.Back
public import Pi1.Complete.Phase.Flock
public import Pi1.Complete.Phase.Front
public import Pi1.Complete.Phase.Facts
public import Pi1.Complete.Phase.Glue

/-!
# The phases' facts

What the staged run needs of the transcribed phases (`Pi1.Complete.phaseFacts`: the trace in scope, the claims'
order, `C2`'s shape, the writer's and the seed's calls), so the three openings' bounds at `2^33` honest calls
(`openingBounds`), and the glue from the deterministic core: **`Pi1.Complete.completeness_of_coreFacts`**,
`Security.Pi1.Completeness` from `CoreFacts Bad` and `BadBound Bad badBound`.
-/
