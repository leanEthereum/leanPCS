-- New here: π1's degenerate challenges and their bound.
module

public import Pi1.Complete.Bad.Engine
public import Pi1.Complete.Bad.Reduce
public import Pi1.Complete.Bad.Defs
public import Pi1.Complete.Bad.Hits
public import Pi1.Complete.Bad.Small
public import Pi1.Complete.Bad.Bind
public import Pi1.Complete.Bad.Bus
public import Pi1.Complete.Bad.Chain
public import Pi1.Complete.Bad.Y

/-!
# π1's degenerate challenges

* `Engine`: fresh edges of the lazily sampled permutation (`Pr_someBad_le`);
* `Reduce`: the experiment's calls (`ExpCost`), the fresh edges' bound within `badBound` (`fresh_le_badBound`);
* `Defs`: the honest run's trace, commitments and bus draw at a function (`busAt`);
* `Hits`: the bus draw's bad edges, their counts, the collisions' charge (`fresh_le_badBoundCol`);
* `Small`: the honest trace's pulled tuples counted, and `digitCount` bounded, at the deployed shapes (`pulledSmall`);
* `Bind`: the broken capacity chains (`CapChain`), the binding's charge within the completeness bound
  (`badBoundCol_le_badBound2`);
* `Bus`: the bus draw bound to the honest trace;
* `Chain`: the honest run's forward calls recorded (`tail_recorded`), the point draw's calls, the experiment's calls;
* `Y`: the slots' degenerate point draws (`Glue.BadYAt`) leave a bad edge (`yEdges_exist`).

The glue's degenerate challenges' bound is `Pi1.Complete.Final`'s `badBound2_glue`.
-/
