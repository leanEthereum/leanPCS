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
* `Reduce`: `BadBound Bad badBound` from a bad edge on every degenerate outcome (`badBound_of_hits`);
* `Defs`: the honest run's bus and point draws at a function and the degenerate challenges (`Degenerate`);
* `Hits`: the bus and point draws' bad edges, their counts, the bound from the binding (`badBound_of_binding`);
* `Small`: the honest trace's pulled tuples and the degenerate `t` counted at the deployed shapes (`pulledSmall`);
* `Bind`: the binding's charge within the completeness bound (`completeness_of_binding`);
* `Chain`: the honest run's forward calls recorded (`tail_recorded`), the point draw's sponge chain, the experiment's calls;
* `Y`: the slots' degenerate point draws (`Glue.BadYAt`) leave a bad edge (`badYBound`), and the glue's degenerate
  challenges' bound (`badBound2_glue`).
-/
