-- New here: π1's degenerate challenges left in the permutation's edges.
module

public import Pi1.Complete.Bad.Hits.Engine
public import Pi1.Complete.Bad.Hits.Window
public import Pi1.Complete.Bad.Hits.Sets
public import Pi1.Complete.Bad.Hits.Reduce

/-!
# π1's degenerate challenges in the edges

* `Engine`: fresh edges with bad sets growing with the older edges (`Pr_someBad_le_len`), unions of bad sets.
* `Window`: the outputs whose wide-draw challenges fall in a set, counted (`cardLe_chals`).
* `Sets`: the bad `β` and `t` edges (`BetaEdge`, `TEdge`) and their counts (`sparse_betaEdge`, `sparse_tEdge`).
* `Reduce`: what the run's edges say of the honest draws (`BusBound`, `PointQueried`), the collisions' charge
  (`fresh_le_badBoundCol`).
-/
