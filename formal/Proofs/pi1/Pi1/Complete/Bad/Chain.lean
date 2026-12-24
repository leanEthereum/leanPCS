-- New here: the honest run's recorded calls, the point draw's sponge chain, the experiment's calls.
module

public import Pi1.Complete.Bad.Chain.Recorded
public import Pi1.Complete.Bad.Chain.Sponge
public import Pi1.Complete.Bad.Chain.Tail
public import Pi1.Complete.Bad.Chain.Pending
public import Pi1.Complete.Bad.Chain.Point
public import Pi1.Complete.Bad.Chain.Cost
public import Pi1.Complete.Bad.Chain.End

/-!
# The honest run's recorded calls, the point draw's chain, the experiment's calls

* `Recorded`: every forward call of the honest tail at the final edges' function is an edge of the final edges
  (`bridge_log`, `tail_recorded`);
* `Sponge`: Keccak-256's sponge as a chain of calls, the capacity passed along (`keccakStateWith_chain`);
* `Tail`: the point draw's calls are the honest tail's (`pointSponge_mem_tail`);
* `Pending`: the point draw absorbs more than a block (`front_tailed`, `absorbing_length_ge`);
* `Point`: `PointChain` (`pointChain`);
* `Cost`: the experiment's calls, `ExpCost (2^34)` (`expCost`);
* `End`: π1-rec4's completeness from the deterministic core and the bus draw's binding (`completeness_of_bus`).
-/
