-- New here: the honest run's recorded calls, the point draw's calls, the experiment's calls.
module

public import Pi1.Complete.Bad.Chain.Recorded
public import Pi1.Complete.Bad.Chain.Sponge
public import Pi1.Complete.Bad.Chain.Tail
public import Pi1.Complete.Bad.Chain.Pending
public import Pi1.Complete.Bad.Chain.Point
public import Pi1.Complete.Bad.Chain.Cost

/-!
# The honest run's recorded calls, the point draw's calls, the experiment's calls

* `Recorded`: every forward call of the honest tail at the final edges' function is an edge of the final edges
  (`bridge_log`, `tail_recorded`);
* `Sponge`: Keccak-256's sponge as forward calls (`absorbAll_kitF`);
* `Tail`: the point draw's calls are the honest tail's (`pointSponge_mem_tail`);
* `Pending`: the point draw absorbs more than a block (`front_tailed`, `absorbing_length_ge`);
* `Point`: the honest run's commitments and seed at a function (`startAt_some`);
* `Cost`: the experiment's calls, `ExpCost (2^34)` (`expCost`).
-/
