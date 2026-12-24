-- New here: the honest run's recorded calls, the point draw's sponge chain, the experiment's calls.
module

public import Pi1.Complete.Bad.Chain.Recorded
public import Pi1.Complete.Bad.Chain.Sponge
public import Pi1.Complete.Bad.Chain.Tail
public import Pi1.Complete.Bad.Chain.Pending
public import Pi1.Complete.Bad.Chain.Point
public import Pi1.Complete.Bad.Chain.Cost

/-!
# The honest run's recorded calls

`Bad.Chain.Recorded`: every forward call of the honest tail at the final edges' function is an edge of the final
edges (`tail_recorded`, from `bridge_log`). `Bad.Chain.Sponge`: Keccak-256's sponge as a chain of calls, the capacity kept
(`keccakStateWith_chain`).
-/
