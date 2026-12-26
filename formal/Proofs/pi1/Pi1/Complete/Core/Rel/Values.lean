-- New here: the values at `t` the honest prover sends read back, and the bridge to the novel-basis polynomial.
module

public import Pi1.Complete.Core.Rel.Values.Bridge
public import Pi1.Complete.Core.Rel.Values.Layout
public import Pi1.Complete.Core.Rel.Values.Sent
public import Pi1.Complete.Core.Rel.Values.ReadBack
public import Pi1.Complete.Core.Rel.Values.Check
public import Pi1.Complete.Core.Rel.Values.Linearise
public import Pi1.Complete.Core.Rel.Values.Tables
public import Pi1.Complete.Core.Rel.Values.Main
public import Pi1.Complete.Core.Rel.Values.Tuple

/-!
# The values at `t`

* **The bridge** (`Bridge`, `mleB_subsetSums`): the multilinear of basis-`B` coefficients at the digits of `t` is the
  novel-basis polynomial at `t` (`novelAt`).
* **The read-back relations** (`ReadBack`, `Tables`, `Tuple`): every relation of the verifier's main part on the
  honest values holds on the honest stacks but the constraint relation (`mainRels_holds'`): the tables' sent
  columns and fingerprints (`tablePart_holds`, by `linearise`'s value, `lineariseE_val`), the memory's and the
  bytecode's relations (the tuple's by `tuple_holds`); and the heap's value and the constraint quotient's chunks'
  value in `heapRelationsE`'s form (`heapValue_rel`, `constraintChunks_rel`).

Evaluated: `flushesAgree` (`Check`: the tables' flushes as the prover's and the verifier's readings need).
-/
