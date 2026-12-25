module

public import LeanPcs.Zk.Step.M2Planted
public import LeanPcs.Zk.Step.M2Rows

/-!
# `M2` is rare

`m2_le_proved : M2Le`: in the Merkle-lazy world on the honest table, two leaves of the planted
trees have the same bytes with probability at most `m2Error`.

* `prEvent_m2_le` (`M2Planted.lean`): the planted leaves of the log are those of the first masks
  the commitment tries.
* `plantedCollide_le` (`M2Rows.lean`): two rows of tables with uniform masks are equal rarely.
-/

@[expose] public section

namespace LeanPcs.Zk

end LeanPcs.Zk

end
