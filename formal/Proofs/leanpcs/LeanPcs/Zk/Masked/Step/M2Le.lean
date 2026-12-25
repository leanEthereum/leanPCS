module

public import LeanPcs.Zk.Masked.Step.M2Planted

/-!
# `M2` is rare

Generalizes `LeanPcs.Zk.Step.M2Le` (`Proofs/leanpcs`) from leanPCS's zero-knowledge layout to any `ZkLayout`.

`m2_le_proved : M2Le`: in the Merkle-lazy world on the honest table, two leaves of the planted
trees have the same bytes with probability at most `m2Error`.

* `prEvent_m2_le` (`M2Planted.lean`): the planted leaves of the log are those of the first masks
  the commitment tries.
* `ZkLayoutM2.plantedCollide`, a fact on the layout: two rows of tables with uniform masks are
  equal rarely.
-/

@[expose] public section

-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutM2]

/-- **`M2` is rare.** -/
theorem m2_le_proved : M2Le := fun env ↦
  prEvent_m2_le (fun _ _ data hv ↦ ZkLayoutM2.plantedCollide hv data) env

end LeanPcs.Zk.Masked

end
