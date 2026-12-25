module

public import LeanPcs.Zk.Masked.Step.M2Planted

/-!
# `M2` is rare

`m2_le_proved : M2Le`: in the Merkle-lazy world on the honest table, two leaves of the planted
trees have the same bytes with probability at most `m2Error`.

* `prEvent_m2_le` (`M2Planted.lean`): the planted leaves of the log are those of the first masks
  the commitment tries.
* `ZkLayoutM2.plantedCollide`, a fact on the layout: two rows of tables with uniform masks are
  equal rarely.
-/

@[expose] public section


namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

/-- **`M2` is rare.** -/
theorem m2_le_proved [ZkLayoutM2 L] : M2Le L := fun env ↦
  prEvent_m2_le (fun _ _ data hv ↦ ZkLayoutM2.plantedCollide hv data) env

end LeanPcs.Zk.Masked

end
