module

public import PcsUse.Zk.Step.M2Planted

/-!
# `M2` is rare

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/M2Le.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`.

`m2_le_proved : M2Le`: in the Merkle-lazy world on the honest table, two leaves of the planted
trees have the same bytes with probability at most `m2Error`.

* `prEvent_m2_le` (`M2Planted.lean`): the planted leaves of the log are those of the first masks
  the commitment tries.
* `ZkLayoutM2.plantedCollide`, a fact on the layout: two rows of tables with uniform masks are
  equal rarely.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutM2]

/-- **`M2` is rare.** -/
theorem m2_le_proved : M2Le := fun distinguisher ↦
  prEvent_m2_le (fun _ _ data hv ↦ ZkLayoutM2.plantedCollide hv data) distinguisher

end LeanPcs.Zk.Masked

end
