module

public import Base.Evm.Ops
public import LeanPCS.Spec.Membership.Contract

/-!
# The deployed graph

The deployed graph's nodes (`nodesL`) each read only nodes before them, and its value nodes read value nodes
(`replayable`, decided by evaluation): so `Base.Evm`'s node-by-node semantics applies to it (`Base.Evm.W`,
`Base.Evm.V`, `Base.Evm.vals_getD`, …), and its replay looks nodes up in `nodeIndex`.
-/

open LeanPCS

@[expose] public section

namespace Membership.Contract

open Spec Spec.Evm Spec.Membership Base.Evm

/-- The deployed graph's nodes. -/
def nodesL : List Node := Data.graphNodes0 ++ Data.graphNodes1

/-- **The deployed graph is replayable.** -/
theorem replayable : Replayable Data.graph nodesL := Replayable.of_check rfl (by decide +kernel)

/-- The search trees of the deployed graph's nodes (irreducible: only the kernel evaluates them). -/
@[irreducible] def nodeIndex : Base.Evm.Index := Index.of nodesL

/-- `nodeIndex` is sound for the deployed graph's nodes. -/
theorem nodeIndex_sound : nodeIndex.Sound nodesL := by
  unfold nodeIndex
  exact Index.of_sound nodesL

end Membership.Contract

end
