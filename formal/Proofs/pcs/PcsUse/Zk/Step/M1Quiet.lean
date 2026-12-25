module

public import PcsUse.Zk.Step.M2Planted
public import PcsUse.Zk.Step.Strategy
public import LeanVM.Pcs.Zk.Step.M1Quiet

/-!
# The logged random oracles without the record of the planted leaves

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/M1Quiet.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanVM.Pcs.Zk`), which this module imports.

`loggedBase` appends the leaves of each planted tree to its log, and they depend on the masks.
`quietBase` is `loggedBase` whose record of a planted tree does nothing, so the factorization of
the game as a strategy in an environment (`inRom_lazyGame`) applies to it.

* `quietLog`: a log without its `planted` events, and `quiet_run`: the logged run of a computation
  of the game, its log read through `quietLog`, is its run on `quietBase`.
* `M1On`: the bad event `M1` on a log with the planted leaves given apart, and `m1On_of_m1`.
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`, `[ZkLayoutFacts]`, `[ZkLayoutM2]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts] [ZkLayoutM2]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The bad event, the planted leaves given apart -/

/-- **`M1` on a log is `M1On` on the log without the planted trees**, for any leaves that hold
the planted ones. -/
theorem m1On_of_m1 {log : List LazyEvent} {leaves : List Bytes}
    (hleaves : ∀ data ∈ M2.planted log, data ∈ leaves) (h : M1 log) :
    M1On leaves (quietLog log) := by
  obtain ⟨data, before, after, rfl, hopen, event, hevent, hdata⟩ := h
  refine ⟨data, quietLog before, quietLog after, ?_, ?_, ?_⟩
  · simp [quietLog, LazyEvent.isPlanted]
  · exact fun hmem ↦ hopen (List.mem_of_mem_filter hmem)
  · exact hleaves data (List.mem_flatMap.2 ⟨event, hevent, hdata⟩)

end LeanPcs.Zk.Masked

end
