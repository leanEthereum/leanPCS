module

public import PcsUse.Zk.Step.RunIdealDefs
public import PcsUse.Zk.Hybrids
public import LeanVM.Pcs.Zk.Shapes
public import LeanVM.Pcs.Zk.Step.RunIdealQueries

/-!
# The number of opened positions of level `0`

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/RunIdealQueries.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanVM.Pcs.Zk`), which this module imports.

The verifier's sampling of the query positions asks for a count of them and returns that many at
most, on any challenges. With `first.whir.queries + 3 ≤ 2^9` at an admitted layout, the ideal law
of the opened positions gives at most `2^9 - 3` of them.
-/

@[expose] public section

-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec

omit [ZkLayoutFacts] in
/-- **The ideal law of the opened positions gives at most `2^9 - 3` positions**, on an admitted
layout. -/
theorem zkQueries_length_proved {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate) :
    ∀ positions ∈ support (zkQueries n logInvRate), positions.length + 3 ≤ 2 ^ 9 := by
  obtain ⟨first, rest, hl, -, -, hq, -⟩ := ladder_zkValid hvalid.zk
  intro positions hp
  simp only [zkQueries, zkLevels, hl, Option.getD_some, List.head?_cons, support_map,
    Set.mem_image] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  have : (r.getD []).length ≤ first.whir.queries := by
    cases r with
    | none => simp
    | some l => exact sampleQueriesAux_length _ _ _ l hr
  simp only [List.length_map]
  omega

end LeanPcs.Zk.Masked

end
