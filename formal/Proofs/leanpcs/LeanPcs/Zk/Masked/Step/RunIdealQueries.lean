module

public import LeanPcs.Zk.Masked.Step.RunIdealDefs
public import LeanPcs.Zk.Masked.Hybrids
public import LeanPcs.Zk.Shapes
public import LeanPcs.Zk.Step.RunIdealQueries

/-!
# The number of opened positions of level `0`

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk`'s, which this module imports.

The verifier's sampling of the query positions asks for a count of them and returns that many at
most, on any challenges. With `first.whir.queries + 3 ≤ 2^9` at an admitted layout, the ideal law
of the opened positions gives at most `2^9 - 3` of them.
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol
  LeanVM.Protocol.KeccakHash
  LeanPcs.Protocol.Compile LeanVM.Protocol.Verifier LeanPcs.Protocol.Rpm
open OracleComp OracleSpec

/-- **The ideal law of the opened positions gives at most `2^9 - 3` positions**, on an admitted
layout. -/
theorem zkQueries_length_proved {n logInvRate : Nat} (hvalid : L.Valid n logInvRate) :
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
