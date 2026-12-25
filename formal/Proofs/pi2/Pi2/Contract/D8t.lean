module

public import Pi2.Contract.Main
public import Pi2.Contract.Data.D8tSpec

/-!
# D8t's contract is its verifier

The replay of D8t's verifier against its contract's graph, evaluated in the kernel (`d8t_check`), and so the
contract's function is the verifier's on every calldata, given the deployment's evaluated facts (`d8t_contract`).
-/

@[expose] public section

namespace Pi2.Contract

open Spec Spec.Evm Spec.Pi2

/-- D8t's graph's nodes, as a list. -/
def d8tNodes : List Node := Data.d8tNodes0.toList ++ Data.d8tNodes1.toList ++ Data.d8tNodes2.toList

theorem d8t_nodes : (Fold.values).graph.nodes.toList = d8tNodes := by
  simp [Fold.graph, Data.d8tGraph, d8tNodes]

/-- The words of D8t's setup commitment in its contract. -/
def d8tSetup : Nat × Nat × Nat :=
  (0xbfa62c6776d36de77813a8c47cb88d930863c194dd58a7cbb70ddddb225dbbb5,
    0xacb4bbcf95a99833000000000000000000000000000000000000000000000000,
    0x1e30c4bdb00e53da48f6080845c59089a349eb33a4d00035)

theorem d8t_check : factsCheck .values d8tNodes Data.d8tSpec d8tSetup = true := by decide +kernel

/-- **D8t's contract is its verifier**, given the deployment's evaluated facts. -/
theorem d8t_contract (hD : Deployed .values Data.d8tSpec) : Security.Contracts.Pi2ContractIsVerifier .values := by
  obtain ⟨R, rsF, hF⟩ := facts_of_check d8t_nodes d8t_check
  exact contract_eq_verifyFrame hF hD

end Pi2.Contract

end
