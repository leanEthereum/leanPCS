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

open Spec Spec.Evm Spec.Pi2 Base.Evm LeanVM.Parameters

/-- D8t's graph's nodes, as a list. -/
def d8tNodes : List Node := Data.d8tNodes0.toList ++ Data.d8tNodes1.toList ++ Data.d8tNodes2.toList

theorem d8t_nodes : (Fold.values).graph.nodes.toList = d8tNodes := by
  simp [Fold.graph, Data.d8tGraph, d8tNodes]

/-- The words of D8t's setup commitment in its contract. -/
def d8tSetup : Nat × Nat × Nat :=
  (0xcb57c66e378f13eb307677abf0be57965fa611e62a353330fa933ab130d9d719,
    0xf44193544e218cfd000000000000000000000000000000000000000000000000,
    0x34a5dd1b5409ce8e04d8809b28e16925fb96d215cd00dc61)

set_option maxRecDepth 100000 in
theorem d8t_check : factsCheck .values d8tNodes Data.d8tSpec d8tSetup = true := by decide +kernel

/-- **D8t's contract is its verifier**, given the deployment's evaluated facts. -/
theorem d8t_contract (hD : Deployed .values Data.d8tSpec) : Security.Contracts.Pi2ContractIsVerifier .values := by
  obtain ⟨R, rsF, hF⟩ := facts_of_check d8t_nodes d8t_check
  exact contract_eq_verifyFrame hF hD

end Pi2.Contract

end
