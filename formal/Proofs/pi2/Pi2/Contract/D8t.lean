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
  (0x8cba1a47a514fad3777628663709c074351464825e9eb5c322af44f6f972479b,
    0x212127bcc1718304000000000000000000000000000000000000000000000000,
    0x2964c8296ce694bd5680a90ff8764379f25c9c717e901bb4)

theorem d8t_check : factsCheck .values d8tNodes Data.d8tSpec d8tSetup = true := by decide +kernel

/-- **D8t's contract is its verifier**, given the deployment's evaluated facts. -/
theorem d8t_contract (hD : Deployed .values Data.d8tSpec) : Security.Contracts.Pi2ContractIsVerifier .values := by
  obtain ⟨R, rsF, hF⟩ := facts_of_check d8t_nodes d8t_check
  exact contract_eq_verifyFrame hF hD

end Pi2.Contract

end
