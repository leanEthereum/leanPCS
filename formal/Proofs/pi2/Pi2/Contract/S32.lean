module

public import Pi2.Contract.Main
public import Pi2.Contract.Data.S32Spec

/-!
# S32's contract is its verifier

The replay of S32's verifier (the block fold) against its contract's graph, evaluated in the kernel
(`s32_check`), and so the contract's function is the verifier's on every calldata, given the deployment's evaluated
facts (`s32_contract`).
-/

@[expose] public section

namespace Pi2.Contract

open Spec Spec.Evm Spec.Pi2

/-- S32's graph's nodes, as a list. -/
def s32Nodes : List Node :=
  Data.s32Nodes0.toList ++ Data.s32Nodes1.toList ++ Data.s32Nodes2.toList ++ Data.s32Nodes3.toList ++
    Data.s32Nodes4.toList

theorem s32_nodes : (Fold.block).graph.nodes.toList = s32Nodes := by
  simp [Fold.graph, Data.s32Graph, s32Nodes]

/-- The words of S32's setup commitment in its contract. -/
def s32Setup : Nat × Nat × Nat :=
  (0x93531c3ad9e3ac2e155f2ce0e8abdafb8b82edd0aa64ca690c134d5c26a6c72d,
    0x67c9b037685aa5c9000000000000000000000000000000000000000000000000,
    0xefc33629902e64cecde46a8bae5c59a3c3f6ca4e11c82c7b)

-- The kernel evaluates S32's contract facts (`decide +kernel`) past its default recursion depth.
set_option maxRecDepth 100000 in
theorem s32_check : factsCheck .block s32Nodes Data.s32Spec s32Setup = true := by decide +kernel

/-- **S32's contract is its verifier**, given the deployment's evaluated facts. -/
theorem s32_contract (hD : Deployed .block Data.s32Spec) : Security.Contracts.Pi2ContractIsVerifier .block := by
  obtain ⟨R, rsF, hF⟩ := facts_of_check s32_nodes s32_check
  exact contract_eq_verifyFrame hF hD

end Pi2.Contract

end
