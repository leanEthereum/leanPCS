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

open Spec Spec.Evm Spec.Pi2 Base.Evm LeanVM.Parameters

/-- S32's graph's nodes, as a list. -/
def s32Nodes : List Node :=
  Data.s32Nodes0.toList ++ Data.s32Nodes1.toList ++ Data.s32Nodes2.toList ++ Data.s32Nodes3.toList ++
    Data.s32Nodes4.toList

theorem s32_nodes : (Fold.block).graph.nodes.toList = s32Nodes := by
  simp [Fold.graph, Data.s32Graph, s32Nodes]

/-- The words of S32's setup commitment in its contract. -/
def s32Setup : Nat × Nat × Nat :=
  (0x14a0dacc355629b6422bf80be9dde707dcda9f3b11b6d26e9114165a880114fa,
    0x5b2dfda3fb90cbf7000000000000000000000000000000000000000000000000,
    0x2da101eb2136d6fc8aaefde7da48c6badbca9f3aaa1d80fb)

-- The kernel evaluates S32's contract facts (`decide +kernel`) past its default recursion depth.
set_option maxRecDepth 100000 in
theorem s32_check : factsCheck .block s32Nodes Data.s32Spec s32Setup = true := by decide +kernel

/-- **S32's contract is its verifier**, given the deployment's evaluated facts. -/
theorem s32_contract (hD : Deployed .block Data.s32Spec) : Security.Contracts.Pi2ContractIsVerifier .block := by
  obtain ⟨R, rsF, hF⟩ := facts_of_check s32_nodes s32_check
  exact contract_eq_verifyFrame hF hD

end Pi2.Contract

end
