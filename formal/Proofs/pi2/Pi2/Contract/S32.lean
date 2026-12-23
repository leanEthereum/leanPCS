module

public import Pi2.Contract.Main
public import Pi2.Contract.Data.S32Spec

/-!
# S32's contract is its verifier

The replay of S32's verifier (the sumcheck fold) against its contract's graph, evaluated in the kernel
(`s32_check`), and so the contract's function is the verifier's on every calldata, given the deployment's evaluated
facts (`s32_contract`).
-/

@[expose] public section

namespace Pi2.Contract

open Spec Spec.Evm Spec.Pi2 Base.Evm LeanVM.Parameters

/-- S32's graph's nodes, as a list. -/
def s32Nodes : List Node :=
  Data.s32Nodes0.toList ++ Data.s32Nodes1.toList ++ Data.s32Nodes2.toList ++ Data.s32Nodes3.toList ++
    Data.s32Nodes4.toList ++ Data.s32Nodes5.toList

theorem s32_nodes : (Fold.sumcheck).graph.nodes.toList = s32Nodes := by
  simp [Fold.graph, Data.s32Graph, s32Nodes]

/-- The words of S32's setup commitment in its contract. -/
def s32Setup : Nat × Nat × Nat :=
  (0x6342a6156c088c548285de48240833e4177e5f4c4b742bb8ce6bae02262259c4,
    0xec058c2b2ec8747f000000000000000000000000000000000000000000000000,
    0xebe5e94f3aa96fa5fffe7eaabf1337aa8bb5c23cd2d69995)

set_option maxRecDepth 100000 in
theorem s32_check : factsCheck .sumcheck s32Nodes Data.s32Spec s32Setup = true := by decide +kernel

/-- **S32's contract is its verifier**, given the deployment's evaluated facts. -/
theorem s32_contract (hD : Deployed .sumcheck Data.s32Spec) : Security.Contracts.Pi2ContractIsVerifier .sumcheck := by
  obtain ⟨R, rsF, hF⟩ := facts_of_check s32_nodes s32_check
  exact contract_eq_verifyFrame hF hD

end Pi2.Contract

end
