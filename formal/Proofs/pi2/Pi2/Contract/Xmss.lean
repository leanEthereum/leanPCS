module

public import Pi2.Contract.Main
public import LeanPCS.Spec.Inner.View

/-!
# π2's contracts at the deployment are its verifiers

The replay of each fold's verifier against its contract's graph, evaluated in the kernel (`d8t_check`, `s32_check`),
and so each contract's function is the verifier's on every calldata (`isVerifier`).
-/

open LeanPCS

@[expose] public section

namespace Pi2.Contract.Xmss

open Spec Spec.Evm Spec.Pi2 Spec.Inner

/-- The nodes of the contracts' graphs, as lists. -/
def nodes : Fold → List Node
  | .values => Release.Xmss.d8tNodes0.toList ++ Release.Xmss.d8tNodes1.toList ++
      Release.Xmss.d8tNodes2.toList
  | .block => Release.Xmss.s32Nodes0.toList ++ Release.Xmss.s32Nodes1.toList ++
      Release.Xmss.s32Nodes2.toList ++ Release.Xmss.s32Nodes3.toList ++ Release.Xmss.s32Nodes4.toList

theorem nodes_eq (fold : Fold) : (Release.xmss.contract fold).nodes.toList = nodes fold := by
  cases fold <;> simp [Release.xmss, Release.Xmss.contract, Release.Xmss.d8tGraph, Release.Xmss.s32Graph,
    nodes]

theorem d8t_check : factsCheck (Release.xmss.sigma .values) (Release.xmss.contract .values) (nodes .values)
    (View.xmss .values) (rootWords (Release.xmss.sigma .values)) = true := by decide +kernel

-- The kernel evaluates S32's contract facts (`decide +kernel`) past its default recursion depth.
set_option maxRecDepth 100000 in
theorem s32_check : factsCheck (Release.xmss.sigma .block) (Release.xmss.contract .block) (nodes .block)
    (View.xmss .block) (rootWords (Release.xmss.sigma .block)) = true := by decide +kernel

/-- **The deployment's released contracts are π2's verifiers.** -/
theorem isVerifier : IsVerifier Release.xmss View.xmss :=
  isVerifier_of_check nodes_eq fun | .values => d8t_check | .block => s32_check

end Pi2.Contract.Xmss

end
