-- New here: π1-rec4's completeness from the deterministic core and the bus draw's binding.
module

public import Pi1.Complete.Bad.Chain.Point
public import Pi1.Complete.Bad.Chain.Cost

/-!
# π1-rec4's completeness from the core and the bus draw's binding

`completeness_of_binding` (`Bad.Bind.Bound`) with the point draw's recorded chain (`pointChain`), the experiment's
calls (`expCost`) and the openings' bound at the honest run's calls (`openingBounds`, `proverCalls_le`) discharged:
**`completeness_of_bus`** leaves the deterministic core (`CoreAccepts`) and the bus draw's binding (`BusBound`, its
collisions `Col` at most `2^1282 + 2^1089` a pair of calls).
-/

@[expose] public section

namespace Pi1.Complete.Bad

open LeanVM.Semantics Spec Spec.Pi1 Security.Pi1

/-- **π1-rec4's completeness** from the deterministic core at the degenerate challenges and the bus draw's binding. -/
theorem completeness_of_bus {bind : Common.PermutationEdges KeccakState → Spec.Bytes → Option Spec.Pi1.Prover.Trace}
    {Col : Deployment → EdgeBad} {k : ℕ} (hcore : CoreAccepts (Degenerate Core.BadT)) (hk : k ≤ 2 ^ 1282 + 2 ^ 1089)
    (hcol : ∀ d, SparseLen (Col d) fun L ↦ L * k) (hbus : BusBound bind Col) : Security.Pi1.Completeness :=
  completeness_of_binding hcore hk hcol le_rfl expCost hbus pointChain openingBounds proverCalls_le

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.completeness_of_bus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.completeness_of_bus
