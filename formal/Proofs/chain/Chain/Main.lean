module

public import Chain.Outer
public import Chain.Target
public import Chain.Bridge
public import Chain.Sound.End

/-!
# The chain's knowledge soundness

π2's soundness on π1 (`OuterSound`) gives the outer reduction (`outerReduction_of`, `Chain.Outer`), with π1's recorded
reading as a value at Keccak-f[1600] (`RecordedPure`). When π1's deployment compiles its recorded graph (`Graphed`), the
evaluated check at every F root gives π2's soundness on π1 (`outerSound_of_checks`).
-/

open LeanPCS

@[expose] public section

namespace Chain

open Security Security.Pi1

variable {d : Deployment} {fold : Spec.Pi2.Fold} {graph : Root → Spec.Record.Graph}

/-- π2's soundness on π1 follows from the evaluated check at every F root. -/
theorem outerSound_of_checks (hg : Graphed d fold graph) (hc : ∀ f, (targetOf d fold graph).setupCheck f = true) :
    OuterSound d fold LeanPcs.pcsExtractor :=
  outerSound_of_target hg ((targetOf d fold graph).pi2Sound_of_checks hc)

end Chain

end
