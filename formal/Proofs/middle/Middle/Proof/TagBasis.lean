module

public import LeanPCS.Spec.Middle.Domain
public import LeanPCS.Spec.Membership.Domain

/-!
# The tags' basis

The tags' Cantor basis is the additive transform's (`tagBasis_eq`), a long kernel check that reads `Spec` alone. It
has a module of its own, so that a change in M's statement or in the proofs before `WitnessFixed` does not run it
again.
-/

open LeanPCS

@[expose] public section

namespace Middle.Proof

open Spec.Middle

/-- The tags' Cantor basis is the additive transform's, by the kernel. -/
theorem tagBasis_eq : tagBasis = Spec.Membership.beta := by decide +kernel

end Middle.Proof

end
