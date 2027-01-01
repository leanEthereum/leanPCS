-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import LeanPCS.Spec.Cantor
public import LeanPCS.Spec.Membership.Domain

/-!
# The two Cantor bases agree

**`beta_agree`**: the univariate verifier's basis (`Spec.Pi1.beta`, 32 vectors) is the transform's first 32
(`Spec.Membership.betaAt`), by the kernel. On the statement alone, so that the kernel checks it early in the build.
-/

open LeanPCS

@[expose] public section

namespace Pi1.Stack

/-- The univariate verifier's Cantor basis is the transform's first 32 vectors. -/
theorem beta_agree : ∀ k : Fin 32, Spec.Pi1.beta.getD k.val 0 = Spec.Membership.betaAt k.val := by
  decide +kernel

end Pi1.Stack

end
