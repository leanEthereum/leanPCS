-- New here: the deployed prover's step, its reported runs charged once each.
module

public import Membership.Zk.Compose.Real.Couple2
public import Membership.Zk.Compose.Real.BadAssembly

/-!
# The deployed prover's step, assembled

`unifFlags_at` (`Couple2.lean`) is `UnifFlags` (`BadAssembly.lean`), so the deployed prover's reported runs are rare
(`deployedBad_holds`: the second report by a union over the game's calls, every other report a flag of the masked
prover's run, each bounded once, `gapError`), and the first step of membership's zero knowledge holds
(**`realClosePre_holds'`**), given the evaluated `wiringCheck`.
-/

@[expose] public section

namespace Membership.Zk.Compose

/-- **The flags' coupling holds** at every index. -/
theorem unifFlags_holds : UnifFlags := fun σ p index hlog hv st cells ↦ unifFlags_at σ p index hlog hv st cells

/-- **The deployed prover's reported runs are rare**, given `wiringCheck`. -/
theorem deployedBad_holds (hW : Membership.Completeness.wiringCheck = true) : DeployedBad :=
  deployedBad_of_unif unifFlags_holds hW

/-- **The first step of membership's zero knowledge**, given `wiringCheck`. -/
theorem realClosePre_holds' (hW : Membership.Completeness.wiringCheck = true) : RealClosePre :=
  realClosePre_holds (deployedBad_holds hW)

end Membership.Zk.Compose

end
