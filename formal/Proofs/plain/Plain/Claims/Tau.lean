-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.Claims.Tau

/-!
# The rows' polynomial's coefficients at `2^22` rows

Both verifiers use `rowsVanishing 23`, checked by the kernel in `Membership.Claims.Tau`, and the same offset `gammaE`.
-/

@[expose] public section

namespace Plain.Claims

export Membership.Claims (tauWords rowsVanishing_23 rowsVanishing_23_lanes tau_system gammaE)

end Plain.Claims

end
