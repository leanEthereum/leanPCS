-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Plain.Claims.Tau
public import Plain.Basis
public import Membership.Claims.Setup

/-!
# The fixed polynomials of v5p's half domain

Membership's evaluations of `Z'`, `Z_{R'+1}` and the pins' term apply to any wiring at `2^22` rows with pin `k` on
row `k`.
-/

@[expose] public section

namespace Plain.Claims

export Membership.Claims (params params_R' T'_eq_image point_inj23 card_T' vT'_eq vT'_eval tauK tauK_eq tauK_last
  rowsPoly_tauK_basis rowsPoly_tauK_root cons_inj22 rowsPoly_eq_prod rowsNextAt vRows1_eval point_two_pow_23
  gamma1_eq pinPos_eq pinSet_sub prod_pinSet_eval cofPins_mul_nodE vE_eq kap_eq)

end Plain.Claims

end
