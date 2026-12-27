-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from
-- `Proofs/membership/Membership/Claims/Tau.lean` (`rowsVanishing 23`), at `2^23` rows (`rowsVanishing 24`).
module

public import Membership.Claims.Tau

/-!
# The rows' polynomial's coefficients at `2^23` rows, by kernel evaluation

`Spec.Membership.rowsVanishing 24` (`τ`, the Gauss–Jordan solution of `23` equations over `K`: `Z_{R'} = Σ_k τ_k w_k`
vanishing on `R' = span(β₁ … β₂₃)`) evaluated by the kernel with `K`'s product on the lanes' values, through
membership's `rowsVanishing_of`; the system it solves (`tau_system`); the copy slot's offset in `E` (`gammaE`).
-/

@[expose] public section

namespace Plain.Claims

open Spec.Field Spec.Membership Base.KernelMul

/-- `rowsVanishing 24`'s words. -/
def tauWords : List UInt64 :=
  [17879163562780564263, 17055185848494913755, 2225506404898729737, 13827556616279943737, 12148747303602528547,
    510804164171527245, 17944273294020421555, 5511879122447058660, 6034488062260325265, 13330857336382019893,
    463870435033301593, 16457627933104188146, 12063296794945338957, 18227005656196225602, 6213202520504290978,
    13447820929095314961, 17360363564583237258, 172038408986263281, 6035323507255590290, 13580614399545892658,
    12915054494782385820, 4673851834203730469, 6816756119308785549, 1]

/-- **`rowsVanishing 24`**, by the kernel. -/
theorem rowsVanishing_24 : rowsVanishing 24 = tauWords.map K.ofLane :=
  Membership.Claims.rowsVanishing_of (by decide +kernel)

/-- **`rowsVanishing 24`, as words.** -/
theorem rowsVanishing_24_lanes : (rowsVanishing 24).map K.lane = tauWords := by
  rw [rowsVanishing_24]
  rfl

/-- **The system `τ` solves**: `Σ_k τ_k w_k(β_j) = 0` for `1 ≤ j ≤ 23` (`w_k(β_j) = β_{j−k}`), by kernel
evaluation with `mulNat`. -/
theorem tau_system : ∀ j < 24, 1 ≤ j →
    ((List.range 24).map fun k ↦ (if k ≤ j then betaAt (j - k) else 0) * K.ofLane (tauWords.getD k 0)).sum = 0 := by
  have h : ∀ j < 24, 1 ≤ j → ((List.range 24).map fun k ↦
      mulNat (if k ≤ j then betaAt (j - k) else 0) (K.ofLane (tauWords.getD k 0))).sum = 0 := by
    decide +kernel
  simpa only [mul_eq_mulNat] using h

/-- The copy slot's shifted offset `γ + 1 = gamma1 (2^24)`, in `E`. -/
def gammaE : E := ofK (gamma1 (2 ^ 24))

end Plain.Claims

end
