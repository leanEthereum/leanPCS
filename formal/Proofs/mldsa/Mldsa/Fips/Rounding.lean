-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Bits.Decompose
public import Mldsa.Bits.Range
public import Mldsa.Ntt.Bounds
public import LeanPCS.Spec.Mldsa.Fips204.Rounding

/-!
# The circuit's range is FIPS 204's norm bound

`normInf_of_abs_lt`: a coefficient of absolute value below `q/2` has FIPS's `‖·‖∞` its absolute value, so the
circuit's `|z| < γ1 − β` (`Mldsa.Bits.z_sound`) is FIPS's `‖z‖∞ < γ1 − β` (`normInf_lt_of_abs_lt`).
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Fips

open Spec.Mldsa.Fips204

/-! ## The norm -/

/-- A coefficient of absolute value below `(q − 1)/2` is its own `mod± q`. -/
theorem modPm_q_of_abs_lt {x : Int} (hx : |x| < 4190208) : modPm x q = x := by
  have hq : ((q : Nat) : Int) = 8380417 := rfl
  have hq2 : ((q / 2 : Nat) : Int) = 4190208 := rfl
  rw [abs_lt] at hx
  unfold modPm
  rw [hq, hq2]
  dsimp only
  split <;> omega

/-- **The norm of a small coefficient**: `‖x‖∞ = |x|` for `|x| < (q − 1)/2`. -/
theorem normInf_of_abs_lt {x : Int} (hx : |x| < 4190208) : (normInf x : Int) = |x| := by
  unfold normInf
  rw [modPm_q_of_abs_lt hx, Int.natCast_natAbs]

/-- **The circuit's range is FIPS's norm bound**: `|x| < γ1 − β` (`Mldsa.Bits.z_sound`) gives `‖x‖∞ < γ1 − β`. -/
theorem normInf_lt_of_abs_lt {x : Int} (hx : |x| < Mldsa.Bits.gamma1 - Mldsa.Bits.beta) :
    normInf x < gamma1 - beta := by
  have hg : Mldsa.Bits.gamma1 - Mldsa.Bits.beta = 524168 := rfl
  have hg' : gamma1 - beta = 524168 := rfl
  rw [hg] at hx
  have h := normInf_of_abs_lt (lt_trans hx (by decide))
  rw [hg']
  omega

end Mldsa.Fips

end
