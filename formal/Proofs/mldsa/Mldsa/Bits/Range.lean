-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Bits.Compare
public import LeanPCS.Spec.Mldsa.Fips204.Params
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Data.Nat.ModEq

/-!
# `z`'s range

`crates/mldsa/circuit/src/circuit.rs`, section "z: range, exponent": each coefficient is 20 bits `v` with
`gt_const(v, 2 · (γ1 − β − 1))` asserted zero, and the integer `z = v − (γ1 − β − 1)` (the exponent
`v + q − (γ1 − β − 1)`, `Mldsa.Bits.Weighted`). `z_sound`: then `|z| < γ1 − β`, FIPS 204's `‖z‖∞ < γ1 − β` on that
coefficient. `gamma1`, `beta`, `zmax` are FIPS 204's constants (`Spec.Mldsa.Fips204`) as the integers the proofs read.
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Bits

/-- FIPS 204's `γ1 = 2^19`, as an integer. -/
def gamma1 : ℤ := Spec.Mldsa.Fips204.gamma1

/-- FIPS 204's `β = τ · η`, as an integer. -/
def beta : ℤ := Spec.Mldsa.Fips204.beta

/-- `γ1 − β − 1 = 524167`, `ZMAX` in the circuit. -/
def zmax : ℕ := Spec.Mldsa.Fips204.gamma1 - Spec.Mldsa.Fips204.beta - 1

variable {F : Type*} [Field F] [CharP F 2]

/-- **`z`'s range, sound**: 20 bits `v` with `gt_const(v, 2 · zmax) = 0` spell `z = val v − zmax` with
`|z| < γ1 − β`. -/
theorem z_sound (v : List Bool) (hv : v.length = 20) (hover : gtConstG (v.map bitF) (2 * zmax) = (0 : F)) :
    |(val v : ℤ) - zmax| < gamma1 - beta := by
  have hle := (gtConstG_eq_zero v (2 * zmax) (by rw [hv]; decide)).mp hover
  rw [abs_lt, show gamma1 - beta = 524168 from rfl]
  rw [show zmax = 524167 from rfl] at hle ⊢
  omega

end Mldsa.Bits

end
