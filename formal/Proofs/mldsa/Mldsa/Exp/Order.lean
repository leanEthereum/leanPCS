-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import LeanPcs.Generator
public import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.NormNum

/-!
# Exponent integers: `g^e` for `e ∈ ℤ`, and when `g^u = g^v` gives `u = v`

The circuit (`crates/mldsa/circuit/src/gadgets.rs`) holds an integer `e` as the cell `g^e`, `g = x` (`Spec.Field.g`),
of order `N = 2^64 − 1` (`LeanPcs.Generator.orderOf_g`, a kernel-checked certificate, reused here). This module:

- `gz e`, `g^e` for an integer `e` (a power in `K^×`), and the Rust's `gexp(e) = 2^(e mod N)`: `gz_eq_pow_emod`;
- its arithmetic: `gz_add`, `gz_mul_nat` (`(g^e)^n = g^(e·n)`), `gz_ne_zero`;
- injectivity: `gz_eq_gz_iff` (`g^u = g^v ↔ u ≡ v mod N`) and `eq_of_gz_eq` (`|u − v| < N` gives `u = v`).
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Exp

open Spec.Field LeanPcs.Generator

/-- `N = 2^64 − 1`: `|K^×|`, the order of `g` (`ORDER` in `gadgets.rs`). -/
abbrev N : ℕ := 2 ^ 64 - 1

/-- `g = x` as a unit of `K`. -/
def gU : Kˣ := Units.mk0 g g_ne_zero

/-- `g^e` for an integer `e`: the cell of the exponent integer `e`. -/
def gz (e : ℤ) : K := ((gU ^ e : Kˣ) : K)

/-- The unit `gU` is `g`. -/
theorem gU_val : ((gU : Kˣ) : K) = g := Units.val_mk0 _

/-- `g` has order `N` in `K^×`. -/
theorem orderOf_gU : orderOf gU = N := by
  rw [← orderOf_units, gU_val, orderOf_g]

/-- `g^0 = 1`. -/
@[simp] theorem gz_zero : gz 0 = 1 := by
  simp only [gz, zpow_zero, Units.val_one]

/-- `g^(a + b) = g^a · g^b`. -/
theorem gz_add (a b : ℤ) : gz (a + b) = gz a * gz b := by
  simp only [gz, zpow_add, Units.val_mul]

/-- `g^e` is never `0`: an exponent integer's cell is a unit. -/
theorem gz_ne_zero (e : ℤ) : gz e ≠ 0 := Units.ne_zero _

/-- `g^(a − b) · g^b = g^a`. -/
theorem gz_sub_mul (a b : ℤ) : gz (a - b) * gz b = gz a := by
  rw [← gz_add, sub_add_cancel]

/-- `g^n` for a natural `n` is the monoid power `g^n`. -/
theorem gz_natCast (n : ℕ) : gz n = g ^ n := by
  simp only [gz, zpow_natCast, Units.val_pow_eq_pow_val, gU_val]

/-- `(g^e)^n = g^(e·n)`: scaling an exponent integer by a constant is a power. -/
theorem gz_mul_nat (e : ℤ) (n : ℕ) : gz (e * n) = gz e ^ n := by
  simp only [gz, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]

/-- `g^u = g^v` exactly when `u ≡ v (mod N)`. -/
theorem gz_eq_gz_iff (u v : ℤ) : gz u = gz v ↔ u ≡ v [ZMOD (N : ℤ)] := by
  rw [gz, gz, Units.val_inj, zpow_eq_zpow_iff_modEq, orderOf_gU]

/-- The Rust's `gexp(e) = F64(2).pow(e.rem_euclid(N))` is `g^e`. -/
theorem gz_eq_pow_emod (e : ℤ) : gz e = g ^ (e % (N : ℤ)).toNat := by
  have hN : (0 : ℤ) < (N : ℤ) := by norm_num [N]
  rw [← gz_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hN.ne'), gz_eq_gz_iff]
  exact (Int.mod_modEq e N).symm

/-- Injectivity in a window: `g^u = g^v` with `|u − v| < N` gives `u = v`. -/
theorem eq_of_gz_eq {u v : ℤ} (h : gz u = gz v) (hd : |u - v| < (N : ℤ)) : u = v := by
  have hdvd : (N : ℤ) ∣ u - v := Int.ModEq.dvd ((gz_eq_gz_iff v u).1 h.symm)
  exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hdvd hd)

end Mldsa.Exp

end
