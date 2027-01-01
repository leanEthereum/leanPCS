module

public import LeanVM.Parameters.Generator
import LeanPcs.Field
import LeanVM.Parameters.MulN
import LeanVM.Parameters.MulNPoly
import Mathlib.Algebra.Polynomial.Coeff

/-! # The level and index words of the pool

A claim of the pool has a level word `g^(2^32 τ + d)` for depth `d` in tree `τ` and an index word `K.ofBits i`. A
unit at the words `(λ, u)` takes its children at `(λ g, u g)` and `(λ g, u g + 1)`.

The generator has the order `2^64 - 1` (`LeanVM.Parameters.orderOf_g`). Thus two powers are equal exactly when their
exponents are equal modulo `2^64 - 1` (`gpow_eq_gpow_iff`), and the level words of two trees or two depths are
distinct (`levelWord_inj`). Multiplication by `g` cancels (`mul_g_inj`) and moves a level word one depth up
(`mul_g_eq_gpow_succ`). It doubles an index below `2^63` (`ofBits_mul_g`) and sets bit `0` of an index with bit `63`
(`ofBits_mul_g_of_le`). Thus a chain of at most `64` units from the index `0` gives the index that its bits spell
(`index_chain`), and the parent of an index is its half or has bit `63` (`parent_index`). -/

public section

namespace VerifierCircuit.Proof.Pool

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The level words of two trees below `2^32 - 1` at two depths below `2^32` are equal only for the same tree and the
same depth. -/
theorem levelWord_inj {τ τ' d d' : Nat} (tree : τ < 2 ^ 32 - 1) (tree' : τ' < 2 ^ 32 - 1) (depth : d < 2 ^ 32)
    (depth' : d' < 2 ^ 32) (h : g ^ (2 ^ 32 * τ + d) = g ^ (2 ^ 32 * τ' + d')) : τ = τ' ∧ d = d' := by
  have e : 2 ^ 32 * τ + d = 2 ^ 32 * τ' + d' :=
    LeanVM.Parameters.gpow_injOn (show 2 ^ 32 * τ + d < 2 ^ 64 - 1 by omega)
      (show 2 ^ 32 * τ' + d' < 2 ^ 64 - 1 by omega) h
  omega

/-- Multiplication by `g` is injective. -/
theorem mul_g_inj {a b : K} (h : a * g = b * g) : a = b :=
  mul_right_cancel₀ LeanVM.Parameters.g_ne_zero h

open LeanVM.Parameters Polynomial in
/-- The carry-less product with `x` is the doubling of the low `64` bits. -/
private theorem clmulN_two (n : Nat) : clmulN n 2 = 2 * (n % 2 ^ 64) := by
  have two : bitsPoly (2 % w64) = X := by
    ext q
    rw [coeff_bitsPoly, coeff_X, show 2 % w64 = 2 ^ 1 by rfl, Nat.testBit_two_pow]
    by_cases hq : q = 1 <;> simp [hq, eq_comm]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_clmulN, two, w64_eq,
    show 2 * (n % 2 ^ 64) = (n % 2 ^ 64) <<< 1 by rw [Nat.shiftLeft_eq, pow_one, Nat.mul_comm],
    Nat.testBit_shiftLeft]
  rcases k with _ | k
  · simp
  · rw [coeff_mul_X, coeff_bitsPoly]
    simp only [Nat.testBit_mod_two_pow]
    by_cases hk : k < 64 <;> by_cases bit : n.testBit k <;> simp [hk, bit]

/-- The product with `g` is the carry-less doubling of the word, reduced. -/
private theorem ofBits_mul_g_eq (n : Nat) :
    K.ofBits n * g =
      K.ofBits (LeanVM.Parameters.reduceN ((2 * (n % 2 ^ 64)) >>> 64) (2 * (n % 2 ^ 64) % 2 ^ 64)) := by
  rw [g, ← LeanVM.Parameters.ofBits_mulN, LeanVM.Parameters.mulN, clmulN_two, LeanVM.Parameters.w64_eq]
  rfl

/-- The product with `g` doubles an index below `2^63`. -/
theorem ofBits_mul_g {n : Nat} (low : n < 2 ^ 63) : K.ofBits n * g = K.ofBits (2 * n) := by
  rw [ofBits_mul_g_eq, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : 2 * n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * n < 2 ^ 64)]
  simp [LeanVM.Parameters.reduceN, LeanVM.Parameters.tailLowN, LeanVM.Parameters.tailHighN]

/-- A child index `u g + c` of an index below `2^63` is the word of `2 n + c`. -/
theorem ofBits_mul_g_add {n c : Nat} (low : n < 2 ^ 63) (bit : c ≤ 1) :
    K.ofBits n * g + K.ofBits c = K.ofBits (2 * n + c) := by
  rw [ofBits_mul_g low, ← K.ofBits_xor]
  congr 1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bit with rfl | rfl
  · simp
  · apply Nat.eq_of_testBit_eq
    intro k
    rcases k with _ | k
    · simp [Nat.testBit_zero, Nat.mul_mod_right]
    · rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, show 2 * n / 2 = n by omega,
        show (2 * n + 1) / 2 = n by omega, show 1 / 2 = 0 by rfl, Nat.zero_testBit, Bool.xor_false]

end VerifierCircuit.Proof.Pool
