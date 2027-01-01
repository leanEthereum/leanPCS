/-
  LeanPcs.PohligHellman

  For each prime factor `p` of `2^64 - 1`, the element `g^((2^64-1)/p)` of `K^×` as a literal,
  kernel-checked.
-/

module

import LeanPcs.PowN
public import LeanPCS.Spec.Field
import Mathlib.Tactic.NormNum

/-!
# The Pohlig–Hellman constants

`|K^×| = 2^64 - 1 = 3·5·17·257·641·65537·6700417`. For each prime `p`, `phBase p` is the literal
`g^((2^64-1)/p)` (`phBase3_eq`, …, `phBase6700417_eq`): none is `1`, which makes `g` a generator
of `K^×` (`orderOf_g`, `LeanPcs.Generator`).

The seven words are literals, checked here by `decide +kernel` on the words of the
exponentiations by squaring (`g_pow_eq`, `powLoopN`, on native operations of `ℕ`). This module
imports the field and the exponentiation on words (`PowN`) only.
-/

open LeanPCS

@[expose] public section

namespace LeanPcs.PohligHellman

open Spec.Field

/-- `g^((2^64-1)/3)`, of order `3`. -/
def phBase3 : K := K.ofBits 0x19c9369f278adc02
/-- `g^((2^64-1)/5)`, of order `5`. -/
def phBase5 : K := K.ofBits 0x5db84357ce785d09
/-- `g^((2^64-1)/17)`, of order `17`. -/
def phBase17 : K := K.ofBits 0x0cf7b828f270c0db
/-- `g^((2^64-1)/257)`, of order `257`. -/
def phBase257 : K := K.ofBits 0x56dfcf872019d0c1
/-- `g^((2^64-1)/641)`, of order `641`. -/
def phBase641 : K := K.ofBits 0x6bf808f7824282a2
/-- `g^((2^64-1)/65537)`, of order `65537`. -/
def phBase65537 : K := K.ofBits 0x1c1e79669b95a7ce
/-- `g^((2^64-1)/6700417)`, of order `6700417`. -/
def phBase6700417 : K := K.ofBits 0x00f542601703f991

/-- `g^e` for `e < 2^64` is `K.ofBits` of a word the kernel computes by native operations. -/
private theorem g_pow_eq (e : ℕ) (he : e < 2 ^ 64) :
    g ^ e = K.ofBits (PowN.powLoopN 64 1 2 e) := K.pow_eq_ofBits_powLoopN 2 e he

theorem phBase3_eq : phBase3 = g ^ ((2 ^ 64 - 1) / 3) := by
  rw [g_pow_eq _ (by norm_num)]; exact congrArg K.ofBits (by decide +kernel)
theorem phBase5_eq : phBase5 = g ^ ((2 ^ 64 - 1) / 5) := by
  rw [g_pow_eq _ (by norm_num)]; exact congrArg K.ofBits (by decide +kernel)
theorem phBase17_eq : phBase17 = g ^ ((2 ^ 64 - 1) / 17) := by
  rw [g_pow_eq _ (by norm_num)]; exact congrArg K.ofBits (by decide +kernel)
theorem phBase257_eq : phBase257 = g ^ ((2 ^ 64 - 1) / 257) := by
  rw [g_pow_eq _ (by norm_num)]; exact congrArg K.ofBits (by decide +kernel)
theorem phBase641_eq : phBase641 = g ^ ((2 ^ 64 - 1) / 641) := by
  rw [g_pow_eq _ (by norm_num)]; exact congrArg K.ofBits (by decide +kernel)
theorem phBase65537_eq : phBase65537 = g ^ ((2 ^ 64 - 1) / 65537) := by
  rw [g_pow_eq _ (by norm_num)]; exact congrArg K.ofBits (by decide +kernel)
theorem phBase6700417_eq : phBase6700417 = g ^ ((2 ^ 64 - 1) / 6700417) := by
  rw [g_pow_eq _ (by norm_num)]; exact congrArg K.ofBits (by decide +kernel)

end LeanPcs.PohligHellman

end
