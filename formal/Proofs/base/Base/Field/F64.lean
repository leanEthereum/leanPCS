-- Ported from b928045d:formal/legacy/Field/F192.lean (this repository; MIT OR Apache-2.0, see AGENTS.md). The field is
-- CompPoly's `BF64` (https://github.com/Verified-zkEVM/CompPoly, `CompPoly/Fields/Binary/BF64`, Apache-2.0). Changes:
-- module style, `F64` and its bits only.
module

public import CompPoly.Fields.Binary.BF64
public import Common.FieldBridge
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# `F64`, the base field of `crates/primitives`

`F64 = GF(2)[x] / (x^64 + x^4 + x^3 + x + 1)` (`crates/primitives/src/field/gf2_64.rs`), CompPoly's `BF64`: a 64-bit
word whose bit `i` is the coefficient of `x^i` (Rust's `F64(u64)`), the statement's `K` as a field
(`F64.ringEquivK`).

* `F64.ofU64 w` (`F64(w)`), `F64.ofNat n` (`n as u64`), `F64.G` (`F64::G`, `x`);
* the bits: `F64.G_pow` (`x^j` is the word `1 << j` for `j < 64`), `F64.sum_testBit` (a word is the sum of its bits'
  powers of `x`).
-/

open LeanVM.Parameters
open CompPoly.Extension Polynomial BinaryField

namespace Primitives

/-- **`F64`**, `GF(2)[x] / (x^64 + x^4 + x^3 + x + 1)` (`crates/primitives/src/field/gf2_64.rs`),
CompPoly's `BF64`: a 64-bit word, bit `i` the coefficient of `x^i`. -/
abbrev F64 : Type := BF64

namespace F64

/-- `F64(w)`: the element whose bit `i` is bit `i` of `w`. -/
def ofU64 (w : UInt64) : F64 := BF64.ofBitVec w.toBitVec

/-- `F64(n as u64)`: the word `n mod 2^64`. -/
def ofNat (n : ℕ) : F64 := BF64.ofBitVec (BitVec.ofNat 64 n)

/-- **`F64::G = F64(2)`**: the element `x`. -/
def G : F64 := ofU64 2

/-- The polynomial of an element determines it. -/
theorem toPolyBF64_injective : Function.Injective BF64.toPolyBF64 := fun _ _ h =>
  BF64.toQuot_injective (congrArg (AdjoinRoot.mk BF64.basePoly) h)

/-- The polynomial of an element, as an additive map. -/
noncomputable def toPolyHom : F64 →+ (ZMod 2)[X] where
  toFun := BF64.toPolyBF64
  map_zero' := BF64.toPolyBF64_zero
  map_add' := BF64.toPolyBF64_add

theorem toPolyHom_apply (a : F64) : toPolyHom a = BF64.toPolyBF64 a := rfl

theorem toPolyBF64_ofNat (n : ℕ) :
    BF64.toPolyBF64 (ofNat n) = ∑ i : Fin 64, if n.testBit i then X ^ (i : ℕ) else 0 := by
  show toPoly (BitVec.ofNat 64 n) = _
  unfold toPoly
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [BitVec.getLsb_eq_getElem, Fin.getElem_fin, BitVec.getElem_eq_testBit_toNat,
    BitVec.toNat_ofNat]
  rw [Nat.testBit_mod_two_pow]
  simp [i.isLt]

/-- **`x^j` is the word `1 << j`** for `j < 64`. -/
theorem G_pow (j : ℕ) (hj : j < 64) : G ^ j = ofNat (1 <<< j) := by
  apply BF64.toQuot_injective
  rw [BF64.toQuot_npow]
  have hG : BF64.toPolyBF64 G = X := by
    show toPoly ((1 <<< 1 : ℕ) : BitVec 64) = X
    rw [toPoly_one_shiftLeft 1 (by norm_num), pow_one]
  have hj' : BF64.toPolyBF64 (ofNat (1 <<< j)) = X ^ j := toPoly_one_shiftLeft j hj
  simp only [BF64.toQuot, hG, hj', map_pow]

theorem toPolyBF64_G_pow (j : ℕ) (hj : j < 64) : BF64.toPolyBF64 (G ^ j) = X ^ j := by
  rw [G_pow j hj]
  exact toPoly_one_shiftLeft j hj

/-- The polynomial of a sum of powers `x^i`, `i < 64`. -/
theorem toPolyBF64_sum (b : Fin 64 → Bool) :
    BF64.toPolyBF64 (∑ i : Fin 64, if b i then G ^ (i : ℕ) else 0)
      = ∑ i : Fin 64, if b i then X ^ (i : ℕ) else 0 := by
  rw [← toPolyHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [apply_ite toPolyHom, map_zero, toPolyHom_apply, toPolyBF64_G_pow _ i.isLt]

/-- **A word is the sum of its bits' powers of `x`.** -/
theorem sum_testBit (n : ℕ) :
    (∑ i : Fin 64, if n.testBit i then G ^ (i : ℕ) else 0) = ofNat n := by
  apply toPolyBF64_injective
  rw [toPolyBF64_sum fun i => n.testBit i, toPolyBF64_ofNat]

/-- **`F64` is the statement's `K`**, as fields: the word unchanged (`common`'s `K.ringEquivBF`). -/
def ringEquivK : F64 ≃+* K := K.ringEquivBF.symm

end F64

end Primitives

end
