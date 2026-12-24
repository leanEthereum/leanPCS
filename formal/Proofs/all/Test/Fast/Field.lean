module

public import Test.Fast.KMul
public import Common.FieldLaws
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The fields compiled on `mulK`

`Spec/Field.lean` is compiled with `K`'s bit-by-bit product, and `Fast/FieldCopy.lean` copies it on `K.mulFast`.
Here its definitions that multiply are compiled again (this module imports `Fast/FieldCopy.lean`, so that the copies
after it see its copies), on `K`'s product by integer products (`mulK`,
`Test/Fast/KMul.lean`), each with a `@[csimp]` lemma: these lemmas come after `Fast/FieldCopy.lean`'s, so they are the
ones in force where this module is imported. `E`'s product takes six products of `K` by Karatsuba (`E.mulW`), a
square three (`E.sqW`); the rest are the statement's definitions, compiled here.
-/

namespace Test.Fast

open LeanVM.Parameters

@[expose] public section

/-- `K`'s product instance on `mulK`. -/
@[instance_reducible] def instMulKW : Mul K := ⟨mulK⟩

@[csimp] theorem instMulK_eq : @instMulK = @instMulKW := by
  show (⟨K.mul⟩ : Mul K) = ⟨mulK⟩
  rw [K.mul_eq_mulK]

/-- `E`'s product by Karatsuba: the products of the limbs `p_i = a_i b_i` and of their sums `q_ij`, then
`y^3 = y + 1` (characteristic two). -/
def E.mulKaratsuba (x y : E) : E :=
  let p0 := x.c0 * y.c0
  let p1 := x.c1 * y.c1
  let p2 := x.c2 * y.c2
  let q01 := (x.c0 + x.c1) * (y.c0 + y.c1)
  let q02 := (x.c0 + x.c2) * (y.c0 + y.c2)
  let q12 := (x.c1 + x.c2) * (y.c1 + y.c2)
  ⟨p0 + q12 + p1 + p2, q01 + p0 + q12, q02 + p0 + p1⟩

/-- `E`'s product: three products of `K` when a factor lies in `K`, else Karatsuba's six. -/
def E.mulW (x y : E) : E :=
  if x.c1.lane = 0 ∧ x.c2.lane = 0 then ⟨x.c0 * y.c0, x.c0 * y.c1, x.c0 * y.c2⟩
  else if y.c1.lane = 0 ∧ y.c2.lane = 0 then ⟨x.c0 * y.c0, x.c1 * y.c0, x.c2 * y.c0⟩
  else E.mulKaratsuba x y

theorem K.add_self (z : K) : z + z = 0 := by
  show (⟨z.lane ^^^ z.lane⟩ : K) = ⟨0⟩
  rw [UInt64.xor_self]

theorem K.eq_zero_of_lane {z : K} (h : z.lane = 0) : z = 0 := by
  cases z; cases h; rfl

@[csimp] theorem E.mul_eq_mulW : @E.mul = @E.mulW := by
  funext x y
  show x * y = _
  rw [E.mul_def]
  unfold E.mulW
  split
  · rename_i h
    rw [K.eq_zero_of_lane h.1, K.eq_zero_of_lane h.2]
    refine E.ext_c_iff.mpr ⟨?_, ?_, ?_⟩ <;> simp
  split
  · rename_i h
    rw [K.eq_zero_of_lane h.1, K.eq_zero_of_lane h.2]
    refine E.ext_c_iff.mpr ⟨?_, ?_, ?_⟩ <;> simp
  simp only [E.mulKaratsuba]
  refine E.ext_c_iff.mpr ⟨?_, ?_, ?_⟩
  · simp only
    linear_combination -K.add_self (x.c1 * y.c1) - K.add_self (x.c2 * y.c2)
  · simp only
    linear_combination -K.add_self (x.c0 * y.c0) - K.add_self (x.c1 * y.c1)
  · simp only
    linear_combination -K.add_self (x.c0 * y.c0)

/-- `E`'s product instance on `E.mulW`. -/
@[instance_reducible] def instMulEW : Mul E := ⟨E.mulW⟩

@[csimp] theorem instMulE_eq : @instMulE = @instMulEW := by
  show (⟨E.mul⟩ : Mul E) = ⟨E.mulW⟩
  rw [E.mul_eq_mulW]

/-- `a^(2^k)`, by `k` squarings: `K.powTwoPow` compiled here. -/
def K.powTwoPowW (a : K) : Nat → K
  | 0 => a
  | k + 1 => K.powTwoPowW (a * a) k

@[csimp] theorem K.powTwoPow_eq : @K.powTwoPow = @K.powTwoPowW := by
  funext a k
  induction k generalizing a with
  | zero => rfl
  | succ k ih => exact ih (a * a)

/-- `K.inv`, compiled here. -/
def K.invW (a : K) : K :=
  if a = 0 then 0 else
    let u1 := a
    let u2 := K.powTwoPow u1 1 * u1
    let u3 := K.powTwoPow u2 1 * u1
    let u6 := K.powTwoPow u3 3 * u3
    let u7 := K.powTwoPow u6 1 * u1
    let u14 := K.powTwoPow u7 7 * u7
    let u15 := K.powTwoPow u14 1 * u1
    let u30 := K.powTwoPow u15 15 * u15
    let u31 := K.powTwoPow u30 1 * u1
    let u62 := K.powTwoPow u31 31 * u31
    let u63 := K.powTwoPow u62 1 * u1
    u63 * u63

@[csimp] theorem K.inv_eq : @K.inv = @K.invW := rfl

/-- `K`'s inverse instance on `K.invW`. -/
@[instance_reducible] def instInvKW : Inv K := ⟨K.invW⟩

@[csimp] theorem instInvK_eq : @instInvK = @instInvKW := by
  show (⟨K.inv⟩ : Inv K) = ⟨K.invW⟩
  rw [K.inv_eq]

/-- `K.pow`, compiled here. -/
def K.powW (a : K) (n : Nat) : K := ⟨(powBySquaring n a n 1).lane⟩

@[csimp] theorem K.pow_eq : @K.pow = @K.powW := rfl

/-- `K`'s power instance on `K.powW`. -/
@[instance_reducible] def instPowKW : Pow K Nat := ⟨K.powW⟩

@[csimp] theorem instPowK_eq : @instPowKNat = @instPowKW := by
  show (⟨K.pow⟩ : Pow K Nat) = ⟨K.powW⟩
  rw [K.pow_eq]

/-- `E.pow`, compiled here. -/
def E.powW (x : E) (n : Nat) : E := powBySquaring n x n 1

@[csimp] theorem E.pow_eq : @E.pow = @E.powW := rfl

/-- `E`'s power instance on `E.powW`. -/
@[instance_reducible] def instPowEW : Pow E Nat := ⟨E.powW⟩

@[csimp] theorem instPowE_eq : @instPowENat = @instPowEW := by
  show (⟨E.pow⟩ : Pow E Nat) = ⟨E.powW⟩
  rw [E.pow_eq]

/-- `E.inv`, compiled here. -/
def E.invW (x : E) : E :=
  let s := E.frobenius x
  let m := s * E.frobenius s
  let n := (x * m).c0⁻¹
  ⟨m.c0 * n, m.c1 * n, m.c2 * n⟩

@[csimp] theorem E.inv_eq : @E.inv = @E.invW := rfl

/-- `E`'s inverse instance on `E.invW`. -/
@[instance_reducible] def instInvEW : Inv E := ⟨E.invW⟩

@[csimp] theorem instInvE_eq : @instInvE = @instInvEW := by
  show (⟨E.inv⟩ : Inv E) = ⟨E.invW⟩
  rw [E.inv_eq]

end

/-- info: 'Test.Fast.instMulK_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.instMulK_eq

/-- info: 'Test.Fast.E.mul_eq_mulW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.E.mul_eq_mulW

/-- info: 'Test.Fast.instMulE_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.instMulE_eq

/-- info: 'Test.Fast.K.inv_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.K.inv_eq

/-- info: 'Test.Fast.E.inv_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Test.Fast.E.inv_eq

end Test.Fast
