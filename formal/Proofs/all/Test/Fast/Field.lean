module

public import Test.Fast.KMul
public import LeanPCS.Fast.FieldCopy

/-!
# The fields compiled on `mulK`

`LeanPCS/Spec/Field.lean` is compiled with `K`'s bit-by-bit product, and `LeanPCS/Fast/FieldCopy.lean` copies it on
`K.mulFast`. Here its definitions that multiply are compiled again (this module imports `LeanPCS/Fast/FieldCopy.lean`,
so that the copies after it see its copies), on `K`'s product by integer products (`mulK`,
`Test/Fast/KMul.lean`), each with a `@[csimp]` lemma: these lemmas come after `LeanPCS/Fast/FieldCopy.lean`'s, so they
are the ones in force where this module is imported. `E`'s product takes six products of `K` by Karatsuba (`E.mulW`);
the rest are the statement's definitions, compiled here. Karatsuba's identities need of `K` only
that `+` is `xor` and that the product distributes over it and commutes (`K.mul_add`, `K.mul_comm'`, from
`Fast.Field`'s `clmulWide`).
-/

open LeanPCS

namespace Test.Fast

open Spec.Field Fast.Field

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

/-! ### `K`'s sum and product -/

theorem K.ext' {a b : K} (h : a.lane = b.lane) : a = b := by
  cases a; cases b; cases h; rfl

theorem K.add_self (z : K) : z + z = 0 := K.ext' UInt64.xor_self

theorem K.add_zero' (z : K) : z + 0 = z := K.ext' UInt64.xor_zero

theorem K.zero_add' (z : K) : 0 + z = z := K.ext' UInt64.zero_xor

theorem K.add_comm' (a b : K) : a + b = b + a := K.ext' (UInt64.xor_comm _ _)

theorem K.add_assoc' (a b c : K) : a + b + c = a + (b + c) := K.ext' (UInt64.xor_assoc _ _ _)

theorem K.add_left_comm' (a b c : K) : a + (b + c) = b + (a + c) := by
  rw [← K.add_assoc', K.add_comm' a b, K.add_assoc']

theorem K.add_cancel_left (a b : K) : a + (a + b) = b := by
  rw [← K.add_assoc', K.add_self, K.zero_add']

theorem K.eq_zero_of_lane {z : K} (h : z.lane = 0) : z = 0 := by
  cases z; cases h; rfl

theorem xor_shiftLeft (a b c : UInt64) : (a ^^^ b) <<< c = a <<< c ^^^ b <<< c := by
  simp [← UInt64.toBitVec_inj, BitVec.shiftLeft_xor_distrib]

theorem xor_shiftRight (a b c : UInt64) : (a ^^^ b) >>> c = a >>> c ^^^ b >>> c := by
  simp [← UInt64.toBitVec_inj, BitVec.ushiftRight_xor_distrib]

theorem xor_left_comm64 (a b c : UInt64) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← UInt64.xor_assoc, UInt64.xor_comm a b, UInt64.xor_assoc]

theorem K.tailLow_xor (h h' : UInt64) : K.tailLow (h ^^^ h') = K.tailLow h ^^^ K.tailLow h' := by
  simp only [K.tailLow, xor_shiftLeft]
  simp only [UInt64.xor_assoc, UInt64.xor_comm, xor_left_comm64]

theorem K.tailHigh_xor (h h' : UInt64) : K.tailHigh (h ^^^ h') = K.tailHigh h ^^^ K.tailHigh h' := by
  simp only [K.tailHigh, xor_shiftRight]
  simp only [UInt64.xor_assoc, UInt64.xor_comm, xor_left_comm64]

theorem K.reduce_xor (h l h' l' : UInt64) :
    K.reduce (h ^^^ h') (l ^^^ l') = K.reduce h l ^^^ K.reduce h' l' := by
  simp only [K.reduce, K.tailHigh_xor, K.tailLow_xor]
  generalize K.tailLow h = a
  generalize K.tailLow h' = a'
  generalize K.tailLow (K.tailHigh h) = b
  generalize K.tailLow (K.tailHigh h') = b'
  simp only [UInt64.xor_comm, xor_left_comm64]

/-- The product distributes over the sum: `clmulWide` is linear (`clmulWide_xor_right`), and so is `K.reduce`. -/
theorem K.mul_add (a b c : K) : a * (b + c) = a * b + a * c := by
  show K.mul a ⟨b.lane ^^^ c.lane⟩ = ⟨(K.mul a b).lane ^^^ (K.mul a c).lane⟩
  have hb := wide_clmul 64 a.lane 0 b.lane 0 0
  have hc := wide_clmul 64 a.lane 0 c.lane 0 0
  have hbc := wide_clmul 64 a.lane 0 (b.lane ^^^ c.lane) 0 0
  rw [wide_zero] at hb hc hbc
  rw [show wide 0 (b.lane ^^^ c.lane) = wide 0 b.lane ^^^ wide 0 c.lane by
      rw [← wide_xor, UInt64.xor_self], clmulWide_xor_right, ← hb, ← hc, ← wide_xor] at hbc
  obtain ⟨e1, e2⟩ := wide_inj hbc
  simp only [K.mul, e1, e2, K.reduce_xor]

/-- The product commutes (`clmulWide_comm`). -/
theorem K.mul_comm' (a b : K) : a * b = b * a := by
  show K.mul a b = K.mul b a
  have ha := wide_clmul 64 a.lane 0 b.lane 0 0
  have hb := wide_clmul 64 b.lane 0 a.lane 0 0
  rw [wide_zero] at ha hb
  rw [clmulWide_comm a.lane b.lane 64 (BitVec.eq_of_getLsbD_eq fun _ _ ↦ by simp)] at ha
  obtain ⟨e1, e2⟩ := wide_inj (ha.trans hb.symm)
  simp only [K.mul, e1, e2]

theorem K.add_mul (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [K.mul_comm', K.mul_add, K.mul_comm' c, K.mul_comm' c]

theorem K.mul_zero' (a : K) : a * 0 = 0 := by
  have h := K.mul_add a 0 0
  rw [K.add_zero'] at h
  have h2 := K.add_self (a * 0)
  rwa [← h] at h2

theorem K.zero_mul' (a : K) : 0 * a = 0 := by
  rw [K.mul_comm', K.mul_zero']

/-! ### `E`'s sum -/

theorem E.add_assoc' (x y z : E) : x + y + z = x + (y + z) := by
  show E.add (E.add x y) z = E.add x (E.add y z)
  simp only [E.add, K.add_assoc']

theorem E.add_zero' (x : E) : x + 0 = x := by
  show E.add x E.zero = x
  simp only [E.add, E.zero, K.add_zero']

theorem E.zero_add' (x : E) : 0 + x = x := by
  show E.add E.zero x = x
  simp only [E.add, E.zero, K.zero_add']

@[csimp] theorem E.mul_eq_mulW : @E.mul = @E.mulW := by
  funext x y
  obtain ⟨x0, x1, x2⟩ := x
  obtain ⟨y0, y1, y2⟩ := y
  simp only [E.mul, E.mulW, E.mulKaratsuba]
  split
  · rename_i h
    rw [K.eq_zero_of_lane h.1, K.eq_zero_of_lane h.2]
    simp only [K.zero_mul', K.add_zero']
  split
  · rename_i h
    rw [K.eq_zero_of_lane h.1, K.eq_zero_of_lane h.2]
    simp only [K.mul_zero', K.add_zero', K.zero_add']
  simp only [K.mul_add, K.add_mul, E.ofLimbs.injEq]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [K.add_assoc', K.add_comm', K.add_left_comm', K.add_self, K.add_cancel_left, K.add_zero']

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

/-! ### Products by `K` -/

/-- A product by an element of `K` on the right: three products of `K`. -/
@[inline] def mulEK (x : E) (k : K) : E := ⟨x.c0 * k, x.c1 * k, x.c2 * k⟩

/-- A product by an element of `K` on the left: three products of `K`. -/
@[inline] def mulKE (k : K) (x : E) : E := ⟨k * x.c0, k * x.c1, k * x.c2⟩

theorem mul_ofK (x : E) (k : K) : x * ofK k = mulEK x k := by
  show E.mul x (ofK k) = _
  simp only [E.mul, ofK, mulEK, K.mul_zero', K.add_zero', K.zero_add']

theorem ofK_mul (k : K) (x : E) : ofK k * x = mulKE k x := by
  show E.mul (ofK k) x = _
  simp only [E.mul, ofK, mulKE, K.zero_mul', K.add_zero']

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
