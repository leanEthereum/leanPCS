-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Spec.Field

/-!
# `K`'s product, for the kernel

`decide +kernel` evaluates `K.mul`'s carry-less product (`K.clmul`) through `UInt64`'s operations, each some layers
over `Nat`'s. `clmulNat` is the same loop on the lanes' values, whose operations the kernel computes on `Nat`
literals (GMP), and `mulNat` the product with it: about twenty times faster in the kernel. **`mul_eq_mulNat`**:
`a * b = mulNat a b`. A computation is evaluated with `mulNat` by writing it over a product taken as an argument
(`…With mul`), equal to the statement's at `(· * ·)` by definition, then at `mulNat` by `mul_eq_mulNat`.
-/

@[expose] public section

namespace Base.KernelMul

open LeanVM.Parameters

/-- `2^64`. -/
abbrev word : Nat := 18446744073709551616

/-- `K.clmul` on the lanes' values: `(hi, lo)` plus `a`'s low `n` bits times `(bhi, blo)`. Written with `Nat`'s
functions themselves, which the kernel computes on literals without unfolding an instance. -/
def clmulNat : Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _, hi, lo => (hi, lo)
  | n + 1, a, bhi, blo, hi, lo =>
    let mask := Nat.mod (Nat.sub word (Nat.land a 1)) word
    clmulNat n (Nat.shiftRight a 1) (Nat.lor (Nat.mod (Nat.shiftLeft bhi 1) word) (Nat.shiftRight blo 63))
      (Nat.mod (Nat.shiftLeft blo 1) word) (Nat.xor hi (Nat.land bhi mask)) (Nat.xor lo (Nat.land blo mask))

theorem clmul_toNat : ∀ (n : Nat) (a bhi blo hi lo : UInt64),
    ((K.clmul n a bhi blo hi lo).1.toNat, (K.clmul n a bhi blo hi lo).2.toNat) =
      clmulNat n a.toNat bhi.toNat blo.toNat hi.toNat lo.toNat
  | 0, _, _, _, _, _ => rfl
  | n + 1, a, bhi, blo, hi, lo => by
    rw [K.clmul, clmul_toNat n]
    simp only [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, UInt64.toNat_or, UInt64.toNat_xor,
      UInt64.toNat_and, UInt64.toNat_sub]
    rfl

/-- `K.tailLow` on a lane's value. -/
def tailLowNat (h : Nat) : Nat :=
  Nat.xor (Nat.xor (Nat.xor h (Nat.mod (Nat.shiftLeft h 1) word)) (Nat.mod (Nat.shiftLeft h 3) word))
    (Nat.mod (Nat.shiftLeft h 4) word)

/-- `K.reduce` on the lanes' values. -/
def reduceNat (hi lo : Nat) : Nat :=
  Nat.xor (Nat.xor lo (tailLowNat hi))
    (tailLowNat (Nat.xor (Nat.xor (Nat.shiftRight hi 63) (Nat.shiftRight hi 61)) (Nat.shiftRight hi 60)))

theorem reduce_toNat (hi lo : UInt64) : (K.reduce hi lo).toNat = reduceNat hi.toNat lo.toNat := by
  simp only [K.reduce, K.tailLow, K.tailHigh, UInt64.toNat_xor, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight]
  rfl

/-- The product on the lanes' values. -/
def mulNat (a b : K) : K :=
  let p := clmulNat 64 a.lane.toNat 0 b.lane.toNat 0 0
  ⟨UInt64.ofNat (reduceNat p.1 p.2)⟩

/-- **`K`'s product is `mulNat`.** -/
theorem mul_eq_mulNat (a b : K) : a * b = mulNat a b := by
  have h := clmul_toNat 64 a.lane 0 b.lane 0 0
  have h1 : (K.clmul 64 a.lane 0 b.lane 0 0).1.toNat = (clmulNat 64 a.lane.toNat 0 b.lane.toNat 0 0).1 :=
    congrArg Prod.fst h
  have h2 : (K.clmul 64 a.lane 0 b.lane 0 0).2.toNat = (clmulNat 64 a.lane.toNat 0 b.lane.toNat 0 0).2 :=
    congrArg Prod.snd h
  show K.mul a b = mulNat a b
  unfold K.mul mulNat
  dsimp only
  rw [← h1, ← h2, ← reduce_toNat, UInt64.ofNat_toNat]

theorem mul_fun_eq : (fun a b : K ↦ a * b) = mulNat := funext fun a ↦ funext (mul_eq_mulNat a)

end Base.KernelMul

end

/-- info: 'Base.KernelMul.mul_eq_mulNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Base.KernelMul.mul_eq_mulNat
