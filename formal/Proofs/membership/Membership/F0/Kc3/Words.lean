-- Ported from b928045d:formal/legacy/Kc3Circuit/Kc3Circuit/Words.lean: leanVM module style, on `Spec.Membership` (the legacy Statement's names),
-- namespaces under `Membership.F0`. Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Kc3.Secret
public import LeanVM.Parameters.Field
public import Base.Field.Bridge

@[expose] public section

/-!
# Bits in `E`, and the packed words

* `bE b`: a bit as an element of `E`; the gate on bits is the gate over `E` on bits (`gate_bE`), and a value `v`
  with `v + v + v + v v = 0` (an input row's gate) is a bit (`bit_of_input`);
* **the packing** (`packVal_eq`): `Σ_{t < 64} b_t x^t`, `x` the generator `2` of `K`, is the word whose bits are the
  `b_t` (`Primitives.F64.sum_testBit` through `F64 ≃ K`): the packed word is the number its bits spell;
* `beNat_testBit`: bit `t` of the big-endian word of eight bytes is bit `t % 8` of byte `7 − t / 8`.
-/

set_option linter.unusedSectionVars false

namespace Membership.F0.Kc3Words

open LeanVM.Parameters

/-- A bit as an element of `E`. -/
def bE (b : Bool) : E := if b then 1 else 0

theorem two_eq_zero : (2 : E) = 0 := CharTwo.two_eq_zero

theorem add_self (a : E) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- **The gate on bits, over `E`**: `Y + C + X·C` of three bits is the bit `Y ⊕ (C ∧ ¬X)`. -/
theorem gate_bE (x y c : Bool) : bE y + bE c + bE x * bE c = bE (Spec.Membership.gateBits x y c) := by
  cases x <;> cases y <;> cases c <;> simp [bE, Spec.Membership.gateBits, add_self]

/-- **An input row's value is a bit**: `v + v + v + v·v = 0` in characteristic two is `v (1 + v) = 0`. -/
theorem bit_of_input (a : E) (h : a + a + a + a * a = 0) : a = 0 ∨ a = 1 := by
  have h' : a * (a + 1) = 0 := by linear_combination h - a * two_eq_zero
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact Or.inl h0
  · right
    have : a = -1 := eq_neg_of_add_eq_zero_left h1
    rw [this, CharTwo.neg_eq]

theorem bE_bit (a : E) (h : a = 0 ∨ a = 1) : a = bE (decide (a = 1)) := by
  rcases h with rfl | rfl
  · simp [bE]
  · simp [bE]

theorem bE_inj {a b : Bool} (h : bE a = bE b) : a = b := by
  cases a <;> cases b <;> simp_all [bE]

theorem decide_bE (b : Bool) : decide (bE b = 1) = b := by
  cases b <;> simp [bE]

/-! ## Packing -/

/-- `x`, the generator `2` of `K`, in `E`. -/
def X2 : E := ofK (K.ofLane 2)

theorem one_add_three : (1 : E) + ofK Spec.Membership.three = X2 := by
  have h : (1 : K) + Spec.Membership.three = K.ofLane 2 := by decide
  rw [X2, ← h, show ofK ((1 : K) + Spec.Membership.three) = ofK 1 + ofK Spec.Membership.three from
    map_add (algebraMap K E) _ _, show ofK (1 : K) = 1 from map_one (algebraMap K E)]

/-- The packed value of 64 bits: `Σ_{t < 64} b_t x^t`. -/
noncomputable def packVal (b : ℕ → Bool) : E := ∑ t ∈ Finset.range 64, bE (b t) * X2 ^ t

theorem bE_mul_pow (b : Bool) (t : ℕ) :
    bE b * X2 ^ t = ofK (Primitives.F64.ringEquivK (if b then Primitives.F64.G ^ t else 0)) := by
  cases b
  · simp only [bE, Bool.false_eq_true, ↓reduceIte, zero_mul, map_zero, ofK_zero]
  · simp only [bE, ↓reduceIte, one_mul, X2, map_pow]
    exact (map_pow (algebraMap K E) _ t).symm

/-- **The packed word is the number its bits spell**, as an element of `K`. -/
theorem packVal_eq (b : ℕ → Bool) :
    packVal b = ofK (K.ofBits (PcsCircuit.bitsToNat ((List.range 64).map b))) := by
  rw [show K.ofBits (PcsCircuit.bitsToNat ((List.range 64).map b)) =
      Primitives.F64.ringEquivK (Primitives.F64.ofNat (PcsCircuit.bitsToNat ((List.range 64).map b))) from rfl,
    ← Primitives.F64.sum_testBit]
  unfold packVal
  simp only [bE_mul_pow]
  have hs : ∀ f : ℕ → Primitives.F64, ∑ x ∈ Finset.range 64, ofK (Primitives.F64.ringEquivK (f x)) =
      ofK (Primitives.F64.ringEquivK (∑ x ∈ Finset.range 64, f x)) := fun f => by
    rw [map_sum Primitives.F64.ringEquivK]
    exact (map_sum (algebraMap K E) _ _).symm
  rw [hs]
  congr 2
  rw [← Fin.sum_univ_eq_sum_range (fun t => if b t then Primitives.F64.G ^ t else 0) 64]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [PcsCircuit.bitsToNat_testBit]
  simp [List.getD_eq_getElem?_getD, t.isLt]

theorem bitsToNat_lt64 (b : ℕ → Bool) : PcsCircuit.bitsToNat ((List.range 64).map b) < 2 ^ 64 := by
  have := PcsCircuit.bitsToNat_lt ((List.range 64).map b)
  simpa using this

/-- Two words of `K` from numbers below `2^64` are equal only if the numbers are. -/
theorem ofBits_inj {N M : ℕ} (hN : N < 2 ^ 64) (hM : M < 2 ^ 64) (h : K.ofBits N = K.ofBits M) : N = M := by
  have h' := congrArg (fun k => k.lane.toNat) h
  simp only [K.ofBits] at h'
  rwa [UInt64.toNat_ofNat_of_lt' hN, UInt64.toNat_ofNat_of_lt' hM] at h'

/-! ## Big-endian words -/

theorem foldl_beNat_lt (l : List UInt8) :
    ∀ a, l.foldl (fun acc (b : UInt8) => acc * 256 + b.toNat) a < (a + 1) * 256 ^ l.length := by
  induction l with
  | nil => intro a; simp
  | cons b l ih =>
    intro a
    have hb := b.toNat_lt
    have h := ih (a * 256 + b.toNat)
    simp only [List.foldl_cons, List.length_cons, pow_succ]
    calc _ < (a * 256 + b.toNat + 1) * 256 ^ l.length := h
      _ ≤ (a + 1) * 256 * 256 ^ l.length := Nat.mul_le_mul_right _ (by omega)
      _ = (a + 1) * (256 ^ l.length * 256) := by ring

/-- A big-endian number of at most eight bytes is below `2^64`. -/
theorem beNat_lt {l : List UInt8} (hl : l.length ≤ 8) : Spec.beNat l < 2 ^ 64 := by
  have h := foldl_beNat_lt l 0
  have : (256 : ℕ) ^ l.length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by norm_num) hl
  unfold Spec.beNat
  simp only [zero_add, one_mul] at h
  have e : (256 : ℕ) ^ 8 = 2 ^ 64 := by norm_num
  omega

theorem beNat_eq (l : List UInt8) (hl : l.length = 8) :
    Spec.beNat l = (List.range 8).foldl (fun acc k => acc * 256 + (l.getD k 0).toNat) 0 := by
  match l, hl with
  | [_, _, _, _, _, _, _, _], _ => rfl

/-- **Bit `t < 64` of the big-endian word of eight bytes** is bit `t % 8` of byte `7 − t / 8`. -/
theorem beNat_testBit (l : List UInt8) (hl : l.length = 8) (t : ℕ) (ht : t < 64) :
    (Spec.beNat l).testBit t = (l.getD (7 - t / 8) 0).toNat.testBit (t % 8) := by
  rw [beNat_eq l hl, PcsCircuit.foldl_bytes_testBit (fun k => (l.getD k 0).toNat)
    (fun k => UInt8.toNat_lt _) 8 t (by omega)]

end Membership.F0.Kc3Words

end
