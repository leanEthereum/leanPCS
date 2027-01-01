module

public import LeanPCS.Spec.Field

/-!
# The bits of `K`

A `K` word as the 64 bits of its lane (`K.toBitVec`, `K.ofBitVec`), with the sum as their
exclusive or. Lean's core alone: a module that reads words and not the fields' laws imports this
one rather than `LeanPcs.Common.FieldLaws`.
-/

namespace LeanPCS.Spec.Field

@[expose] public section

/-- The bits of a `K` word: bit `i` is the coefficient of `x^i`. -/
def K.toBitVec (a : K) : BitVec 64 := a.lane.toBitVec

/-- The `K` word of 64 bits. -/
def K.ofBitVec (v : BitVec 64) : K := ⟨⟨v⟩⟩

@[simp] theorem K.toBitVec_ofBitVec (v : BitVec 64) : (K.ofBitVec v).toBitVec = v := rfl
@[simp] theorem K.ofBitVec_toBitVec (a : K) : K.ofBitVec a.toBitVec = a := rfl
@[simp] theorem K.ofLane_ofBitVec_toBitVec (a : K) : K.ofLane (UInt64.ofBitVec a.toBitVec) = a :=
  rfl
@[simp] theorem K.toBitVec_ofLane (w : UInt64) : (K.ofLane w).toBitVec = w.toBitVec := rfl
@[simp] theorem K.toBitVec_ofBits (n : Nat) : (K.ofBits n).toBitVec = BitVec.ofNat 64 n := rfl

theorem K.toBitVec_injective : Function.Injective K.toBitVec := fun a b h ↦ by
  rw [← K.ofBitVec_toBitVec a, h, K.ofBitVec_toBitVec]

theorem K.ext {a b : K} (h : a.toBitVec = b.toBitVec) : a = b := K.toBitVec_injective h

theorem K.lane_injective : Function.Injective K.lane := fun a b h ↦ by
  cases a
  cases b
  cases h
  rfl

@[simp] theorem K.toBitVec_add (a b : K) : (a + b).toBitVec = a.toBitVec ^^^ b.toBitVec := rfl
@[simp] theorem K.lane_add (a b : K) : (a + b).lane = a.lane ^^^ b.lane := rfl
@[simp] theorem K.toBitVec_zero : (0 : K).toBitVec = 0#64 := rfl
@[simp] theorem K.toBitVec_one : (1 : K).toBitVec = 1#64 := rfl
@[simp] theorem K.lane_zero : (0 : K).lane = 0 := rfl
@[simp] theorem K.lane_one : (1 : K).lane = 1 := rfl

end

end LeanPCS.Spec.Field
