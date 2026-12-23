module

public import Pi2.Contract.Values

/-!
# The entry

The contract's entry checks (`Spec.Evm.entryOk`: the calldata's length, the claim's lengths `32, 32`, a zero
`piop_key`) are the verifier's (`Spec.Pi2.publicInputOf` of the claim, and the stream read whole).
-/

@[expose] public section

namespace Pi2.Contract

open Spec Spec.Evm Spec.Pi2 Base.Evm LeanVM.Parameters

theorem beNat_pair (a b : UInt8) : beNat [a, b] = 256 * 32 + 32 ↔ a.toNat = 32 ∧ b.toNat = 32 := by
  simp only [beNat, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  omega

/-- **The claim's checks are the entry's**: `publicInputOf` of the calldata's first 66 bytes accepts exactly when
the calldata holds them, its lengths `32, 32` and its `piop_key` zero. -/
theorem publicInputOf_take (d : Bytes) : (publicInputOf (d.take claimBytesLen)).isSome =
    (decide (claimBytesLen ≤ d.length) && beNat (bytesAt d 0 2) == 256 * 32 + 32 && beNat (bytesAt d 22 12) == 0) := by
  have c1 : claimBytesLen = 66 := rfl
  have c2 : keyBytes = 32 := rfl
  have c3 : msgBytes = 32 := rfl
  have c4 : Frame.piopBytes = 20 := rfl
  unfold publicInputOf
  simp only [c1, c2, c3, c4]
  rcases d with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp
  · simp
  · have e2 : bytesAt (a :: b :: rest) 0 2 = [a, b] := by simp [bytesAt]
    have hp : (beNat [a, b] == 256 * 32 + 32) = (decide (a.toNat = 32) && decide (b.toNat = 32)) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beNat_pair]
      simp
    rw [e2, hp]
    simp only [List.take_succ_cons, List.length_cons]
    by_cases hl : 66 ≤ rest.length + 2
    · have hlen : (List.take 64 rest).length = 64 := by simp; omega
      have e12 : bytesAt (a :: b :: rest) 22 12 = slice (a :: b :: List.take 64 rest) 22 34 := by
        rw [bytesAt_eq (by simp; omega)]
        simp [slice, List.drop_take, List.take_take]
      have hz : (beNat (slice (a :: b :: List.take 64 rest) 22 34) == 0) =
          (slice (a :: b :: List.take 64 rest) 22 34).all (fun x ↦ decide (x = 0)) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beNat_eq_zero_iff]
        simp
      rw [e12, hz]
      simp only [hlen, Nat.reduceAdd, true_and, decide_true, Bool.true_and, hl]
      by_cases h : a.toNat = 32 ∧ b.toNat = 32 ∧
          (slice (a :: b :: List.take 64 rest) 22 34).all (fun x ↦ decide (x = 0)) = true
      · simp only [h, and_self, ↓reduceIte, Option.isSome_some, decide_true, Bool.and_self]
      · simp only [h, ↓reduceIte, Option.isSome_none]
        by_cases ha : a.toNat = 32 <;> by_cases hb : b.toNat = 32 <;> simp_all
    · have hlen : ¬ ((List.take 64 rest).length + 1 + 1 = 66) := by simp; omega
      simp only [hlen, false_and, ↓reduceIte, Option.isSome_none]
      simp only [Bool.false_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left; left; omega

end Pi2.Contract

end
