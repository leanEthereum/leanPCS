-- New here: `SHA3`'s column names, read.
module

public import Pi1.Complete.Core.Trace.Copies.Columns

/-!
# `SHA3`'s columns by name

`SHA3`'s 86 columns (`Spec.KeccakVm.sha3Columns`): nine operands, `in_0 … in_24` (columns `9 … 33`), `out_0 …
out_24` (columns `34 … 58`), the read counts. Their Keccak-f slots (`keccakSlot`, which parses the names) are the input
port's word `4l + 2` and the output port's `4l` (`keccakSlot_sha3`); `END_BIT` is added to `in_16` alone
(`keccakSlotOffset_sha3`); the padding row is zero on the input lanes and `sha3Step 0` on the output lanes
(`paddingValue_in`, `paddingValue_out`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace.Copies

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1.Prover
open LeanVM.Semantics (KeccakState)

theorem drop_in (l : ℕ) : (("in_" ++ toString l).drop 3).toString = toString l := by
  apply String.toList_injective
  simp [String.toList_copy_drop]

theorem drop_out (l : ℕ) : (("out_" ++ toString l).drop 4).toString = toString l := by
  apply String.toList_injective
  simp [String.toList_copy_drop]

theorem startsWith_in_in (l : ℕ) : ("in_" ++ toString l).startsWith "in_" = true := by
  simp [String.startsWith_string_iff]

theorem startsWith_out_in (l : ℕ) : ("out_" ++ toString l).startsWith "in_" = false := by
  simp

theorem startsWith_out_out (l : ℕ) : ("out_" ++ toString l).startsWith "out_" = true := by
  simp [String.startsWith_string_iff]

theorem startsWith_in_out (l : ℕ) : ("in_" ++ toString l).startsWith "out_" = false := by
  simp

theorem keccakSlot_in (l : ℕ) : keccakSlot ("in_" ++ toString l) = some (4 * l + 2) := by
  unfold keccakSlot
  simp only [startsWith_in_in, ↓reduceIte, drop_in]
  simp [Nat.toNat?_repr, portSlot]

theorem keccakSlot_out (l : ℕ) : keccakSlot ("out_" ++ toString l) = some (4 * l) := by
  unfold keccakSlot
  simp only [startsWith_out_in, startsWith_out_out, Bool.false_eq_true, ↓reduceIte, drop_out]
  simp [Nat.toNat?_repr, portSlot]

theorem keccakSlot_cnt (l : ℕ) : keccakSlot ("cnt_" ++ toString l) = none := by
  simp [keccakSlot, String.startsWith_string_iff]

/-- **`SHA3`'s Keccak-f slots**: `in_l` at the input port's word `4l + 2`, `out_l` at the output port's `4l`. -/
theorem keccakSlot_sha3 (c : ℕ) (hc : c < 86) :
    keccakSlot (sha3Columns.getD c "") =
      if 9 ≤ c ∧ c < 34 then some (4 * (c - 9) + 2) else if 34 ≤ c ∧ c < 59 then some (4 * (c - 34)) else none := by
  by_cases h1 : c < 9
  · have e1 : ¬ (9 ≤ c ∧ c < 34) := by omega
    have e2 : ¬ (34 ≤ c ∧ c < 59) := by omega
    rw [names_ops c h1]
    simp only [e1, e2, ↓reduceIte]
    interval_cases c <;> simp [opNames, keccakSlot, String.startsWith_string_iff]
  by_cases h2 : c < 34
  · obtain ⟨l, rfl⟩ : ∃ l, c = 9 + l := ⟨c - 9, by omega⟩
    have e1 : 9 ≤ 9 + l ∧ 9 + l < 34 := by omega
    rw [names_in l (by omega), keccakSlot_in]
    simp only [e1, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  by_cases h3 : c < 59
  · obtain ⟨l, rfl⟩ : ∃ l, c = 34 + l := ⟨c - 34, by omega⟩
    have e1 : ¬ (9 ≤ 34 + l ∧ 34 + l < 34) := by omega
    have e2 : 34 ≤ 34 + l ∧ 34 + l < 59 := by omega
    rw [names_out l (by omega), keccakSlot_out]
    simp only [e1, e2, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  by_cases h4 : c < 85
  · obtain ⟨k, rfl⟩ : ∃ k, c = 59 + k := ⟨c - 59, by omega⟩
    have e1 : ¬ (9 ≤ 59 + k ∧ 59 + k < 34) := by omega
    have e2 : ¬ (34 ≤ 59 + k ∧ 59 + k < 59) := by omega
    rw [names_cnt k (by omega), keccakSlot_cnt]
    simp only [e1, e2, ↓reduceIte]
  · obtain rfl : c = 85 := by omega
    rw [names_bc]
    simp [keccakSlot, String.startsWith_string_iff]

/-- `END_BIT` on `in_16` alone. -/
theorem keccakSlotOffset_sha3 (c : ℕ) (hc : c < 86) :
    keccakSlotOffset (sha3Columns.getD c "") = if c = 25 then endBit else 0 := by
  unfold keccakSlotOffset
  by_cases h1 : c < 9
  · rw [names_ops c h1]
    interval_cases c <;> simp [opNames]
  by_cases h2 : c < 34
  · obtain ⟨l, rfl⟩ : ∃ l, c = 9 + l := ⟨c - 9, by omega⟩
    rw [names_in l (by omega)]
    by_cases h16 : l = 16
    · subst h16
      have e : "in_" ++ toString (16 : ℕ) = "in_16" := (in_eq_in16 16).mpr rfl
      simp only [e, beq_self_eq_true, ↓reduceIte]
    · have e : ¬ ("in_" ++ toString l = "in_16") := fun e ↦ h16 ((in_eq_in16 l).mp e)
      have e2 : ¬ (9 + l = 25) := by omega
      simp only [beq_iff_eq, e, e2, ↓reduceIte]
  have e2 : ¬ (c = 25) := by omega
  by_cases h3 : c < 59
  · obtain ⟨l, rfl⟩ : ∃ l, c = 34 + l := ⟨c - 34, by omega⟩
    rw [names_out l (by omega)]
    have e : ¬ ("out_" ++ toString l = "in_16") := by simp [← String.toList_inj]
    simp only [beq_iff_eq, e, e2, ↓reduceIte]
  by_cases h4 : c < 85
  · obtain ⟨k, rfl⟩ : ∃ k, c = 59 + k := ⟨c - 59, by omega⟩
    rw [names_cnt k (by omega)]
    have e : ¬ ("cnt_" ++ toString k = "in_16") := by simp [← String.toList_inj]
    simp only [beq_iff_eq, e, e2, ↓reduceIte]
  · obtain rfl : c = 85 := by omega
    rw [names_bc]; simp

/-- The padding row's input lanes are zero. -/
theorem paddingValue_in (l : ℕ) (hl : l < 25) : paddingValue opSha3 (9 + l) = 0 := by
  obtain ⟨hcols, -, hcnt⟩ := sha3_table
  simp only [paddingValue, hcnt l hl, ↓reduceIte, hcols, names_in l hl, startsWith_in_out, Bool.false_eq_true,
    and_false]

/-- The padding row's output lanes are `sha3Step` of the zero state's. -/
theorem paddingValue_out (l : ℕ) (hl : l < 25) :
    paddingValue opSha3 (34 + l) = K.ofLane (LeanVM.Semantics.Keccak.lane (sha3Step (Vector.replicate 25 0)) l) := by
  obtain ⟨hcols, -, hcnt⟩ := sha3_table
  simp only [paddingValue, hcnt l hl, ↓reduceIte, hcols, names_out l hl, startsWith_out_out, and_self, drop_out]
  simp [Nat.toNat?_repr]

end Pi1.Complete.Core.Trace.Copies

end
