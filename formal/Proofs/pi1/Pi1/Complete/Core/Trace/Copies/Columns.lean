-- New here: `SHA3`'s column names, by position.
module

public import Pi1.Complete.Core.Trace.Copies.Sha3
public import Pi1.Complete.Core.Trace.Rows
public import Std.Data.String.ToNat
public import Pi1.Ids.Bus.Cvec

/-!
# `SHA3`'s column names, by position

`SHA3`'s 86 columns (`Spec.KeccakVm.sha3Columns`): nine operands, `in_0 … in_24` (columns `9 … 33`), `out_0 …
out_24` (columns `34 … 58`), `cnt_0 … cnt_25` and `cnt_bc` (columns `59 … 85`); `in_l`'s index is `9 + l`
(`colIndex_in`); the counters are columns `59 … 85` (`sha3_table`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace.Copies

open Spec.KeccakVm

/-- The operands' names. -/
def opNames : List String := ["pc", "fp", "o_m0", "o_m1", "o_m2", "o_m3", "o_tail", "o_cap", "o_out"]

theorem sha3Columns_eq : sha3Columns = opNames ++ ((List.range 25).map (fun l ↦ "in_" ++ toString l) ++
    ((List.range 25).map (fun l ↦ "out_" ++ toString l) ++
      ((List.range 26).map (fun l ↦ "cnt_" ++ toString l) ++ ["cnt_bc"]))) := by
  simp only [sha3Columns, sha3StateCells, opNames, List.cons_append, List.nil_append, List.append_assoc]
  rfl

/-- `SHA3` columns `0` to `8` are the `opNames`. -/
theorem names_ops (c : ℕ) (hc : c < 9) : sha3Columns.getD c "" = opNames.getD c "" := by
  rw [sha3Columns_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [opNames]; omega),
    ← List.getD_eq_getElem?_getD]

/-- `SHA3` column `9 + l` is `in_l`. -/
theorem names_in (l : ℕ) (hl : l < 25) : sha3Columns.getD (9 + l) "" = "in_" ++ toString l := by
  rw [sha3Columns_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [opNames]),
    show 9 + l - opNames.length = l by simp [opNames], List.getElem?_append_left (by simp; omega),
    List.getElem?_map, List.getElem?_range hl]
  rfl

/-- `SHA3` column `34 + l` is `out_l`. -/
theorem names_out (l : ℕ) (hl : l < 25) : sha3Columns.getD (34 + l) "" = "out_" ++ toString l := by
  rw [sha3Columns_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [opNames]; omega),
    show 34 + l - opNames.length = 25 + l by simp [opNames]; omega,
    List.getElem?_append_right (by simp), show 25 + l - ((List.range 25).map fun l ↦ "in_" ++ toString l).length = l
      by simp, List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_range hl]
  rfl

/-- `SHA3` column `59 + k` is `cnt_k`. -/
theorem names_cnt (k : ℕ) (hk : k < 26) : sha3Columns.getD (59 + k) "" = "cnt_" ++ toString k := by
  rw [sha3Columns_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [opNames]; omega),
    show 59 + k - opNames.length = 25 + (25 + k) by simp [opNames]; omega,
    List.getElem?_append_right (by simp), show 25 +
        (25 + k) - ((List.range 25).map fun l ↦ "in_" ++ toString l).length =
      25 + k by simp,
    List.getElem?_append_right (by simp), show 25 + k - ((List.range 25).map fun l ↦ "out_" ++ toString l).length = k
      by simp, List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_range hk]
  rfl

/-- `SHA3` column `85` is `cnt_bc`. -/
theorem names_bc : sha3Columns.getD 85 "" = "cnt_bc" := by
  rw [sha3Columns_eq]; simp [opNames]

/-- `16`'s decimal digits. -/
theorem repr_sixteen : Nat.repr 16 = "16" := by
  rw [Nat.repr_eq_repr_append_repr (by omega), Nat.repr_of_lt (by omega), Nat.repr_of_lt (by omega),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl,
    show Nat.digitChar 6 = '6' from Nat.digitChar_eq_six.mpr rfl]
  simp

theorem in_eq_iff (l m : ℕ) : "in_" ++ toString l = "in_" ++ toString m ↔ l = m := by
  simp [String.append_right_inj, Nat.repr_inj]

/-- The name `in_l` is `in_16` exactly when `l = 16`. -/
theorem in_eq_in16 (l : ℕ) : "in_" ++ toString l = "in_16" ↔ l = 16 := by
  rw [show "in_16" = "in_" ++ toString (16 : ℕ) by simp [repr_sixteen]]
  exact in_eq_iff l 16

/-- A loop's index of an injective image. -/
theorem idxOf_map_range {α : Type} [BEq α] [LawfulBEq α] (f : ℕ → α) (hf : ∀ a b, f a = f b → a = b) :
    ∀ n l, l < n → ((List.range n).map f).idxOf (f l) = l
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, l, h => by
    rw [List.range_succ, List.map_append]
    by_cases hl : l < n
    · rw [List.idxOf_append_of_mem (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)]
      exact idxOf_map_range f hf n l hl
    · obtain rfl : l = n := by omega
      rw [List.idxOf_append_of_notMem (fun hm ↦ by
        obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
        exact absurd (hf _ _ e ▸ List.mem_range.mp hb) (lt_irrefl _))]
      simp

/-- **`in_l`'s index** is `9 + l`. -/
theorem colIndex_in (l : ℕ) (hl : l < 25) : colIndex sha3Columns s!"in_{l}" = 9 + l := by
  have hs : s!"in_{l}" = "in_" ++ toString l := rfl
  have hmem : ("in_" ++ toString l) ∈ (List.range 25).map (fun l ↦ "in_" ++ toString l) :=
    List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩
  have hidx := idxOf_map_range (fun l ↦ "in_" ++ toString l) (fun a b e ↦ (in_eq_iff a b).mp e) 25 l hl
  unfold colIndex
  rw [hs, sha3Columns_eq, List.idxOf_append_of_notMem (by simp [opNames, ← String.toList_inj]),
    List.idxOf_append_of_mem hmem, hidx]
  simp [opNames]

/-- `SHA3`'s table: its columns, its width, its counters `59 … 85`. -/
theorem sha3_table : (tables.getD opSha3 default).columns = sha3Columns ∧ (tables.getD opSha3 default).width = 86 ∧
    ∀ l < 25, 34 + l ∉ (tables.getD opSha3 default).countColumns ∧ 9 +
        l ∉ (tables.getD opSha3 default).countColumns := by
  have hc : (tables.getD opSha3 default).countColumns = KeccakVmProofs.Tables.counts 5 :=
    Pi1.Complete.Core.Trace.countCols 5
  refine ⟨rfl, ?_, fun l hl ↦ ?_⟩
  · show sha3Columns.length = 86
    exact Pi1.Ids.sha3Columns_length
  · rw [hc]; simp [KeccakVmProofs.Tables.counts]; omega

end Pi1.Complete.Core.Trace.Copies

end
