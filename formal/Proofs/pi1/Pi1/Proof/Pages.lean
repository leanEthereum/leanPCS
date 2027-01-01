module

public import Pi1.Proof.Parts.Keccak
public import Pi1.Proof.Parts.Setup
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# The tables of `B`

The tables of a size (`Packs.tables`): one table of all packs, or a main table of half the packs and an overflow table
of one eighth more after it, which can hold its nested packs after its own. The tables hold consecutive packs from
pack `0` (`exists_table`), within the raw lanes'
packs when an overflow table has at least eight packs (`tablePacks_le_count`), and one table holds all calls
(`tableCalls_eq_calls`).
-/

@[expose] public section

namespace Pi1.Proof

open Spec.Pi1.Keccak Pi1.Statement
open Spec.Pi1 (slotVars)

variable (packs : Packs)

/-- The packs that the tables and their nested packs hold. -/
def tablePacks : ℕ := (packs.tables.map Table.capacity).sum

theorem tableCalls_eq : packs.tableCalls = pack * tablePacks packs := rfl

/-- **One table holds all calls.** -/
theorem tableCalls_eq_calls (h : packs.overflow = false) : packs.tableCalls = packs.calls := by
  simp [Packs.tableCalls, Packs.tables, h, Table.capacity, Table.nestedPacks, Table.count, Packs.calls]

theorem tables_one (h : packs.overflow = false) : packs.tables = [⟨0, packs.log, packs.log, 0, false⟩] := by
  simp [Packs.tables, h]

theorem tables_two (h : packs.overflow = true) : packs.tables =
    [⟨0, packs.log - 1, packs.log - 3, 0, false⟩, ⟨2 ^ (packs.log - 1), packs.log - 3, packs.log - 3,
      5 * 2 ^ (packs.log - 1 + 13), packs.nested⟩] := by
  simp [Packs.tables, h, Table.count, Table.rowVars]

theorem tables_length_le : packs.tables.length ≤ 2 := by
  unfold Packs.tables
  split <;> simp

/-- **The tables hold the packs below `tablePacks`**, each pack in a table. -/
theorem exists_table {p : ℕ} (hp : p < tablePacks packs) :
    ∃ t ∈ packs.tables, t.first ≤ p ∧ p < t.first + t.capacity := by
  cases h : packs.overflow
  · rw [tables_one packs h]
    simp only [tablePacks, tables_one packs h] at hp
    simpa [Table.capacity, Table.nestedPacks, Table.count] using hp
  · rw [tables_two packs h]
    simp only [tablePacks, tables_two packs h] at hp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Table.capacity, add_zero] at hp
    by_cases hm : p < 2 ^ (packs.log - 1)
    · exact ⟨_, List.mem_cons_self, by simp [Table.capacity, Table.nestedPacks, Table.count, hm]⟩
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      simp only [Table.capacity, Table.nestedPacks, Table.count, Bool.false_eq_true, ↓reduceIte, add_zero] at hp ⊢
      omega

/-- The packs of the two tables, five pages and the nested packs of the overflow table. -/
theorem tablePacks_overflow (h : packs.overflow = true) (hl : 3 ≤ packs.log) :
    tablePacks packs = 5 * 2 ^ (packs.log - 3) + if packs.nested then 2 ^ (packs.log - 3) / 16 else 0 := by
  have he : 2 ^ (packs.log - 1) = 2 ^ (packs.log - 3) * 4 := by
    rw [show packs.log - 1 = packs.log - 3 + 2 by omega, pow_add]; rfl
  simp [tablePacks, Packs.tables, h, Table.capacity, Table.nestedPacks, Table.count, he]
  omega

/-- **The tables hold at most the raw lanes' packs** when an overflow table has at least one page of eight packs. -/
theorem tablePacks_le_count (hv : packs.overflow → 3 ≤ packs.log) : tablePacks packs ≤ packs.count := by
  cases h : packs.overflow
  · simp [tablePacks, Packs.tables, h, Table.capacity, Table.nestedPacks, Table.count, Packs.count]
  · have hl := hv h
    have hc : packs.count = 2 ^ (packs.log - 3) * 8 := by
      rw [Packs.count, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, Nat.sub_add_cancel hl]
    rw [tablePacks_overflow packs h hl, hc]
    split <;> omega

/-! ## The covers of the joint sumcheck -/

/-- The row variables of the first cover, the fewest of a table (`cut` of `verify`). -/
def cut : ℕ := (packs.tables.map (·.rowVars)).foldl min packs.rowVars

/-- **The layout rule gives at least sixteen packs**, so an overflow table has a page of at least eight packs. -/
theorem forCalls_log (calls : ℕ) : 4 ≤ (Packs.forCalls calls).log := by
  have h : 4 ≤ Nat.log2 (max ((calls + pack - 1) / pack) 16) := (Nat.le_log2 (by omega)).mpr (by simp)
  simp only [Packs.forCalls]
  split_ifs <;> dsimp only <;> omega

theorem rowVars_one (h : packs.overflow = false) : packs.rowVars = packs.log + 13 := by
  simp [Packs.rowVars, tables_one packs h, Table.rowVars]

theorem rowVars_two (h : packs.overflow = true) : packs.rowVars = packs.log - 1 + 13 := by
  simp [Packs.rowVars, tables_two packs h, Table.rowVars]

section Layout

variable {packs} (hv : packs.overflow → 3 ≤ packs.log)
include hv

/-- **The tables' row variables** are distinct, from `cut` to the main table's. Each table's columns start at a
multiple of its column size, and its five columns fit below `2^(D + 3)`. -/
theorem mem_tables {t : Table} (ht : t ∈ packs.tables) :
    cut packs ≤ t.rowVars ∧ t.rowVars ≤ packs.rowVars ∧ t.start = t.start >>> t.rowVars * 2 ^ t.rowVars ∧
      t.start >>> t.rowVars + 5 ≤ 2 ^ (packs.rowVars + 3 - t.rowVars) := by
  cases h : packs.overflow
  · rw [tables_one packs h, List.mem_singleton] at ht
    subst ht
    simp [cut, tables_one packs h, rowVars_one packs h, Table.rowVars]
  · obtain ⟨k, hk⟩ : ∃ k, packs.log = k + 3 := ⟨packs.log - 3, by have := hv h; omega⟩
    rw [tables_two packs h] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    have hd : packs.rowVars = k + 15 := by rw [rowVars_two packs h]; omega
    have hc : cut packs = k + 13 := by
      simp [cut, tables_two packs h, hd, Table.rowVars, hk]
    rcases ht with rfl | rfl
    · simp [hc, hd, Table.rowVars, hk]
    · have e : 5 * 2 ^ (k + 3 - 1 + 13) = 20 * 2 ^ (k + 13) := by
        rw [show k + 3 - 1 + 13 = k + 13 + 2 by omega, pow_add]; ring
      simp only [Table.rowVars, hc, hd, hk, Nat.shiftRight_eq_div_pow, show k + 3 - 3 = k by omega, e,
        Nat.mul_div_cancel _ (Nat.two_pow_pos _), show k + 15 + 3 - (k + 13) = 5 by omega]
      norm_num

theorem exists_cut : ∃ t ∈ packs.tables, t.rowVars = cut packs := by
  cases h : packs.overflow
  · exact ⟨_, by rw [tables_one packs h]; exact List.mem_singleton_self _, by
      simp [cut, tables_one packs h, rowVars_one packs h, Table.rowVars]⟩
  · have := hv h
    exact ⟨_, by rw [tables_two packs h]; exact List.mem_cons_of_mem _ List.mem_cons_self, by
      simp [cut, tables_two packs h, rowVars_two packs h, Table.rowVars]; omega⟩

theorem rowVars_nodup : (packs.tables.map (·.rowVars)).Nodup := by
  cases h : packs.overflow
  · simp [tables_one packs h]
  · have := hv h
    simp [tables_two packs h, Table.rowVars]
    omega

/-- **The raw lanes** start at a multiple of `2^cut`, below `2^(D + 3)`, and have at most `cut` variables. -/
theorem bWords_fits : packs.bWords = packs.bWords >>> cut packs * 2 ^ cut packs ∧
    packs.bWords >>> cut packs < 2 ^ (packs.rowVars + 3 - cut packs) ∧ packs.callVars + 6 ≤ cut packs := by
  cases h : packs.overflow
  · have hc : cut packs = packs.log + 13 := by simp [cut, tables_one packs h, rowVars_one packs h, Table.rowVars]
    simp only [Packs.bWords, tables_one packs h, hc, rowVars_one packs h, Table.rowVars, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.shiftRight_eq_div_pow,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    rw [show packs.log + 13 + 3 - (packs.log + 13) = 3 by omega]
    norm_num
  · obtain ⟨k, hk⟩ : ∃ k, packs.log = k + 3 := ⟨packs.log - 3, by have := hv h; omega⟩
    have hd : packs.rowVars = k + 15 := by rw [rowVars_two packs h]; omega
    have hc : cut packs = k + 13 := by simp [cut, tables_two packs h, hd, Table.rowVars, hk]
    have e : packs.bWords = 25 * 2 ^ (k + 13) := by
      simp only [Packs.bWords, tables_two packs h, Table.rowVars, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      rw [hk, show k + 3 - 1 + 13 = k + 13 + 2 by omega, show k + 3 - 3 + 13 = k + 13 by omega, pow_add]
      ring
    simp only [e, hc, hd, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
      show k + 15 + 3 - (k + 13) = 5 by omega, Packs.callVars, hk]
    norm_num

/-- The table that follows row round `i` is a table of `i + 1` row variables, and each table follows its last row. -/
theorem find?_eq_some {t : Table} : packs.tables.find? (·.rowVars == t.rowVars) = some t ↔ t ∈ packs.tables := by
  refine ⟨List.mem_of_find?_eq_some, fun ht ↦ ?_⟩
  cases h : packs.overflow
  · rw [tables_one packs h, List.mem_singleton] at ht
    subst ht
    simp [tables_one packs h]
  · have := hv h
    rw [tables_two packs h] at ht ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact List.find?_cons_of_pos (by simp)
    · rw [List.find?_cons_of_neg (by simp [Table.rowVars]; omega), List.find?_cons_of_pos (by simp)]

/-- **A cover follows round `i`** exactly when a table has `i + 1` row variables. Each cover moves the challenges of
the later rows by one. -/
theorem rowAt_succ (i : ℕ) : packs.rowAt (i + 1) =
    packs.rowAt i + 1 + if (packs.tables.find? (·.rowVars == i + 1)).isSome then 1 else 0 := by
  cases h : packs.overflow
  · simp only [Packs.rowAt, tables_one packs h, List.filter_cons, List.filter_nil, Table.rowVars, List.find?_isSome,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, beq_iff_eq]
    by_cases h1 : packs.log + 13 ≤ i <;> by_cases h2 : packs.log + 13 ≤ i + 1 <;>
      by_cases h3 : packs.log + 13 = i + 1 <;>
      simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.length_nil] <;> simp only [h3, ↓reduceIte] <;> omega
  · obtain ⟨k, hk⟩ : ∃ k, packs.log = k + 3 := ⟨packs.log - 3, by have := hv h; omega⟩
    simp only [Packs.rowAt, tables_two packs h, hk, show k + 3 - 1 = k + 2 by omega, show k + 3 - 3 = k by omega,
      List.filter_cons, List.filter_nil, Table.rowVars, List.find?_isSome, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, beq_iff_eq]
    by_cases h1 : k + 2 + 13 ≤ i <;> by_cases h2 : k + 13 ≤ i <;> by_cases h3 : k + 2 + 13 ≤ i + 1 <;>
      by_cases h4 : k + 13 ≤ i + 1 <;> by_cases h5 : k + 2 + 13 = i + 1 ∨ k + 13 = i + 1 <;>
      simp only [h1, h2, h3, h4, h5, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.length_nil] <;> omega

theorem rowAt_le {i j : ℕ} (hij : i ≤ j) : packs.rowAt i + (j - i) ≤ packs.rowAt j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih => have := rowAt_succ hv j; omega

theorem rowAt_rowVars : packs.rowAt packs.rowVars = 8 + packs.rowVars + packs.tables.length := by
  rw [Packs.rowAt, List.filter_eq_self.mpr fun t ht ↦ by simpa using (mem_tables hv ht).2.1]

theorem rowAt_lt {i j : ℕ} (hij : i < j) : packs.rowAt i < packs.rowAt j := by
  have := rowAt_le hv hij.le
  omega

omit hv in
theorem rowAt_zero : packs.rowAt 0 = 8 := by
  simp [Packs.rowAt, Table.rowVars]

end Layout

/-- **With one table the packed χ argument's error is the one-table error**, one cover. -/
theorem soundnessError_one (h : packs.overflow = false) :
    soundnessError packs = packs.count - 1 + 39999 + folds.length + 3 * packs.rowVars + 3 + 2 * slotVars := by
  simp [soundnessError, tables_one packs h]

/-- **With one table π1's error is the one-table error**, one cover. -/
theorem pi1Error_one (s : Spec.Pi1.Setup) (h : s.layout.packs.overflow = false) :
    pi1Error s =
      let L := s.layout
      let N := (positions L).card + 2 ^ (L.records.vars + 1)
      (3 + 2 * N - 1) + 58 + (L.packs.count - 1 + 39999) +
        (2 ^ (max L.gateVars (L.records.vars + 1) + 2) + (L.blocks.length + 3) - 1) +
        (3 * folds.length + 4 + 3 * L.packs.rowVars + 3 + 2 * L.slots) := by
  simp [pi1Error, tables_one _ h]

end Pi1.Proof

end
