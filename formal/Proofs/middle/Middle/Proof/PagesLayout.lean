module

public import Middle.Proof.Pages

/-!
# The places of the tables

A word of a table decodes to its pack and its pack row (`word_mod`, `word_div`). The columns of the tables are apart
and end at `bWords` (`find?_column`, `start_add_le_bWords`), and a pack that no table holds is past them
(`tablePacks_le_of_find?_none`). `Packs.forCalls n` has at least sixteen packs (`forCalls_log`), so an
overflow table has a page of at least eight packs (`three_le_log_forCalls`), and its tables hold the `n` calls
(**`le_tableCalls_forCalls`**). The tables hold at most the raw lanes' calls (`tableCalls_le_calls`).
-/

open LeanPCS

@[expose] public section

namespace Middle.Proof

open Spec.Middle Spec.Middle.Keccak

theorem word_mod (t : Table) (p q : ℕ) : t.word p q % 2 ^ t.pageLog = p % 2 ^ t.pageLog := by
  rw [Table.word, add_assoc, show q * 2 ^ t.pageLog + p / 2 ^ t.pageLog * 2 ^ (t.pageLog + 13) =
    2 ^ t.pageLog * (q + 2 ^ 13 * (p / 2 ^ t.pageLog)) by ring, Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem word_div (t : Table) (p q : ℕ) :
    t.word p q / 2 ^ t.pageLog = q + 2 ^ 13 * (p / 2 ^ t.pageLog) := by
  rw [Table.word, add_assoc, show q * 2 ^ t.pageLog + p / 2 ^ t.pageLog * 2 ^ (t.pageLog + 13) =
    2 ^ t.pageLog * (q + 2 ^ 13 * (p / 2 ^ t.pageLog)) by ring, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add]

/-- The pack of a word of a column of a table is a pack of the table. -/
theorem word_pack_lt (t : Table) (ht : t.pageLog ≤ t.log) {w : ℕ} (hw : w < 2 ^ t.rowVars) :
    w % 2 ^ t.pageLog + w / 2 ^ (t.pageLog + 13) * 2 ^ t.pageLog < t.count := by
  have hd : w / 2 ^ (t.pageLog + 13) < 2 ^ (t.log - t.pageLog) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact hw.trans_le (Nat.pow_le_pow_right two_pos (by rw [Table.rowVars]; omega))
  have hm := Nat.mod_lt w (show 0 < 2 ^ t.pageLog by positivity)
  calc _ < (w / 2 ^ (t.pageLog + 13) + 1) * 2 ^ t.pageLog := by rw [add_mul, one_mul]; omega
    _ ≤ 2 ^ (t.log - t.pageLog) * 2 ^ t.pageLog := Nat.mul_le_mul_right _ hd
    _ = t.count := by rw [← pow_add, Nat.sub_add_cancel ht, Table.count]

variable (packs : Packs)

/-- A table's packs are below `tablePacks`. -/
theorem first_add_count_le {t : Table} (ht : t ∈ packs.tables) : t.first + t.count ≤ tablePacks packs := by
  cases h : packs.overflow
  · rw [tables_one packs h, List.mem_singleton] at ht
    simp [tablePacks, tables_one packs h, ht]
  · rw [tables_two packs h] at ht
    simp only [tablePacks, tables_two packs h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp [Table.count]

/-- A table's pack is a pack of the raw lanes when an overflow table has a page of at least eight packs. -/
theorem first_add_lt_count {t : Table} (ht : t ∈ packs.tables) (hv : packs.overflow → 3 ≤ packs.log) {p : ℕ}
    (hp : p < t.count) : t.first + p < packs.count :=
  (show t.first + p < tablePacks packs by have := first_add_count_le packs ht; omega).trans_le
    (tablePacks_le_count packs hv)

/-- **A pack that no table holds** is past the tables' packs. -/
theorem tablePacks_le_of_find?_none {p : ℕ}
    (h : packs.tables.find? (fun t ↦ t.first ≤ p ∧ p < t.first + t.count) = none) : tablePacks packs ≤ p := by
  by_contra hp
  obtain ⟨t, ht, h1, h2⟩ := exists_table packs (not_le.mp hp)
  exact absurd (List.find?_eq_none.mp h t ht) (by simp [h1, h2])

/-- The columns of the tables end at `bWords`. -/
theorem start_add_le_bWords {t : Table} (ht : t ∈ packs.tables) : t.start + 5 * 2 ^ t.rowVars ≤ packs.bWords := by
  cases h : packs.overflow
  · rw [tables_one packs h, List.mem_singleton] at ht
    simp [Packs.bWords, tables_one packs h, ht]
  · rw [tables_two packs h] at ht
    simp only [Packs.bWords, tables_two packs h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp [Table.rowVars]

/-- **The table of a word of the columns of `B`** is the table whose columns hold it. -/
theorem find?_column {t : Table} (ht : t ∈ packs.tables) {i : ℕ} (h1 : t.start ≤ i)
    (h2 : i < t.start + 5 * 2 ^ t.rowVars) :
    packs.tables.find? (fun t ↦ t.start ≤ i ∧ i < t.start + 5 * 2 ^ t.rowVars) = some t := by
  cases h : packs.overflow
  · rw [tables_one packs h, List.mem_singleton] at ht
    subst ht
    rw [tables_one packs h]
    exact List.find?_cons_of_pos (decide_eq_true ⟨h1, h2⟩)
  · rw [tables_two packs h] at ht ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact List.find?_cons_of_pos (decide_eq_true ⟨h1, h2⟩)
    · dsimp only [Table.rowVars] at h1 h2
      have hn : ¬ (0 ≤ i ∧ i < 0 + 5 * 2 ^ (packs.log - 1 + 13)) := by omega
      rw [List.find?_cons_of_neg (by simpa [Table.rowVars] using hn)]
      exact List.find?_cons_of_pos (decide_eq_true ⟨h1, h2⟩)

/-- No table holds a word at or past `bWords`. -/
theorem find?_column_none {i : ℕ} (hi : packs.bWords ≤ i) :
    packs.tables.find? (fun t ↦ t.start ≤ i ∧ i < t.start + 5 * 2 ^ t.rowVars) = none :=
  List.find?_eq_none.mpr fun t ht ↦ by have := start_add_le_bWords packs ht; simp only [decide_eq_true_eq]; omega

theorem le_two_pow_bits (n : ℕ) : n ≤ 2 ^ bits n := by
  unfold bits Spec.Pi1.log2Ceil
  split_ifs with h
  · simpa only [pow_zero] using h
  · have := Nat.lt_log2_self (n := n - 1)
    rw [pow_succ]
    omega

theorem three_le_log_forCalls (n : ℕ) : (Packs.forCalls n).overflow → 3 ≤ (Packs.forCalls n).log :=
  fun _ ↦ (forCalls_log n).trans' (by omega)

/-- **The tables of `Packs.forCalls n` hold the `n` calls.** -/
theorem le_tableCalls_forCalls (n : ℕ) : n ≤ (Packs.forCalls n).tableCalls := by
  have h4 := forCalls_log n
  set packs := Packs.forCalls n
  have hP : (n + pack - 1) / pack ≤ 2 ^ packs.log :=
    (le_two_pow_bits _).trans (Nat.pow_le_pow_right two_pos (le_max_left _ _))
  have hn : n ≤ pack * ((n + pack - 1) / pack) := by
    simp only [pack]
    omega
  cases h : packs.overflow
  · rw [tableCalls_eq_calls packs h, Packs.calls]
    exact hn.trans (Nat.mul_le_mul_left _ hP)
  · have hfit : (n + pack - 1) / pack ≤ 5 <<< (packs.log - 3) := by
      have h' : packs.overflow = decide (packs.log ≥ 7 ∧ (n + pack - 1) / pack ≤ 5 <<< (packs.log - 3)) := rfl
      rw [h] at h'
      exact (of_decide_eq_true h'.symm).2
    obtain ⟨k, hk⟩ : ∃ k, packs.log = k + 3 := ⟨packs.log - 3, by omega⟩
    rw [tableCalls_eq, tablePacks, tables_two packs h]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Table.count, add_zero]
    rw [hk, show k + 3 - 1 = k + 2 by omega, show k + 3 - 3 = k by omega, pow_add]
    rw [hk, show k + 3 - 3 = k by omega, Nat.shiftLeft_eq] at hfit
    refine hn.trans (Nat.mul_le_mul_left _ (hfit.trans ?_))
    omega

/-- **The tables hold at most the raw lanes' calls** when an overflow table has a page of at least eight packs. -/
theorem tableCalls_le_calls (packs : Packs) (hv : packs.overflow → 3 ≤ packs.log) : packs.tableCalls ≤ packs.calls :=
  Nat.mul_le_mul_left _ (tablePacks_le_count packs hv)

end Middle.Proof

end
