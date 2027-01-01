module

public import Pi1.Proof.Pages
public import Pi1.Proof.Parts.Phases

/-!
# The places of the tables

A word of a table decodes to its pack and its pack row (`word_mod`, `word_div`). The columns of the tables are apart
and end at `bWords` (`find?_column`, `start_add_le_bWords`), and a pack that no table holds is past them
(`tablePacks_le_of_find?_none`). `Packs.forCalls n` has at least sixteen packs (`forCalls_log`), so an
overflow table has a page of at least eight packs (`three_le_log_forCalls`), and its tables hold the `n` calls
(**`le_tableCalls_forCalls`**). The tables hold at most the raw lanes' calls (`tableCalls_le_calls`).
-/

@[expose] public section

namespace Pi1.Proof

open Spec.Pi1 Spec.Pi1.Keccak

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
theorem first_add_capacity_le {t : Table} (ht : t ∈ packs.tables) : t.first + t.capacity ≤ tablePacks packs := by
  cases h : packs.overflow
  · rw [tables_one packs h, List.mem_singleton] at ht
    simp [tablePacks, tables_one packs h, ht]
  · rw [tables_two packs h] at ht
    simp only [tablePacks, tables_two packs h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp [Table.capacity, Table.nestedPacks, Table.count]

theorem first_add_count_le {t : Table} (ht : t ∈ packs.tables) : t.first + t.count ≤ tablePacks packs := by
  have := first_add_capacity_le packs ht
  simp only [Table.capacity] at this
  omega

/-- A table's pack is a pack of the raw lanes when an overflow table has a page of at least eight packs. -/
theorem first_add_lt_count {t : Table} (ht : t ∈ packs.tables) (hv : packs.overflow → 3 ≤ packs.log) {p : ℕ}
    (hp : p < t.count) : t.first + p < packs.count :=
  (show t.first + p < tablePacks packs by have := first_add_count_le packs ht; omega).trans_le
    (tablePacks_le_count packs hv)

/-- **A pack that no table holds** is past the tables' packs. -/
theorem tablePacks_le_of_find?_none {p : ℕ}
    (h : packs.tables.find? (fun t ↦ t.first ≤ p ∧ p < t.first + t.capacity) = none) : tablePacks packs ≤ p := by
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
  unfold bits Spec.Scalar.log2Ceil
  split_ifs with h
  · simpa only [pow_zero] using h
  · have hlt : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) := Nat.lt_log2_self
    omega

/-- The rule selects the least log of at least four that holds all the packs. -/
theorem forCalls_log_eq (n : ℕ) :
    (Packs.forCalls n).log = max (bits ((n + pack - 1) / pack)) 4 := by
  let m := (n + pack - 1) / pack
  let l := Nat.log2 (max m 16)
  let k := max (bits m) 4
  have h4 : 4 ≤ l := (Nat.le_log2 (show max m 16 ≠ 0 by omega)).mpr (le_max_right m 16)
  have hm : m ≤ 2 ^ k := (le_two_pow_bits m).trans (Nat.pow_le_pow_right two_pos (le_max_left _ _))
  have hk : 16 ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (show 4 ≤ k from le_max_right _ _)
  have hl : l ≤ k := by
    have h : 2 ^ l ≤ max m 16 := (Nat.le_log2 (show max m 16 ≠ 0 by omega)).mp le_rfl
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (h.trans (max_le hm hk))
  have hbits (j : ℕ) (hj : 4 ≤ j) (h : m ≤ 2 ^ j) : k ≤ j := by
    refine max_le ?_ hj
    unfold bits Spec.Scalar.log2Ceil
    split_ifs
    · exact Nat.zero_le _
    · have hlt : Nat.log2 (m - 1) < j := (Nat.log2_lt (by omega)).mpr (by omega)
      exact hlt
  have hup : m < 2 ^ (l + 1) :=
    lt_of_le_of_lt (le_max_left m 16) Nat.lt_log2_self
  change (if m - 2 ^ l = 0 then (⟨l, false, false⟩ : Packs)
    else if l ≥ 6 ∧ m - 2 ^ l ≤ 2 ^ l / 4 + 2 ^ l / 64 then
      ⟨l + 1, true, decide (m - 2 ^ l > 2 ^ l / 4)⟩ else ⟨l + 1, false, false⟩).log = k
  split
  · exact le_antisymm hl (hbits l h4 (by omega))
  · have hne : l ≠ k := by rintro h; rw [← h] at hm; omega
    have he : l + 1 = k := le_antisymm (by omega) (hbits (l + 1) (by omega) hup.le)
    split <;> exact he

theorem three_le_log_forCalls (n : ℕ) : (Packs.forCalls n).overflow → 3 ≤ (Packs.forCalls n).log :=
  fun _ ↦ (forCalls_log n).trans' (by omega)

/-- **The tables of `Packs.forCalls n` hold the `n` calls.** -/
theorem le_tableCalls_forCalls (n : ℕ) : n ≤ (Packs.forCalls n).tableCalls := by
  let m := (n + pack - 1) / pack
  let l := Nat.log2 (max m 16)
  have hn : n ≤ pack * m := by unfold m pack; omega
  rw [tableCalls_eq]
  refine hn.trans (Nat.mul_le_mul_left _ ?_)
  have hmax : m < 2 ^ (l + 1) :=
    lt_of_le_of_lt (le_max_left m 16) Nat.lt_log2_self
  change m ≤ tablePacks (if m - 2 ^ l = 0 then ⟨l, false, false⟩
    else if l ≥ 6 ∧ m - 2 ^ l ≤ 2 ^ l / 4 + 2 ^ l / 64 then
      ⟨l + 1, true, decide (m - 2 ^ l > 2 ^ l / 4)⟩ else ⟨l + 1, false, false⟩)
  split_ifs with he hf
  · simp [tablePacks, Packs.tables, Table.capacity, Table.nestedPacks, Table.count]
    omega
  · have hl := hf.1
    have hp : 2 ^ l = 2 ^ (l + 1 - 3) * 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show l + 1 - 3 + 2 = l by omega]
    rw [tablePacks_overflow (⟨l + 1, true, decide (m - 2 ^ l > 2 ^ l / 4)⟩ : Packs) rfl (show 3 ≤ l + 1 by omega)]
    by_cases hnested : m - 2 ^ l > 2 ^ l / 4 <;> simp only [hnested, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte] <;> omega
  · simpa [tablePacks, Packs.tables, Table.capacity, Table.nestedPacks, Table.count] using hmax.le

/-- **The tables hold at most the raw lanes' calls** when an overflow table has a page of at least eight packs. -/
theorem tableCalls_le_calls (packs : Packs) (hv : packs.overflow → 3 ≤ packs.log) : packs.tableCalls ≤ packs.calls :=
  Nat.mul_le_mul_left _ (tablePacks_le_count packs hv)

/-! ## Nested addresses and consecutive views -/

open Pi1.Statement
variable {s : Packs} {t : Table}

theorem nested_page (ht : t ∈ s.tables) (hs : 0 < t.nestedPacks) : t.pageLog = t.log := by
  unfold Packs.tables at ht
  split at ht
  · rw [List.mem_singleton.mp ht]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · simp [Table.nestedPacks] at hs
    · rfl

theorem nested_size (hs : 0 < t.nestedPacks) :
    4 ≤ t.log ∧ t.nestedPacks = 2 ^ (t.log - 4) ∧ t.count = 16 * t.nestedPacks := by
  have h : t.nestedPacks = t.count / 16 := by
    cases h : t.nested <;> simp [Table.nestedPacks, h] at hs ⊢
  have hl : 4 ≤ t.log := by
    by_contra! hlt
    have hsmall : t.count < 16 := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    omega
  have hc : t.count = 16 * 2 ^ (t.log - 4) := by
    rw [Table.count, show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, Nat.add_sub_of_le hl]
  rw [hc, Nat.mul_div_cancel_left _ (by decide)] at h
  exact ⟨hl, h, by rw [h, hc]⟩

/-- Recover both fields from a low part strictly below the stride. -/
theorem split_address {a n : ℕ} (ha : a < n) (b : ℕ) :
    (a + n * b) % n = a ∧ (a + n * b) / n = b := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt ha, zero_add]
  exact ⟨rfl, rfl⟩

theorem word_page (hp : t.pageLog = t.log) {p : ℕ} (h : p < t.count) (q : ℕ) :
    t.word p q = p + t.count * q := by
  change p < 2 ^ t.log at h
  simp [Table.word, hp, Nat.mod_eq_of_lt h,
    Nat.div_eq_of_lt h, Table.count, mul_comm]

/-- The inverse works on the full nested cube. Group 15 of that cube is padding. -/
theorem local_lt {e q : ℕ} (he : e < t.nestedPacks) (hq : q < 8192) :
    e + t.nestedPacks * (q / 512) < t.count := by
  have hc := (nested_size (Nat.zero_le e |>.trans_lt he)).2.2
  have hg : q / 512 < 16 := by omega
  calc
    _ < t.nestedPacks * (q / 512 + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ t.nestedPacks * 16 := Nat.mul_le_mul_left _ hg
    _ = t.count := by rw [hc, mul_comm]

theorem nested_word (hp : t.pageLog = t.log) {e q : ℕ} (he : e < t.nestedPacks) (hq : q < 8192) :
    t.nestedWord e q = e + t.nestedPacks * (q / 512) + t.count * (7680 + q % 512) := by
  rw [Table.nestedWord, mul_comm (q / 512), word_page hp (local_lt he hq)]

theorem nested_bounds (hp : t.pageLog = t.log) {e q : ℕ} (he : e < t.nestedPacks) (hq : q < 8192) :
    t.count * 7680 ≤ t.nestedWord e q ∧ t.nestedWord e q < 2 ^ t.rowVars := by
  have hl := local_lt he hq
  rw [nested_word hp he hq]
  constructor
  · exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _)
  · calc
      _ < t.count * (7680 + q % 512 + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ t.count * 8192 := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ t.rowVars := by rw [Table.rowVars, pow_add]; rfl

theorem used_row {j y z : ℕ} (hj : j < 24) (hy : y < 5) (hz : z < 64) :
    z + 64 * plane j y < 7680 := by unfold plane; omega

theorem column_bounds {x w : ℕ} (hx : x < 5) (hw : w < 2 ^ t.rowVars) :
    t.start ≤ t.column x + w ∧ t.column x + w < t.start + 5 * 2 ^ t.rowVars := by
  unfold Table.column
  have hs := Nat.mul_le_mul_right (2 ^ t.rowVars) (show x + 1 ≤ 5 from hx)
  rw [Nat.succ_mul] at hs
  omega

theorem before_raw (ht : t ∈ s.tables) {x w : ℕ} (hx : x < 5) (hw : w < 2 ^ t.rowVars) :
    t.column x + w < s.bWords :=
  (column_bounds hx hw).2.trans_le (start_add_le_bWords s ht)

theorem columns_injective {a b : Table} (ha : a ∈ s.tables) (hb : b ∈ s.tables) {x y w w' : ℕ}
    (hx : x < 5) (hy : y < 5) (hw : w < 2 ^ a.rowVars) (hw' : w' < 2 ^ b.rowVars)
    (h : a.column x + w = b.column y + w') : a = b ∧ x = y ∧ w = w' := by
  obtain ⟨ha₁, ha₂⟩ := column_bounds hx hw
  obtain ⟨hb₁, hb₂⟩ := column_bounds hy hw'
  have fa := find?_column s ha ha₁ ha₂
  have fb := find?_column s hb hb₁ hb₂
  rw [h, fb] at fa
  have hab := (Option.some.inj fa).symm
  subst b
  have he := Nat.add_left_cancel (show a.start + (x * 2 ^ a.rowVars + w) =
      a.start + (y * 2 ^ a.rowVars + w') by simpa only [Table.column, add_assoc] using h)
  rw [add_comm _ w, add_comm _ w', mul_comm x, mul_comm y] at he
  obtain ⟨hm, hd⟩ := split_address hw x
  rw [he, (split_address hw' y).1] at hm
  rw [he, (split_address hw' y).2] at hd
  exact ⟨rfl, hd.symm, hm.symm⟩

theorem first_add_lt (ht : t ∈ s.tables) (hv : s.overflow → 3 ≤ s.log) {p : ℕ} (hp : p < t.capacity) :
    t.first + p < s.count :=
  lt_of_lt_of_le (Nat.add_lt_add_left hp _) ((first_add_capacity_le _ ht).trans (tablePacks_le_count _ hv))

theorem pull_get (t : Table) (c : Trace) (x : ℕ) {row : ℕ} (hr : row < 2 ^ t.nestedTable.rowVars) :
    t.pull c (t.start + x * 2 ^ t.nestedTable.rowVars + row) =
      c (t.column x + t.nestedWord (row % t.nestedPacks) (row / t.nestedPacks)) := by
  rw [Table.pull, add_assoc, Nat.add_sub_cancel_left, add_comm _ row, mul_comm x,
    (split_address hr x).1, (split_address hr x).2]

theorem virtual_count (hs : 0 < t.nestedPacks) : t.nestedTable.count = t.nestedPacks :=
  (nested_size hs).2.1.symm

/-- `Consecutive first stop views` says the views partition [first, stop). -/
def Consecutive : ℕ → ℕ → List View → Prop
  | first, stop, [] => first = stop
  | first, stop, (a, _) :: rest => a.first = first ∧ Consecutive (first + a.count) stop rest

theorem views_cons (t : Table) (c : Trace) (rest : List View) (stop : ℕ) :
    Consecutive t.first stop (t.views c ++ rest) ↔ Consecutive (t.first + t.capacity) stop rest := by
  by_cases hs : 0 < t.nestedPacks
  · simp only [Table.views, hs, ↓reduceIte, List.cons_append, List.nil_append, Consecutive,
      show t.nestedTable.first = t.first + t.count from rfl, virtual_count hs, Table.capacity, add_assoc, true_and]
  · have h := Nat.eq_zero_of_not_pos hs
    simp [Table.views, h, Table.capacity, Consecutive]

theorem views_consecutive (s : Packs) (c : Trace) : Consecutive 0 (tablePacks s) (s.views c) := by
  cases h : s.overflow
  · let a : Table := ⟨0, s.log, s.log, 0, false⟩
    change Consecutive 0 _ (s.tables.flatMap _)
    rw [show s.tables = [a] by simp [Packs.tables, h, a], List.flatMap_cons, List.flatMap_nil]
    apply (views_cons a c [] _).2
    simp [Consecutive, tablePacks, Packs.tables, h, a]
  · let a : Table := ⟨0, s.log - 1, s.log - 3, 0, false⟩
    let b : Table := ⟨a.count, a.pageLog, a.pageLog, 5 * 2 ^ a.rowVars, s.nested⟩
    have ht : s.tables = [a, b] := by simp [Packs.tables, h, a, b]
    rw [Packs.views, ht, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
    apply (views_cons a c _ _).2
    rw [show a.first + a.capacity = b.first by simp [a, b, Table.capacity, Table.nestedPacks]]
    apply (views_cons b c [] _).2
    simp [Consecutive, tablePacks, ht, b, a, Table.capacity, Table.nestedPacks, Table.count]

theorem Consecutive.le {a b : ℕ} {vs : List View} (h : Consecutive a b vs) : a ≤ b := by
  induction vs generalizing a with
  | nil => exact le_of_eq h
  | cons v vs ih =>
    obtain ⟨t, c⟩ := v
    exact (Nat.le_add_right _ _).trans (ih h.2)

theorem Consecutive.exists_view {a b p : ℕ} {vs : List View} (h : Consecutive a b vs)
    (ha : a ≤ p) (hb : p < b) : ∃ v ∈ vs, v.1.first ≤ p ∧ p < v.1.first + v.1.count := by
  induction vs generalizing a with
  | nil => have : a = b := h; omega
  | cons v vs ih =>
    obtain ⟨t, c⟩ := v
    unfold Consecutive at h
    obtain ⟨rfl, ht⟩ := h
    by_cases hp : p < t.first + t.count
    · exact ⟨_, List.mem_cons_self, ha, hp⟩
    · obtain ⟨v, hv, h₁, h₂⟩ := ih ht (le_of_not_gt hp)
      exact ⟨v, List.mem_cons_of_mem _ hv, h₁, h₂⟩

theorem Consecutive.end_le {a b : ℕ} {vs : List View} {v : View}
    (h : Consecutive a b vs) (hv : v ∈ vs) : v.1.first + v.1.count ≤ b := by
  induction vs generalizing a with
  | nil => cases hv
  | cons x xs ih =>
    obtain ⟨t, c⟩ := x
    unfold Consecutive at h
    obtain ⟨rfl, ht⟩ := h
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact ht.le
    · exact ih ht hmem

end Pi1.Proof

end
