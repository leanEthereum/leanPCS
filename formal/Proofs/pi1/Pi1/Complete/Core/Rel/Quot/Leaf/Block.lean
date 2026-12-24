-- New here: the heap's blocks and the tables' degrees, for the leaf quotients (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Leaf.Table

/-!
# The heap's blocks and the tables' flush degrees

* **`block_r`**: a block of the heap with leaves has the height its kind gives (`HeapProof.rOf`: the memory's, the
  bytecode's, table `t`'s), and a table block's index is a table's;
* **`tables_pull_ne`**: every table pulls at least one tuple; **`tables_degrees`**: each table's flush degrees sum to
  at most `64` on either side (evaluated by the kernel), hence **`tableLeafCount_le`**: a table's leaf count plus
  `2^r` is below `2^32` for `r ≤ 25`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Pi1.Prover Spec.KeccakVm

/-- **A block with leaves has its kind's height.** -/
theorem block_r {s : Spec.Pi1.Shape} (hv : s.validate = true) {b : Spec.Pi1.Block} (hb : b ∈ s.heap.blocks)
    (hl : b.leaves ≠ .unused) :
    b.r = HeapProof.rOf s b.leaves ∧ ∀ t, b.leaves = .table t → t < nTables := by
  rw [HeapProof.heap_eq] at hb
  rcases List.mem_append.mp hb with h | h
  · have hm := (HeapProof.blocksFrom_mem _ _ _ b h).1
    have hu := (HeapProof.sortedOf_perm _ _ _).mem_iff.mp hm
    obtain ⟨hr, -, ht⟩ := HeapProof.usedOf_mem s hv _ hu
    exact ⟨hr, ht⟩
  · exact absurd (HeapProof.unusedBlocks_mem _ _ _ b h).1 hl

/-- **Every table pulls a tuple.** -/
theorem tables_pull_length : ∀ t < nTables, 0 < (Spec.KeccakVm.tables.getD t default).flushes.pull.length := by
  decide

/-- Every table has a pull flush. -/
theorem tables_pull_ne {t : ℕ} (ht : t < nTables) : (Spec.KeccakVm.tables.getD t default).flushes.pull ≠ [] := by
  intro h
  have := tables_pull_length t ht
  rw [h] at this
  simp at this

/-- **The tables' flush degrees**: at most `64` on either side. -/
theorem tables_degrees : ∀ t < nTables,
    ((Spec.KeccakVm.tables.getD t default).flushes.pull.map Spec.Pi1.tupleDegree).sum ≤ 64 ∧
      ((Spec.KeccakVm.tables.getD t default).flushes.push.map Spec.Pi1.tupleDegree).sum ≤ 64 := by
  decide +kernel

/-- **A table's leaf count fits**: `tableLeafCount + 2^r ≤ 2^32` for `r ≤ 25`. -/
theorem tableLeafCount_le {t r : ℕ} (ht : t < nTables) (hr : r ≤ 25) :
    Spec.Pi1.tableLeafCount (Spec.KeccakVm.tables.getD t default) r + 2 ^ r ≤ 2 ^ 32 := by
  obtain ⟨hp, hq⟩ := tables_degrees t ht
  unfold Spec.Pi1.tableLeafCount Spec.Pi1.degree
  simp only
  set n := 2 ^ r
  have hn : n ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) hr
  have hmax : max (1 + ((Spec.KeccakVm.tables.getD t default).flushes.pull.map Spec.Pi1.tupleDegree).sum)
      ((Spec.KeccakVm.tables.getD t default).flushes.push.map Spec.Pi1.tupleDegree).sum ≤ 65 :=
    max_le (by omega) (by omega)
  have hm := Nat.mul_le_mul_right (n - 1) hmax
  have : (65 : ℕ) * 2 ^ 25 + 2 ^ 25 + 2 ^ 25 + 1 ≤ 2 ^ 32 := by norm_num
  have h65 : 65 * (n - 1) ≤ 65 * 2 ^ 25 := Nat.mul_le_mul_left _ (by omega)
  omega

end Pi1.Complete.Core.Quot

end

/-- info: 'Pi1.Complete.Core.Quot.block_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.block_r

/-- info: 'Pi1.Complete.Core.Quot.tables_degrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.tables_degrees

/-- info: 'Pi1.Complete.Core.Quot.tableLeafCount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.tableLeafCount_le
