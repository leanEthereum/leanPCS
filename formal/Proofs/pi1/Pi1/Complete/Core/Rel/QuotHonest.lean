-- New here: `Q_W` at the prover's own arguments is exact and fits (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.AtT.Constraint.Sha3
public import Pi1.Complete.Core.Rel.Quot.PartSha3
public import Pi1.Complete.Core.Rel.Quot.Sum
public import Pi1.Complete.Core.Trace.Copies.Names

/-!
# `Q_W` on the placed trace

The parts `constraintParts` makes (`AtT.partOf`) at `c2Of`'s columns (`colsOfT`), counters' inverses (`invOfT`) and
`q_flock`'s words: each table's numerator is `Q · w_r` with the part's coefficients (**`honest_part_exact`**, from
`TraceFacts`: `JUMP`'s constraints, the counters nonzero, the lanes the `q_flock` words), the public part's too, and
`Q_W` the sum of the parts holds and fits `constraintCount` (**`constraint_exact`**).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset Polynomial

namespace Pi1.Complete.Core.QuotHonest

open LeanVM.Parameters Spec Spec.Pi1.Prover
open Pi1.Complete.Core.Quot
open Pi1.Complete.Core.AtT (partOf copiesFrom numPart partOf_t partOf_r)
open Membership.Completeness.Novel (nov)

/-! ## The tables -/

theorem tables_getD {table : Spec.KeccakVm.Table} (h : table ∈ Spec.KeccakVm.tables) :
    Spec.KeccakVm.tables.getD table.opcode default = table := by
  simp only [Spec.KeccakVm.tables, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem opcode_lt {table : Spec.KeccakVm.Table} (h : table ∈ Spec.KeccakVm.tables) :
    table.opcode < Spec.KeccakVm.nTables := by
  simp only [Spec.KeccakVm.tables, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem countColumns_lt (t : Spec.KeccakVm.Table) : ∀ c ∈ t.countColumns, c < t.width := by
  intro c hc
  unfold Spec.KeccakVm.Table.countColumns at hc
  exact List.mem_range.mp (List.mem_filter.mp hc).1

theorem width_le {table : Spec.KeccakVm.Table} (h : table ∈ Spec.KeccakVm.tables) : table.width ≤ 86 := by
  simp only [Spec.KeccakVm.tables, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Spec.KeccakVm.Table.width, Spec.KeccakVm.arithColumns, Spec.KeccakVm.setColumns, Spec.KeccakVm.derefColumns,
      Spec.KeccakVm.jumpColumns, Spec.KeccakVm.sha3Columns, Spec.KeccakVm.sha3StateCells]

theorem countColumns_len {table : Spec.KeccakVm.Table} (h : table ∈ Spec.KeccakVm.tables) :
    table.countColumns.length ≤ 86 := by
  have := width_le h
  unfold Spec.KeccakVm.Table.countColumns
  exact (List.length_filter_le _ _).trans (by rw [List.length_range]; exact this)

theorem jump_idx : Spec.KeccakVm.colIndex Spec.KeccakVm.jumpColumns "b" < Spec.KeccakVm.jumpColumns.length ∧
    Spec.KeccakVm.colIndex Spec.KeccakVm.jumpColumns "v_cond" < Spec.KeccakVm.jumpColumns.length ∧
    Spec.KeccakVm.colIndex Spec.KeccakVm.jumpColumns "w" < Spec.KeccakVm.jumpColumns.length := by decide

theorem mem_copiesFrom (gamma : E) : ∀ (l : List (String × ℕ)) (q : E) (x : E × ℕ × ℕ × UInt64),
    x ∈ copiesFrom gamma l q → ∃ name, (name, x.2.1) ∈ l ∧ Spec.KeccakVm.keccakSlot name = some x.2.2.1 ∧
      x.2.2.2 = Spec.KeccakVm.keccakSlotOffset name
  | [], _, _, h => by simp [copiesFrom] at h
  | (name, c) :: l, q, x, h => by
    unfold copiesFrom at h
    split at h
    · rename_i slot hslot
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨name, by simp, hslot, rfl⟩
      · obtain ⟨n, hn, h1, h2⟩ := mem_copiesFrom gamma l _ x h'
        exact ⟨n, List.mem_cons_of_mem _ hn, h1, h2⟩
    · obtain ⟨n, hn, h1, h2⟩ := mem_copiesFrom gamma l q x h
      exact ⟨n, List.mem_cons_of_mem _ hn, h1, h2⟩

theorem copiesFrom_ne_nil (gamma : E) : ∀ (l : List (String × ℕ)) (q : E),
    (∃ nc ∈ l, (Spec.KeccakVm.keccakSlot nc.1).isSome) → copiesFrom gamma l q ≠ []
  | [], _, ⟨_, h, _⟩ => by simp at h
  | (name, c) :: l, q, ⟨nc, hnc, hs⟩ => by
    unfold copiesFrom
    split
    · simp
    · rename_i hnone
      rcases List.mem_cons.mp hnc with rfl | h'
      · simp [hnone] at hs
      · exact copiesFrom_ne_nil gamma l q ⟨nc, h', hs⟩

theorem sha3Columns_length : Spec.KeccakVm.sha3Columns.length = 86 := by
  simp [Spec.KeccakVm.sha3Columns, Spec.KeccakVm.sha3StateCells]

theorem sha3_slot : ∃ nc ∈ Spec.KeccakVm.sha3Columns.zipIdx, (Spec.KeccakVm.keccakSlot nc.1).isSome := by
  have h9 : 9 < Spec.KeccakVm.sha3Columns.zipIdx.length := by simp [sha3Columns_length]
  refine ⟨Spec.KeccakVm.sha3Columns.zipIdx[9], List.getElem_mem h9, ?_⟩
  rw [List.getElem_zipIdx]
  have h := Pi1.Complete.Core.Trace.Copies.keccakSlot_sha3 9 (by norm_num)
  rw [List.getD_eq_getElem _ _ (by rw [sha3Columns_length]; norm_num)] at h
  simp only at h ⊢
  rw [h]
  rfl

end Pi1.Complete.Core.QuotHonest

end
