-- New here: `C1`'s honest columns read back at the digits of `t` (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.All
public import Pi1.Complete.Core.Batch.Good.Qflock

/-!
# `C1`'s honest columns read back

The prover fills `C1` by `fillStack` (`Spec.Pi1.Prover.c1Words`): each block of `StackLayout.new (c1Columns shape)`
holds its column's words (`c1ColumnWords`), the basis-`B` coefficients of the column's values (`q_flock` its words
as they are).

* **`c1Words_block`**: `C1`'s words at any block are the block's column's words (`c1Words_qflock`, for any block).
* **`kLimb`**: a `K` column listed once has its one block, limb `0`, of the column's variables.
* **`stackK_c1`**: a `K` column's block of the honest `C1` is the column's words.
* **`c1_read`**: a `K` column whose words are the basis-`B` coefficients of `2^v` values reads, at the first `v` digits
  of `t`, as the polynomial of its values' novel coefficients at `t` (R2's bridge `Values.mleB_subsetSums`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Assemble.C1

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Ids Pi1.Sound.Code Pi1.Complete.Core.AtT
open Base.Novel (nov)

/-! ## `C1`'s words at a block -/

/-- **`C1`'s words at any of its blocks** are the block's column's words. -/
theorem c1Words_block (trace : Trace) (z : Array K) {col : Column} {l v o : ℕ}
    (hb : (col, l, v, o) ∈ (StackLayout.new (c1Columns trace.shape)).blocks) {x : ℕ} (hx : x < 2 ^ v) :
    (c1Words trace z).toArray.getD (o + x) 0 = (c1ColumnWords trace z col v).getD x 0 := by
  set L := StackLayout.new (c1Columns trace.shape) with hLdef
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hb
  have hseq := Pi1.Complete.Good.blocks_seq (c1Columns trace.shape)
  rw [← hLdef, hsplit] at hseq
  obtain ⟨-, hseq2, hcross⟩ := List.pairwise_append.mp hseq
  have hpost := (List.pairwise_cons.mp hseq2).1
  have hinside : o + 2 ^ v ≤ 2 ^ L.vars := Assemble.blocks_inside (c1Columns trace.shape) _ hb
  have hpos : o + x < 2 ^ L.vars := by omega
  show (fillStack L.vars (L.blocks.map fun (column, _, vars, offset) ↦
    (offset, (c1ColumnWords trace z column vars).extract 0 (2 ^ vars)))).toArray.getD (o + x) 0 = _
  rw [Pi1.Complete.Good.fillStack_getD _ _ _ hpos, hsplit, List.map_append, List.map_cons]
  have key := Pi1.Complete.Good.fillWords_at
    (pre.map fun (column, _, vars, offset) ↦ (offset, (c1ColumnWords trace z column vars).extract 0 (2 ^ vars)))
    (post.map fun (column, _, vars, offset) ↦ (offset, (c1ColumnWords trace z column vars).extract 0 (2 ^ vars)))
    o ((c1ColumnWords trace z col v).extract 0 (2 ^ v)) (2 ^ v) x hx
    (fun ob hob ↦ by
      obtain ⟨⟨c, l', v', o'⟩, hm, rfl⟩ := List.mem_map.mp hob
      have hb1 := hcross _ hm (col, l, v, o) List.mem_cons_self
      simp only [Pi1.Complete.Good.Before] at hb1
      dsimp only at hb1 ⊢
      simp only [Array.size_extract]
      rw [Nat.sub_zero]
      exact (Nat.add_le_add_left (Nat.min_le_left _ _) o').trans hb1)
    (fun ob hob ↦ by
      obtain ⟨⟨c, l', v', o'⟩, hm, rfl⟩ := List.mem_map.mp hob
      have := hpost _ hm
      simp only [Pi1.Complete.Good.Before] at this
      dsimp only at this ⊢
      exact this)
    (Array.replicate (2 ^ L.vars) 0) (by simpa using hpos) (by simp [Array.getD_eq_getD_getElem?, hpos])
  rw [key]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  by_cases hc : x < (c1ColumnWords trace z col v).size
  · have h1 : x < min (2 ^ v) (c1ColumnWords trace z col v).size - 0 := by simp; omega
    simp [hx, hc]
  · have h1 : ¬ x < min (2 ^ v) (c1ColumnWords trace z col v).size - 0 := by simp; omega
    simp only [h1, ite_false, Array.getElem?_eq_none (by omega : (c1ColumnWords trace z col v).size ≤ x)]

/-- The honest `C1`'s size. -/
theorem size_c1Of (trace : Trace) : (c1Of trace).size = 2 ^ (StackLayout.new (c1Columns trace.shape)).vars := by
  simp [c1Of, c1Shape]

/-! ## A `K` column's block -/

/-- **A `K` column listed once** has its block: limb `0`, the column's variables. -/
theorem kLimb (columns : List (Column × ℕ × Bool)) {col : Column} {v : ℕ}
    (hone : ∀ v' e, (col, v', e) ∈ columns → v' = v ∧ e = false) (hin : (col, v, false) ∈ columns) :
    ∃ o, ((StackLayout.new columns).limbs col).head? = some (0, v, o) := by
  have hpiece : (col, 0, v) ∈ piecesOf columns := by
    unfold piecesOf
    rw [List.mem_mergeSort]
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨(col, v, false), hin, 0, by simp, rfl⟩
  have hproj := fold_proj (piecesOf columns) ([], 0)
  simp only [List.map_nil, List.nil_append] at hproj
  have hb : ∃ b ∈ (StackLayout.new columns).blocks, (b.1, b.2.1, b.2.2.1) = (col, 0, v) := by
    rcases hR : (piecesOf columns).foldl blkStep ([], 0) with ⟨B, total⟩
    rw [hR] at hproj
    rw [stackLayout_new_eq, hR]
    exact List.mem_map.mp (by rw [hproj]; exact hpiece)
  obtain ⟨⟨c, l', v', o⟩, hbm, hbe⟩ := hb
  simp only [Prod.mk.injEq] at hbe
  obtain ⟨hc, hl, hv⟩ := hbe
  rw [hc, hl, hv] at hbm
  have hlimb : (0, v, o) ∈ (StackLayout.new columns).limbs col := by
    simp only [StackLayout.limbs, List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨_, ⟨hbm, rfl⟩, rfl⟩
  rcases hh : ((StackLayout.new columns).limbs col) with _ | ⟨y, ys⟩
  · rw [hh] at hlimb; simp at hlimb
  · have hy : y ∈ (StackLayout.new columns).limbs col := by rw [hh]; exact List.mem_cons_self
    obtain ⟨e, hey, hl⟩ := Values.mem_limbs hy
    obtain ⟨hyv, rfl⟩ := hone _ _ hey
    refine ⟨y.2.2, ?_⟩
    obtain ⟨a, b, d⟩ := y
    simp only at hyv hl ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_one_iff] at hl
    simp [hl, hyv]

/-- **A `K` column's block of the honest `C1`** is the column's words. -/
theorem stackK_c1 (trace : Trace) {col : Column} {v : ℕ}
    (hone : ∀ v' e, (col, v', e) ∈ c1Columns trace.shape → v' = v ∧ e = false)
    (hin : (col, v, false) ∈ c1Columns trace.shape)
    (hsize : (c1ColumnWords trace (qflockOf trace) col v).size = 2 ^ v) :
    stackK (StackLayout.new (c1Columns trace.shape)) (c1Of trace) col =
      c1ColumnWords trace (qflockOf trace) col v := by
  obtain ⟨o, ho⟩ := kLimb _ hone hin
  have hmem : (0, v, o) ∈ (StackLayout.new (c1Columns trace.shape)).limbs col := List.mem_of_head? ho
  have hb := Assemble.mem_blocks_of_limbs hmem
  have hinside : o + 2 ^ v ≤ 2 ^ (StackLayout.new (c1Columns trace.shape)).vars :=
    Assemble.blocks_inside (c1Columns trace.shape) _ hb
  unfold Spec.Pi1.Prover.stackK
  rw [ho]
  dsimp only
  have hsz : (c1Of trace).size = 2 ^ (StackLayout.new (c1Columns trace.shape)).vars := size_c1Of trace
  refine Array.ext (by rw [Array.size_extract, hsize, hsz]; omega) fun i h1 h2 ↦ ?_
  rw [Array.size_extract] at h1
  have hi : i < 2 ^ v := by omega
  have := c1Words_block trace (qflockOf trace) hb hi
  rw [Array.getElem_extract]
  have e1 : (c1Of trace)[o + i]'(by omega) = (c1Of trace).getD (o + i) 0 := by
    simp [Array.getD_eq_getD_getElem?, show o + i < (c1Of trace).size by omega]
  have e2 : (c1ColumnWords trace (qflockOf trace) col v)[i]'h2 =
      (c1ColumnWords trace (qflockOf trace) col v).getD i 0 := by
    simp [Array.getD_eq_getD_getElem?, h2]
  rw [e1, e2]
  exact this

/-! ## A `K` column read back at the digits -/

/-- `novelK v vals` has size `2^v`. -/
theorem size_novelK (v : ℕ) (vals : Array K) : (novelK v vals).size = 2 ^ v := by
  simp [novelK, novelCoefficients, Base.Ntt.coefficients_size]

/-- **A `K` column of `C1` at the digits of `t`**: when its words are the basis-`B` coefficients of `2^v` values, it
reads, at the first `v` digits, as the polynomial of the values' novel coefficients at `t`. -/
theorem c1_read (trace : Trace) {col : Column} {v : ℕ}
    (hone : ∀ v' e, (col, v', e) ∈ c1Columns trace.shape → v' = v ∧ e = false)
    (hin : (col, v, false) ∈ c1Columns trace.shape) (vals : Array K)
    (hcw : c1ColumnWords trace (qflockOf trace) col v = bCoefficients v vals) (hvals : vals.size = 2 ^ v)
    {n : ℕ} (hn : v ≤ n) (t : E) :
    columnAt (StackLayout.new (c1Columns trace.shape), c1Of trace) col ((digitsE t n).take v) =
      (Pi1.Complete.Core.Quot.memPoly v (novelK v vals)).eval t := by
  simp only [columnAt]
  rw [Values.mleLimbs_kColumn _ _ _ _ (Values.limbs_kColumn fun v' e hm ↦
      ⟨(hone v' e hm).1.le, (hone v' e hm).2⟩),
    stackK_c1 trace hone hin (by rw [hcw, Pi1.Stack.bCoefficients_size, hvals]), hcw]
  have hnov : bCoefficients v vals = subsetSums v (novelK v vals) := by
    unfold novelK
    rw [Pi1.Stack.ofFn_getD vals hvals]
    rfl
  rw [hnov, Values.mleB_subsetSums v _ (size_novelK v vals) _ (by rw [length_digitsE]; exact hn)]
  show novelE v (fun j ↦ ofK ((novelK v vals).getD j 0)) (digitsE t n) = _
  rw [novelE_eval v _ fun l hl ↦ getD_digitsE t (by omega)]
  rfl

end Pi1.Complete.Core.Assemble.C1

end

/-- info: 'Pi1.Complete.Core.Assemble.C1.c1Words_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.C1.c1Words_block

/-- info: 'Pi1.Complete.Core.Assemble.C1.stackK_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.C1.stackK_c1

/-- info: 'Pi1.Complete.Core.Assemble.C1.c1_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.C1.c1_read
