-- New here: `C1`'s words determine the trace's tables, memory and bytecode counts.
module

public import Pi1.Complete.Bad.Bus.Unique.Commit
public import Pi1.Complete.Core.Batch.Good.Qflock
public import Pi1.Complete.Core.Batch.Weights.Layout
public import Pi1.Stack.Basis

/-!
# `C1`'s words determine the trace

Each column of `C1` is its basis-`B` coefficients at its block (`c1Words_at`, as `Good.c1Words_qflock` for `q_flock`),
and the basis-`B` coefficients of `2^r` values determine them (`Pi1.Stack.basisValue_bCoefficients`). So two traces of
one shape and well-shaped sizes (`Sized`) with the same words of `C1` have the same tables, memory and bytecode final
counts (**`c1Words_determine`**), hence the same degenerate `β`s (**`betaPairs_of_c1Words`**).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Bad

open Common LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open Spec.Pi1 Spec.Pi1.Prover Security.Pi1 Pi1.Complete.Good Pi1.Complete.Weights

/-- **`C1`'s words at a column's block** are the column's words (its basis-`B` coefficients). -/
theorem c1Words_at (T : Trace) (z : Array K) {col : Column} {l v o : ℕ}
    (hmem : (col, l, v, o) ∈ (StackLayout.new (c1Columns T.shape)).blocks) {x : ℕ} (hx : x < 2 ^ v) :
    (c1Words T z).toArray.getD (o + x) 0 = (c1ColumnWords T z col v).getD x 0 := by
  set L := StackLayout.new (c1Columns T.shape) with hLdef
  have hinside : o + 2 ^ v ≤ 2 ^ L.vars := by
    have hl : (l, v, o) ∈ L.limbs col := by
      unfold StackLayout.limbs
      exact List.mem_map.mpr ⟨(col, l, v, o), List.mem_filter.mpr ⟨hmem, by simp⟩, rfl⟩
    exact ((layoutGood_new _ (functional_c1 T.shape)) col (l, v, o) hl).2.2
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  have hseq := blocks_seq (c1Columns T.shape)
  rw [← hLdef, hsplit] at hseq
  obtain ⟨-, hseq2, hcross⟩ := List.pairwise_append.mp hseq
  have hpost := (List.pairwise_cons.mp hseq2).1
  have hpos : o + x < 2 ^ L.vars := by omega
  show (fillStack L.vars (L.blocks.map fun (column, _, vars, offset) ↦
    (offset, (c1ColumnWords T z column vars).extract 0 (2 ^ vars)))).toArray.getD (o + x) 0 = _
  rw [fillStack_getD _ _ _ hpos, hsplit, List.map_append, List.map_cons]
  have key := fillWords_at
    (pre.map fun (column, _, vars, offset) ↦ (offset, (c1ColumnWords T z column vars).extract 0 (2 ^ vars)))
    (post.map fun (column, _, vars, offset) ↦ (offset, (c1ColumnWords T z column vars).extract 0 (2 ^ vars)))
    o ((c1ColumnWords T z col v).extract 0 (2 ^ v)) (2 ^ v) x hx
    (fun ob hob ↦ by
      obtain ⟨⟨c, l', v', o'⟩, hm, rfl⟩ := List.mem_map.mp hob
      have hb1 := hcross _ hm (col, l, v, o) List.mem_cons_self
      simp only [Before] at hb1
      dsimp only at hb1 ⊢
      simp only [Array.size_extract]
      rw [Nat.sub_zero]
      exact (Nat.add_le_add_left (Nat.min_le_left _ _) o').trans hb1)
    (fun ob hob ↦ by
      obtain ⟨⟨c, l', v', o'⟩, hm, rfl⟩ := List.mem_map.mp hob
      have := hpost _ hm
      simp only [Before] at this
      dsimp only at this ⊢
      exact this)
    (Array.replicate (2 ^ L.vars) 0) (by simpa using hpos) (by simp [Array.getD_eq_getD_getElem?, hpos])
  rw [key]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  split_ifs <;> simp_all

/-- A piece of `C1`'s columns has a block. -/
theorem block_of_mem {S : Spec.Pi1.Shape} {col : Column} {h : ℕ} (hm : (col, h, false) ∈ c1Columns S) :
    ∃ o, (col, 0, h, o) ∈ (StackLayout.new (c1Columns S)).blocks := by
  have hp : (col, 0, h) ∈ Pi1.Ids.piecesOf (c1Columns S) := by
    unfold Pi1.Ids.piecesOf
    rw [List.mem_mergeSort]
    exact List.mem_flatMap.mpr ⟨(col, h, false), hm, by simp⟩
  have hproj := Pi1.Ids.fold_proj (Pi1.Ids.piecesOf (c1Columns S)) ([], 0)
  have hb : (StackLayout.new (c1Columns S)).blocks = ((Pi1.Ids.piecesOf (c1Columns S)).foldl Pi1.Ids.blkStep
      ([], 0)).1 := rfl
  rw [← hb] at hproj
  simp only [List.map_nil, List.nil_append] at hproj
  rw [← hproj] at hp
  obtain ⟨⟨c, l, v, o⟩, hmem, he⟩ := List.mem_map.mp hp
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact ⟨o, hmem⟩

/-- **A column of `C1` read back**: two traces of one shape whose `C1` words agree have the same `2^h` values in a
column of `C1` of `h ≤ 31` variables. -/
theorem column_eq_of_words {T T' : Trace} (hs : T.shape = T'.shape) (z z' : Array K)
    (hw : (c1Words T z).toArray = (c1Words T' z').toArray) {col : Column} {h : ℕ}
    (hm : (col, h, false) ∈ c1Columns T.shape)
    (hh : h ≤ 31) {a a' : Array K} (ha : a.size = 2 ^ h) (ha' : a'.size = 2 ^ h)
    (hc : c1ColumnWords T z col h = Spec.Pi1.bCoefficients h a)
    (hc' : c1ColumnWords T' z' col h = Spec.Pi1.bCoefficients h a') : a = a' := by
  obtain ⟨o, hmem⟩ := block_of_mem hm
  have hmem' : (col, 0, h, o) ∈ (StackLayout.new (c1Columns T'.shape)).blocks := hs ▸ hmem
  have hB : Spec.Pi1.bCoefficients h a = Spec.Pi1.bCoefficients h a' := by
    refine Membership.Claims.Ntt.array_ext_getD_K (by rw [Pi1.Stack.bCoefficients_size,
      Pi1.Stack.bCoefficients_size, ha, ha']) fun x hx ↦ ?_
    rw [Pi1.Stack.bCoefficients_size, ha] at hx
    rw [← hc, ← hc', ← c1Words_at T z hmem hx, ← c1Words_at T' z' hmem' hx, hw]
  refine Membership.Claims.Ntt.array_ext_getD_K (by rw [ha, ha']) fun x hx ↦ ?_
  rw [ha] at hx
  rw [← Pi1.Stack.basisValue_bCoefficients hh a ha hx, ← Pi1.Stack.basisValue_bCoefficients hh a' ha' hx, hB]

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.column_eq_of_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.column_eq_of_words
