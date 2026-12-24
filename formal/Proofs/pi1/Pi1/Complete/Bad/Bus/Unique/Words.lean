-- New here: `C1`'s words determine the trace's tables, memory and bytecode counts.
module

public import Pi1.Complete.Bad.Bus.Unique.Commit
public import Pi1.Complete.Core.Batch.Good.Qflock
public import Pi1.Complete.Core.Batch.Weights.Layout
public import Pi1.Stack.Basis
import Pi1.Complete.Core.Rel.Assemble.C1.Block
import Pi1.Ids.RingIn
public import Spec.Pi1.Prover.Columns

/-!
# `C1`'s words determine the trace

Each column of `C1` is its basis-`B` coefficients at its block (`Core.Assemble.C1.c1Words_block`,
as `Good.c1Words_qflock` for `q_flock`),
and the basis-`B` coefficients of `2^r` values determine them (`Pi1.Stack.basisValue_bCoefficients`). So two traces of
one shape and well-shaped sizes (`Sized`) with the same words of `C1` have the same tables, memory and bytecode final
counts (**`c1Words_determine`**), hence the same degenerate `β`s (**`betaPairs_of_c1Words`**).
-/

@[expose] public section

namespace Pi1.Complete.Bad

open Common LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open Spec.Pi1 Spec.Pi1.Prover Security.Pi1 Pi1.Complete.Good Pi1.Complete.Weights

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
    refine Base.Ntt.array_ext_getD_K (by rw [Pi1.Stack.bCoefficients_size,
      Pi1.Stack.bCoefficients_size, ha, ha']) fun x hx ↦ ?_
    rw [Pi1.Stack.bCoefficients_size, ha] at hx
    rw [← hc, ← hc', ← Core.Assemble.C1.c1Words_block T z hmem hx,
      ← Core.Assemble.C1.c1Words_block T' z' hmem' hx, hw]
  refine Base.Ntt.array_ext_getD_K (by rw [ha, ha']) fun x hx ↦ ?_
  rw [ha] at hx
  rw [← Pi1.Stack.basisValue_bCoefficients hh a ha hx, ← Pi1.Stack.basisValue_bCoefficients hh a' ha' hx, hB]

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.column_eq_of_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.column_eq_of_words
