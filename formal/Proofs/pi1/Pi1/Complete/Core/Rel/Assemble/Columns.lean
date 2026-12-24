-- New here: `C2`'s columns read back (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.C2

/-!
# `C2`'s columns read back

`C2`'s column list (`c2Columns`) names each column once, every column `E`-valued (`c2Columns_nodup`, `c2Cols_ev`),
and `c2Of` places exactly those columns (`placements_fst`). So each placed column reads back as the novel basis of
its coefficients (**`c2_read`**): the heap (`c2_read_heap`), the tree quotient's two chunks, the constraint quotient's
and the leaf quotients' chunks.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Complete.Core.AtT

/-! ## The column list -/

/-- Every column of `c2Columns` is `E`-valued. -/
theorem c2Columns_ev {h : Nat} {cc : List Nat} {lc : List (Nat × List Nat)} {x : Column × Nat × Bool}
    (hx : x ∈ c2Columns h cc lc) : x.2.2 = true := by
  unfold c2Columns at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map] at hx
  rcases hx with ((rfl | rfl | rfl) | ⟨_, -, rfl⟩) | ⟨_, -, _, -, rfl⟩ <;> rfl

theorem zipIdx_snd {α : Type} : ∀ (l : List α) (k : Nat), (l.zipIdx k).map Prod.snd = List.range' k l.length
  | [], _ => rfl
  | a :: l, k => by
    show k :: (l.zipIdx (k + 1)).map Prod.snd = List.range' k (l.length + 1)
    rw [zipIdx_snd l (k + 1), List.range'_succ]

/-- Columns named by distinct indices. -/
theorem nodup_zipIdx_map {α β : Type} (l : List α) (f : Nat → β) (hf : Function.Injective f) (k : Nat) :
    ((l.zipIdx k).map fun x ↦ f x.2).Nodup := by
  have h : (l.zipIdx k).map (fun x ↦ f x.2) = ((l.zipIdx k).map Prod.snd).map f := by rw [List.map_map]; rfl
  rw [h, zipIdx_snd]
  exact List.Nodup.map hf List.nodup_range'

theorem fst_pairs (l : List (Nat × Nat)) (col : Nat → Column) :
    (l.map fun (x : Nat × Nat) ↦ match x with | (e, c) => (col c, e, true)).map Prod.fst = l.map fun x ↦ col x.2 := by
  rw [List.map_map]
  exact List.map_congr_left fun x _ ↦ by obtain ⟨e, c⟩ := x; rfl

theorem mem_pairs {l : List (Nat × Nat)} {col : Nat → Column} {a : Column} (h : a ∈ l.map fun x ↦ col x.2) :
    ∃ c, a = col c := by
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp h
  exact ⟨_, rfl⟩

/-- **`c2Columns` names each column once**, the leaf blocks distinct. -/
theorem c2Columns_nodup (h : Nat) (cc : List Nat) (lc : List (Nat × List Nat)) (hn : (lc.map Prod.fst).Nodup) :
    ((c2Columns h cc lc).map Prod.fst).Nodup := by
  unfold c2Columns
  rw [List.map_append, List.map_append, fst_pairs, List.map_flatMap]
  have hC : ∀ x : Nat × List Nat, ((x.2.zipIdx.map fun (y : Nat × Nat) ↦ match y with
      | (e, chunk) => (Column.leafQuotient x.1 chunk, e, true)).map Prod.fst) =
      x.2.zipIdx.map fun y ↦ Column.leafQuotient x.1 y.2 := fun x ↦ fst_pairs _ _
  have hC' : (lc.flatMap fun (x : Nat × List Nat) ↦ match x with
      | (block, sizes) => (sizes.zipIdx.map fun (y : Nat × Nat) ↦ match y with
        | (e, chunk) => (Column.leafQuotient block chunk, e, true)).map Prod.fst) =
      lc.flatMap fun x ↦ x.2.zipIdx.map fun y ↦ Column.leafQuotient x.1 y.2 :=
    List.flatMap_congr fun x _ ↦ by obtain ⟨b, sizes⟩ := x; exact hC (b, sizes)
  rw [hC']
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨by simp, ?_, ?_⟩, ?_, ?_⟩
  · exact nodup_zipIdx_map cc (fun c ↦ Column.constraintQuotient c) (fun a b h ↦ by cases h; rfl) 0
  · intro a ha b hb hab
    subst hab
    obtain ⟨c, rfl⟩ := mem_pairs hb
    simp at ha
  · refine List.nodup_flatMap.mpr ⟨fun x _ ↦
      nodup_zipIdx_map x.2 (fun c ↦ Column.leafQuotient x.1 c) (fun a b h ↦ by cases h; rfl) 0, ?_⟩
    have hp : lc.Pairwise fun a b ↦ a.1 ≠ b.1 := List.pairwise_map.mp hn
    refine hp.imp fun {a b} hab ↦ ?_
    intro y hya hyb
    obtain ⟨c, rfl⟩ := mem_pairs hya
    obtain ⟨c', hc'⟩ := mem_pairs hyb
    injection hc' with h1 _
    exact hab h1
  · intro a ha b hb hab
    subst hab
    obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hb
    obtain ⟨c, rfl⟩ := mem_pairs hx
    rcases List.mem_append.mp ha with ha | ha
    · simp at ha
    · obtain ⟨c', hc'⟩ := mem_pairs ha
      cases hc'

/-- An entry of a column list naming each column once: its variables and kind are the column's. -/
theorem entry_unique {cols : List (Column × Nat × Bool)} (hn : (cols.map Prod.fst).Nodup) {col : Column}
    {v v' : Nat} {e e' : Bool} (h : (col, v, e) ∈ cols) (h' : (col, v', e') ∈ cols) : v = v' ∧ e = e' := by
  have := List.inj_on_of_nodup_map hn h h' rfl
  simp only [Prod.mk.injEq, true_and] at this
  exact this

/-! ## The leaf blocks -/

/-- The used blocks' indices are distinct. -/
theorem leafChunks_nodup (trace : Trace) (program : Spec.KeccakVm.Program) (alphas : List E) (beta : E)
    (heap : Array E) : ((c2LeafChunks trace program alphas beta heap).map Prod.fst).Nodup := by
  unfold c2LeafChunks c2Leaves
  rw [List.map_map, List.map_map]
  have h : ((trace.shape.heap.blocks.zipIdx.filter fun (b, _) ↦ b.leaves ≠ .unused).map
      ((Prod.fst ∘ fun (x : Nat × Quot) ↦ match x with | (index, q) => (index, chunks q.count)) ∘
        fun (x : Block × Nat) ↦ match x with
          | (block, index) => (index, c2Leaf trace program alphas beta heap block))) =
      (trace.shape.heap.blocks.zipIdx.filter fun (b, _) ↦ b.leaves ≠ .unused).map Prod.snd :=
    List.map_congr_left fun x _ ↦ by obtain ⟨b, i⟩ := x; rfl
  rw [h]
  refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
  rw [zipIdx_snd]
  exact List.nodup_range'

/-- **`C2`'s columns are named once.** -/
theorem c2Cols_nodup (trace : Trace) (program : Spec.KeccakVm.Program) (z : Array K) (alphas : List E)
    (beta gamma : E) (heap : Array E) : ((c2Cols trace program z alphas beta gamma heap).map Prod.fst).Nodup :=
  c2Columns_nodup _ _ _ (leafChunks_nodup trace program alphas beta heap)

end Pi1.Complete.Core.Assemble

end
