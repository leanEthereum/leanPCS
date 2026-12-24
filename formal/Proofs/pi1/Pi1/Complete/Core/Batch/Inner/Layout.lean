-- New here: every column of a stack laid out by `StackLayout.new` has aligned blocks (`ColBlocks`).
module

public import Pi1.Complete.Core.Batch.Inner.Term
public import Pi1.Ids.Limbs

/-!
# The stacks' columns are aligned blocks

**`colBlocks_new`**: a column listed once in `StackLayout.new`'s columns has one block (or three, limbs `0, 1, 2`,
for an `E` column) of its variables, each aligned to its size and inside the stack (`ColBlocks`): the pieces are
sorted by size, largest first, stably (`List.sublist_mergeSort`), and laid out one after the other
(`Pi1.Ids.fold_aligned`, `fold_inside`, `fold_proj`), as π1s3's `qfBlock` argues for `q_flock`.
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 UniSound UniStatement Finset Pi1.Sound.Code Pi1.Ids

/-- A column's pieces: its limbs, each with its variables. -/
def piecesOne (x : Column × ℕ × Bool) : List (Column × ℕ × ℕ) :=
  (List.range (if x.2.2 then 3 else 1)).map fun limb ↦ (x.1, limb, x.2.1)

theorem filter_flatMap_pieces (col : Column) : ∀ columns : List (Column × ℕ × Bool),
    (columns.flatMap piecesOne).filter (fun x ↦ x.1 == col) =
      (columns.filter fun x ↦ x.1 == col).flatMap piecesOne
  | [] => rfl
  | x :: columns => by
    rw [List.flatMap_cons, List.filter_append, filter_flatMap_pieces col columns, List.filter_cons]
    by_cases h : x.1 = col
    · have : (piecesOne x).filter (fun x ↦ x.1 == col) = piecesOne x :=
        List.filter_eq_self.mpr fun y hy ↦ by
          obtain ⟨l, -, rfl⟩ := List.mem_map.mp hy
          simp [h]
      simp [h, this]
    · have : (piecesOne x).filter (fun x ↦ x.1 == col) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by
          obtain ⟨l, -, rfl⟩ := List.mem_map.mp hy
          simp [h]
      simp [h, this]

/-- **A column listed once keeps its pieces in order** through `piecesOf`'s sort: its pieces there are its own. -/
theorem piecesOf_filter_one (columns : List (Column × ℕ × Bool)) (col : Column) (v : ℕ) (ev : Bool)
    (hone : columns.filter (fun x ↦ x.1 == col) = [(col, v, ev)]) :
    (piecesOf columns).filter (fun x ↦ x.1 == col) = piecesOne (col, v, ev) := by
  set c := piecesOne (col, v, ev)
  set p : Column × ℕ × ℕ → Bool := fun x ↦ x.1 == col
  have hraw : (columns.flatMap piecesOne).filter p = c := by
    rw [filter_flatMap_pieces col columns, hone]; simp [c]
  have hle_trans : ∀ a b d : Column × ℕ × ℕ, decide (a.2.2 ≥ b.2.2) = true → decide (b.2.2 ≥ d.2.2) = true →
      decide (a.2.2 ≥ d.2.2) = true := fun a b d h1 h2 ↦ by simp only [decide_eq_true_eq] at *; omega
  have hle_total : ∀ a b : Column × ℕ × ℕ, (decide (a.2.2 ≥ b.2.2) || decide (b.2.2 ≥ a.2.2)) = true :=
    fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have hpiecesEq : piecesOf columns = (columns.flatMap piecesOne).mergeSort fun a b ↦ a.2.2 ≥ b.2.2 := rfl
  have hcpair : c.Pairwise fun a b ↦ decide (a.2.2 ≥ b.2.2) = true := by
    refine List.Pairwise.imp_of_mem (R := fun _ _ ↦ True) (fun ha hb _ ↦ ?_) (List.pairwise_of_forall (by simp))
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hb
    simp
  have hcsub : List.Sublist c (piecesOf columns) := by
    rw [hpiecesEq]
    exact List.sublist_mergeSort hle_trans hle_total hcpair (by rw [← hraw]; exact List.filter_sublist)
  have hperm : ((piecesOf columns).filter p).Perm c := by
    rw [← hraw, hpiecesEq]
    exact (List.mergeSort_perm _ _).filter p
  have hcp : c.filter p = c := by rw [← hraw, List.filter_filter]; simp
  have hsub : List.Sublist c ((piecesOf columns).filter p) := by rw [← hcp]; exact hcsub.filter p
  exact (hsub.eq_of_length hperm.length_eq.symm).symm

/-- **A column listed once in `StackLayout.new` has aligned blocks.** -/
theorem colBlocks_new (columns : List (Column × ℕ × Bool)) (col : Column) (v : ℕ) (ev : Bool)
    (hone : columns.filter (fun x ↦ x.1 == col) = [(col, v, ev)]) : ColBlocks (StackLayout.new columns) col := by
  set c := piecesOne (col, v, ev)
  have hF : (piecesOf columns).filter (fun x ↦ x.1 == col) = c := piecesOf_filter_one columns col v ev hone
  have hsort := Pi1.Ids.piecesOf_sorted columns
  rcases hR : (piecesOf columns).foldl blkStep ([], 0) with ⟨B, total⟩
  have hproj := fold_proj (piecesOf columns) ([], 0)
  rw [hR] at hproj
  simp only [List.map_nil, List.nil_append] at hproj
  have hBf : (B.filter fun x ↦ x.1 == col).map (fun b ↦ (b.1, b.2.1, b.2.2.1)) = c := by
    rw [← hF, ← hproj, List.filter_map]
    rfl
  have hnew : (StackLayout.new columns).blocks = B ∧
      (StackLayout.new columns).vars = max (Spec.Pi1.log2Ceil (max total 2)) minVariables := by
    rw [stackLayout_new_eq, hR]
    exact ⟨rfl, rfl⟩
  have hlimbs : (StackLayout.new columns).limbs col =
      (B.filter fun x ↦ x.1 == col).map fun b ↦ (b.2.1, b.2.2.1, b.2.2.2) := by
    show ((StackLayout.new columns).blocks.filter fun x ↦ x.1 == col).map _ = _
    rw [hnew.1]
  -- every block of the column: its variables `v`, aligned, inside
  have hmemB : ∀ x ∈ (StackLayout.new columns).limbs col, ∃ b ∈ B, b.1 = col ∧ b.2.2.1 = v ∧ x = (b.2.1, v, b.2.2.2) := by
    intro x hx
    rw [hlimbs] at hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    have hbF := List.mem_filter.mp hb
    have hbc : (b.1, b.2.1, b.2.2.1) ∈ c := by rw [← hBf]; exact List.mem_map_of_mem hb
    obtain ⟨l, -, hl⟩ := List.mem_map.mp hbc
    simp only [Prod.mk.injEq] at hl
    refine ⟨b, hbF.1, by simpa using hbF.2, hl.2.2.symm, by rw [← hl.2.2]⟩
  have hlv : lv (StackLayout.new columns) col = v := by
    unfold lv
    cases h : (StackLayout.new columns).limbs col with
    | nil =>
      exfalso
      rw [hlimbs] at h
      have : c = [] := by rw [← hBf, List.map_eq_nil_iff.mpr (List.map_eq_nil_iff.mp h)]
      simp [c, piecesOne] at this
      cases ev <;> simp at this
    | cons x l =>
      obtain ⟨b, -, -, -, rfl⟩ := hmemB x (by rw [h]; exact List.mem_cons_self)
      rfl
  refine ⟨?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · -- the shape
    rw [hlv, hlimbs]
    cases ev
    · obtain ⟨o, ho⟩ : ∃ o, B.filter (fun x ↦ x.1 == col) = [(col, 0, v, o)] := by
        simpa [c, piecesOne] using hBf
      exact Or.inl ⟨o, by rw [ho]; rfl⟩
    · have h3 : (B.filter fun x ↦ x.1 == col).map (fun b ↦ (b.1, b.2.1, b.2.2.1)) =
          [(col, 0, v), (col, 1, v), (col, 2, v)] := hBf
      rcases hf : B.filter (fun x ↦ x.1 == col) with _ | ⟨⟨a0, l0, v0, o0⟩, _ | ⟨⟨a1, l1, v1, o1⟩,
          _ | ⟨⟨a2, l2, v2, o2⟩, rest⟩⟩⟩ <;> rw [hf] at h3 <;>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at h3
      obtain ⟨⟨-, rfl, rfl⟩, ⟨-, rfl, rfl⟩, ⟨-, rfl, rfl⟩, h4⟩ := h3
      rw [List.map_eq_nil_iff] at h4
      subst h4
      exact Or.inr ⟨o0, o1, o2, by rw [hf]; rfl⟩
  · obtain ⟨b, hbB, -, hbv, rfl⟩ := hmemB x hx
    rw [hlv]
    have h := fold_aligned (piecesOf columns) ([], 0) hsort (by simp) b (by rw [hR]; exact hbB)
    rcases h with h | h
    · simp at h
    · rw [hbv] at h; exact Nat.mod_eq_zero_of_dvd h
  · obtain ⟨b, hbB, -, hbv, rfl⟩ := hmemB x hx
    rw [hlv, hnew.2]
    have h := fold_inside (piecesOf columns) ([], 0) (by simp) b (by rw [hR]; exact hbB)
    rw [hR, hbv] at h
    have h2 := le_two_pow_log2Ceil (max total 2) (le_max_right _ _)
    have h3 : 2 ^ Spec.Pi1.log2Ceil (max total 2) ≤ 2 ^ max (Spec.Pi1.log2Ceil (max total 2)) minVariables :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h4 : total ≤ max total 2 := le_max_left _ _
    exact h.trans (h4.trans (h2.trans h3))

end Pi1.Complete

end

/-- info: 'Pi1.Complete.colBlocks_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.colBlocks_new
