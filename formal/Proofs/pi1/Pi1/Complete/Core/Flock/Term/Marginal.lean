-- New here: the lincheck's column marginal, entry by entry.
module

public import Pi1.Complete.Core.Flock.Term.Defs
public import Pi1.Complete.Core.Flock.Term.ZFold

/-!
# The column marginal, entry by entry

`marginalN N α e` (`columnMarginal` on `N` positions): entry `c < N` is
`Σ_s e_s (#A_s(c) + α #B_s(c)) + α² e_c + α³ [c = constantColumn]` (`marginalN_getD`), `#A_s(c)` the times `c` occurs
in row `s`'s left form (its columns, and the constant column if it adds it: `rowA`), in `E`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.FlockProver Spec.Pi1.Keccak Finset

/-- How often `c` occurs in `L`, in `E`. -/
def colCount (L : List ℕ) (c : ℕ) : E := (L.map fun col ↦ if col = c then (1 : E) else 0).sum

/-- Row `s`'s left form as a list: its columns, then the constant column if it adds it. -/
def rowA (s : ℕ) : List ℕ := (FlockBlock.rowForm s).1.columns ++ if (FlockBlock.rowForm s).1.one then [constantColumn] else []

/-- Row `s`'s right form as a list. -/
def rowB (s : ℕ) : List ℕ := (FlockBlock.rowForm s).2.columns ++ if (FlockBlock.rowForm s).2.one then [constantColumn] else []

theorem colCount_append (L M : List ℕ) (c : ℕ) : colCount (L ++ M) c = colCount L c + colCount M c := by
  simp [colCount]

/-- **A fold's entries**, each step adding `g i` to every entry. -/
theorem foldl_entries {ι : Type} (f : Array E → ι → Array E) (g : ι → ℕ → E)
    (hsz : ∀ b i, (f b i).size = b.size) (hg : ∀ b i c, c < b.size → (f b i).getD c 0 = b.getD c 0 + g i c) :
    ∀ (l : List ι) (init : Array E), (l.foldl f init).size = init.size ∧
      ∀ c < init.size, (l.foldl f init).getD c 0 = init.getD c 0 + (l.map (g · c)).sum
  | [], init => by simp
  | i :: l, init => by
    obtain ⟨h1, h2⟩ := foldl_entries f g hsz hg l (f init i)
    refine ⟨by rw [List.foldl_cons, h1, hsz], fun c hc ↦ ?_⟩
    rw [List.foldl_cons, h2 c (by rw [hsz]; exact hc), hg init i c hc, List.map_cons, List.sum_cons]
    ring

/-- Adding `w` at entry `j` adds `w` to entry `c` exactly when `j = c`. -/
theorem getD_modify_add (b : Array E) (j c : ℕ) (w : E) (hc : c < b.size) :
    (b.modify j (· + w)).getD c 0 = b.getD c 0 + if j = c then w else 0 := by
  rw [modify_getD b j c _ hc]
  split_ifs <;> simp

theorem size_foldl_modify (L : List ℕ) (w : E) (b : Array E) :
    (L.foldl (fun b col ↦ b.modify col (· + w)) b).size = b.size :=
  (foldl_entries (fun b col ↦ b.modify col (· + w)) (fun col c ↦ if col = c then w else 0)
    (fun _ _ ↦ Array.size_modify) (fun b col c hc ↦ getD_modify_add b col c w hc) L b).1

theorem getD_foldl_modify (L : List ℕ) (w : E) (b : Array E) (c : ℕ) (hc : c < b.size) :
    (L.foldl (fun b col ↦ b.modify col (· + w)) b).getD c 0 = b.getD c 0 + w * colCount L c := by
  rw [(foldl_entries (fun b col ↦ b.modify col (· + w)) (fun col c ↦ if col = c then w else 0)
    (fun _ _ ↦ Array.size_modify) (fun b col c hc ↦ getD_modify_add b col c w hc) L b).2 c hc]
  congr 1
  unfold colCount
  rw [← List.sum_map_mul_left]
  exact congrArg _ (List.map_congr_left fun col _ ↦ by split_ifs <;> simp)

theorem sum_list_range (N : ℕ) (f : ℕ → E) : ((List.range N).map f).sum = ∑ i ∈ range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- `rowStep` keeps the size. -/
theorem rowStep_size (alpha : E) (e b : Array E) (a : ℕ) : (rowStep alpha e b a).size = b.size := by
  unfold rowStep
  split_ifs <;> simp [size_foldl_modify, Array.size_modify]

/-- **One row's step**: entry `c` gains `e_a (#A_a(c) + α #B_a(c))`. -/
theorem rowStep_getD (alpha : E) (e b : Array E) (a c : ℕ) (hc : c < b.size) :
    (rowStep alpha e b a).getD c 0 = b.getD c 0 + (e[a]! * colCount (rowA a) c + alpha * e[a]! * colCount (rowB a) c) := by
  unfold rowStep rowA rowB
  have e1 : colCount [constantColumn] c = if constantColumn = c then 1 else 0 := by simp [colCount]
  have e0 : colCount [] c = 0 := by simp [colCount]
  rcases hA : (FlockBlock.rowForm a).1.one <;> rcases hB : (FlockBlock.rowForm a).2.one <;>
  simp only [Bool.false_eq_true, ↓reduceIte] <;>
  simp (disch := first | exact hc | (simp only [size_foldl_modify, Array.size_modify]; exact hc)) only
    [getD_modify_add, getD_foldl_modify, colCount_append, e1, e0] <;>
  by_cases hk : constantColumn = c <;> simp only [hk, ↓reduceIte, add_zero, mul_one, mul_zero] <;> ring

/-- **The column marginal's entries.** -/
theorem marginalN_getD (N : ℕ) (alpha : E) (e : Array E) (c : ℕ) (hc : c < N) :
    (marginalN N alpha e).getD c 0 =
      ∑ s ∈ range N, (e[s]! * colCount (rowA s) c + alpha * e[s]! * colCount (rowB s) c) +
        alpha * alpha * e[c]! + if constantColumn = c then alpha * alpha * alpha else 0 := by
  obtain ⟨r1, r2⟩ := foldl_entries (rowStep alpha e) (fun a c ↦ e[a]! * colCount (rowA a) c +
    alpha * e[a]! * colCount (rowB a) c) (rowStep_size alpha e) (rowStep_getD alpha e) (List.range N)
    (Array.replicate N 0)
  set R := (List.range N).foldl (rowStep alpha e) (Array.replicate N 0) with hR
  obtain ⟨a1, a2⟩ := foldl_entries (fun b a ↦ b.modify a fun x ↦ x + alpha * alpha * e[a]!)
    (fun a c ↦ if a = c then alpha * alpha * e[a]! else 0) (fun _ _ ↦ Array.size_modify)
    (fun b a c hc ↦ getD_modify_add b a c _ hc) (List.range N) R
  have hRs : R.size = N := by rw [r1]; simp
  rw [marginalN_eq_fold, ← hR, getD_modify_add _ _ _ _ (by rw [a1, hRs]; exact hc), a2 c (by rw [hRs]; exact hc),
    r2 c (by simp [hc])]
  have h0 : (Array.replicate N (0 : E)).getD c 0 = 0 := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  rw [h0, sum_list_range, sum_list_range, Finset.sum_ite_eq' (range N) c, ite_eq_left (Finset.mem_range.mpr hc)]
  ring

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.marginalN_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.marginalN_getD
