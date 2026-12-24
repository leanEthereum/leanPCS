-- New here: an `E` column placed by the prover, read back at a point (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Place

/-!
# A placed `E` column read back

**`mleLimbs_placeAll`**: an `E` column listed once in `StackLayout.new`'s columns and placed (`placeAll`) from its
novel coefficients `c` reads, at any point (zeros past its end), as the novel basis at the point,
`novelE v c p = Σ_j c_j Π_(bit l of j) p_l` (R2's bridge `Values.mleB_subsetSums` limb by limb, the limbs recombined
by `1, y, y²`). At the digits of `x` it is the column's polynomial at `x` (`AtT.novelE_eval`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Ids Pi1.Complete.Core.Values Pi1.Complete.Core.AtT

/-- **An element is its limbs**: `c0 + y c1 + y² c2`. -/
theorem limbs_recombine (e : E) : ofK e.c0 + (⟨0, 1, 0⟩ : E) * ofK e.c1 + (⟨0, 0, 1⟩ : E) * ofK e.c2 = e := by
  refine E.ext_c ?_ ?_ ?_ <;> simp [E.mul_def]

/-- Limb `l`'s word `j`. -/
theorem limbOf_getD (novel : Array E) (l j : Nat) :
    (limbOf novel l).getD j 0 = if l = 0 then (novel.getD j 0).c0 else if l = 1 then (novel.getD j 0).c1
      else (novel.getD j 0).c2 := by
  rcases l with _ | _ | l <;>
  · simp only [limbOf, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    rcases novel[j]? <;> simp

/-- **An `E` column listed once has a block for each limb**, of the column's variables, inside the stack. -/
theorem find_limb (columns : List (Column × Nat × Bool)) {col : Column} {v : Nat}
    (hone : ∀ v' e, (col, v', e) ∈ columns → v' = v ∧ e = true) (hin : (col, v, true) ∈ columns) {l : Nat}
    (hl : l < 3) : ∃ o, ((StackLayout.new columns).limbs col).find? (·.1 == l) = some (l, v, o) := by
  -- the piece `(col, l, v)` has a block
  have hpiece : (col, l, v) ∈ piecesOf columns := by
    unfold piecesOf
    rw [List.mem_mergeSort]
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨(col, v, true), hin, l, by simpa using hl, rfl⟩
  have hproj := fold_proj (piecesOf columns) ([], 0)
  simp only [List.map_nil, List.nil_append] at hproj
  have hb : ∃ b ∈ (StackLayout.new columns).blocks, (b.1, b.2.1, b.2.2.1) = (col, l, v) := by
    rcases hR : (piecesOf columns).foldl blkStep ([], 0) with ⟨B, total⟩
    rw [hR] at hproj
    rw [stackLayout_new_eq, hR]
    exact List.mem_map.mp (by rw [hproj]; exact hpiece)
  obtain ⟨⟨c, l', v', o⟩, hbm, hbe⟩ := hb
  simp only [Prod.mk.injEq] at hbe
  obtain ⟨rfl, rfl, rfl⟩ := hbe
  have hlimb : (l', v', o) ∈ (StackLayout.new columns).limbs c := by
    simp only [StackLayout.limbs, List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨_, ⟨hbm, rfl⟩, rfl⟩
  rcases hf : ((StackLayout.new columns).limbs c).find? (·.1 == l') with _ | y
  · exfalso
    have := List.find?_eq_none.mp hf _ hlimb
    simp at this
  · have hy := List.mem_of_find?_eq_some hf
    have hyl : y.1 = l' := by simpa using List.find?_some hf
    obtain ⟨e, hey, -⟩ := mem_limbs hy
    have hyv : y.2.1 = v' := (hone _ _ hey).1
    exact ⟨y.2.2, by rw [hf]; obtain ⟨a, b, d⟩ := y; simp only at hyl hyv; rw [hyl, hyv]⟩

/-! ## A point shorter than the block -/

theorem foldE_size (c : Array E) (x : E) : (foldE c x).size = c.size / 2 := Array.size_ofFn

theorem foldl_foldE_size : ∀ (u : List E) (c : Array E) (k : Nat), c.size = 2 ^ (u.length + k) →
    (u.foldl foldE c).size = 2 ^ k
  | [], c, k, h => by simpa using h
  | x :: u, c, k, h => by
    rw [List.foldl_cons]
    refine foldl_foldE_size u _ k ?_
    rw [foldE_size, h, List.length_cons, show u.length + 1 + k = (u.length + k) + 1 by omega, pow_succ,
      Nat.mul_div_cancel _ (by norm_num)]

/-- Folding at zeros keeps the first word. -/
theorem zeros_fold : ∀ (j : Nat) (a : Array E) (k : Nat), a.size = 2 ^ (j + k) →
    ((List.replicate j (0 : E)).foldl foldE a).getD 0 0 = a.getD 0 0
  | 0, _, _, _ => rfl
  | j + 1, a, k, h => by
    have hs : (foldE a 0).size = 2 ^ (j + k) := by
      rw [foldE_size, h, show j + 1 + k = (j + k) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    rw [List.replicate_succ, List.foldl_cons, zeros_fold j (foldE a 0) k hs]
    have hpos : 0 < a.size / 2 := by
      rw [h, show j + 1 + k = (j + k) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
      exact Nat.two_pow_pos _
    simp [foldE, Array.getD_eq_getD_getElem?, hpos]

theorem mleE_pad (c : Array E) (u : List E) (r : Nat) (hc : c.size = 2 ^ r) (hu : u.length ≤ r) :
    mleE c (u ++ List.replicate (r - u.length) 0) = mleE c u := by
  unfold mleE
  rw [List.foldl_append]
  exact zeros_fold _ _ 0 (by rw [foldl_foldE_size u c (r - u.length) (by rw [hc]; congr 1; omega)]; simp)

/-- A point's first `r` coordinates, zeros past its end. -/
def padTo (r : Nat) (w : List E) : List E := (List.range r).map fun l ↦ w.getD l 0

theorem length_padTo (r : Nat) (w : List E) : (padTo r w).length = r := by simp [padTo]

theorem getD_padTo (r : Nat) (w : List E) {l : Nat} (hl : l < r) : (padTo r w).getD l 0 = w.getD l 0 := by
  simp [padTo, List.getD_eq_getElem?_getD, hl]

theorem padTo_eq (r : Nat) (w : List E) :
    padTo r w = w.take r ++ List.replicate (r - (w.take r).length) 0 := by
  apply List.ext_getElem
  · rw [length_padTo, List.length_append, List.length_replicate]; simp
  · intro i h1 _
    rw [length_padTo] at h1
    simp only [padTo, List.getElem_map, List.getElem_range]
    rw [List.getElem_append]
    split_ifs with h
    · rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at h; omega)]; rfl
    · rw [List.getElem_replicate, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp at h; omega)]; rfl

/-- **`mleB` of `2^r` words reads its point's first `r` coordinates, zeros past its end.** -/
theorem mleB_padTo (b : Array K) (r : Nat) (hb : b.size = 2 ^ r) (w : List E) : mleB b w = mleB b (padTo r w) := by
  rw [mleB_eq, mleB_eq, hb, log2Ceil_pow]
  have h1 : (padTo r w).take r = padTo r w := List.take_of_length_le (by rw [length_padTo])
  rw [h1, padTo_eq, mleE_pad _ _ r (by rw [Array.size_map, hb]) (by simp)]

theorem novelAt_congr (r : Nat) (d : Array K) {p q : List E} (h : ∀ l < r, p.getD l 0 = q.getD l 0) :
    novelAt r d p = novelAt r d q := by
  unfold novelAt
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.prod_congr rfl fun l hl ↦ ?_)
  rw [h l (Finset.mem_range.mp hl)]

/-! ## A placed column read back -/

/-- **A placed limb read back**: `mleB` of its block is the novel basis of its coefficients. -/
theorem limbValue_placeAll (columns : List (Column × Nat × Bool)) (P : List (Column × Array E)) (words : Array K)
    (hP : (P.map Prod.fst).Nodup) {col : Column} {novel : Array E} (hmem : (col, novel) ∈ P) {v : Nat}
    (hone : ∀ v' e, (col, v', e) ∈ columns → v' = v ∧ e = true) (hin : (col, v, true) ∈ columns)
    (hsize : words.size = 2 ^ (StackLayout.new columns).vars) (p : List E) {l : Nat} (hl : l < 3) :
    limbValue (StackLayout.new columns) (placeAll (StackLayout.new columns) P words) col p l =
      novelAt v (Array.ofFn (n := 2 ^ v) fun k ↦ (limbOf novel l).getD k.val 0) p := by
  obtain ⟨o, hf⟩ := find_limb columns hone hin hl
  have hx := List.mem_of_find?_eq_some hf
  have hinside : o + 2 ^ v ≤ words.size := by
    rw [hsize]; exact blocks_inside columns _ (mem_blocks_of_limbs hx)
  unfold limbValue
  rw [hf]
  simp only
  rw [placeAll_extract columns P words hP hmem hl hf hinside]
  have hsz : (limbWords v (limbOf novel l)).size = 2 ^ v := by
    unfold limbWords
    rw [Pi1.Stack.subsetSums_eq, Pi1.Stack.foldl_ssStage_size, Array.size_ofFn]
  rw [mleB_padTo _ v hsz p]
  rw [show limbWords v (limbOf novel l) = Spec.Pi1.subsetSums v
    (Array.ofFn (n := 2 ^ v) fun k ↦ (limbOf novel l).getD k.val 0) from rfl,
    mleB_subsetSums v _ Array.size_ofFn _ (by rw [length_padTo])]
  exact novelAt_congr v _ fun l hl ↦ getD_padTo v p hl

/-- **A placed `E` column read back**: at a point of at least its variables, the novel basis of its coefficients. -/
theorem mleLimbs_placeAll (columns : List (Column × Nat × Bool)) (P : List (Column × Array E)) (words : Array K)
    (hP : (P.map Prod.fst).Nodup) {col : Column} {novel : Array E} (hmem : (col, novel) ∈ P) {v : Nat}
    (hone : ∀ v' e, (col, v', e) ∈ columns → v' = v ∧ e = true) (hin : (col, v, true) ∈ columns)
    (hsize : words.size = 2 ^ (StackLayout.new columns).vars) (p : List E) :
    mleLimbs (StackLayout.new columns) (placeAll (StackLayout.new columns) P words) col p =
      novelE v (fun j ↦ novel.getD j 0) p := by
  rw [mleLimbs_eq, limbValue_placeAll columns P words hP hmem hone hin hsize p (by norm_num : 0 < 3),
    limbValue_placeAll columns P words hP hmem hone hin hsize p (by norm_num : 1 < 3),
    limbValue_placeAll columns P words hP hmem hone hin hsize p (by norm_num : 2 < 3)]
  unfold novelAt novelE
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  have hg : ∀ l, (Array.ofFn (n := 2 ^ v) fun k ↦ (limbOf novel l).getD k.val 0).getD j 0 =
      (limbOf novel l).getD j 0 := fun l ↦ by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]; simp [hj']
  rw [hg, hg, hg, limbOf_getD, limbOf_getD, limbOf_getD]
  simp only [one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  conv_rhs => rw [← limbs_recombine (novel.getD j 0)]
  ring

/-- **A placed `E` column at the digits of `x`**: its polynomial at `x`. -/
theorem mleLimbs_placeAll_eval (columns : List (Column × Nat × Bool)) (P : List (Column × Array E))
    (words : Array K) (hP : (P.map Prod.fst).Nodup) {col : Column} {novel : Array E} (hmem : (col, novel) ∈ P)
    {v : Nat} (hone : ∀ v' e, (col, v', e) ∈ columns → v' = v ∧ e = true) (hin : (col, v, true) ∈ columns)
    (hsize : words.size = 2 ^ (StackLayout.new columns).vars) (p : List E) (x : E)
    (hx : ∀ l < v, p.getD l 0 = QuotientSecurity.sq^[l] x) :
    mleLimbs (StackLayout.new columns) (placeAll (StackLayout.new columns) P words) col p =
      (Membership.Completeness.Novel.nov 0 v fun j ↦ novel.getD j 0).eval x := by
  rw [mleLimbs_placeAll columns P words hP hmem hone hin hsize p, novelE_eval v _ hx]

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.mleLimbs_placeAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.mleLimbs_placeAll

/-- info: 'Pi1.Complete.Core.Assemble.mleLimbs_placeAll_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.mleLimbs_placeAll_eval
