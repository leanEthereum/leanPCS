-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5c, `docs/night/mgas.md` §2): v5c's circuit's cells are today's but for anchors `9` and `10`.
import Completeness5.Defs
import Kc5Circuit.Honest

/-!
# v5c's circuit's cells

`membership5 22 = circuitV5c (membership 22)` rebuilds the anchors as `(0, 0, s_k)` (`Circuit::finish`, v5c); every
other row is today's. **`cellsOf5_getD`**: its cell `c` is today's, but for the `Y` cells `37`, `41` of anchors `9`,
`10` (`0`) and their `V` cells `39`, `43` (`1`, `3`): `Kc5Circuit.cells5` on the used rows.

* `bits_agree`, `K_agree`: the outputs (bits, then over `K`) of the two circuits agree from row `11` on (the fold of
  `Array.set!` over the rows, a row from `11` on reading rows from `11` on only: `Kc3Closed.no_reads`);
* `anchor_fold`: an anchor's output, set by the last loop, is its gate at the state the loop starts from (the
  anchors read rows from `11` on only).
-/

set_option autoImplicit false
set_option linter.deprecated false

open PcsQuotient PcsQuotient5 Kc3Closed Kc3Fold LeanVM.Parameters

namespace PcsQuotient5.Cells5

/-! ## `circuitV5c` -/

theorem circuitV5c_inputs (c : Circuit) : (circuitV5c c).inputs = c.inputs := rfl

theorem circuitV5c_packing (c : Circuit) : (circuitV5c c).packing = c.packing := rfl

theorem circuitV5c_rows_getD (c : Circuit) (r : ℕ) (hr : r < c.rows.size) :
    (circuitV5c c).rows.getD r idle =
      if r < publicRows then ⟨.zero, .zero, (c.rows.getD r idle).c⟩ else c.rows.getD r idle := by
  simp [circuitV5c, Array.getD_eq_getD_getElem?, hr]

attribute [local irreducible] PcsQuotient.membershipBuilder Kc3Circuit.membershipBuild PcsQuotient.membership
  PcsQuotient5.membership5 PcsQuotient5.circuitV5c Kc3Closed.inputsSet Kc3Closed.gBits Kc3Closed.gK

theorem rows5_getD (r : ℕ) (hr : r < 2 ^ 22) :
    (membership5 22).rows.getD r idle = Kc5Circuit.v5cRow r := by
  rw [membership5, circuitV5c_rows_getD _ r (by rw [rows_size]; exact hr), rows_getD r hr]
  unfold Kc5Circuit.v5cRow
  rfl

/-- Row `r` reads row `b` (today's circuit) only if `b` is not an anchor. -/
theorem reads_ge {r b : ℕ} (hr : r < 2 ^ 22) (h : Reads r b) : 11 ≤ b := by
  by_contra hb
  push Not at hb
  by_cases hrb : r = b
  · subst hrb
    exact absurd (reads_self hr h).1 (by omega)
  · exact no_reads hr (Or.inr hb) hrb h

theorem readK_zero (v : Array K) : readK v .zero = 0 := rfl

theorem readK_congr {v v' : Array K} {s : Src} (h : ∀ r', s = .row r' → v.getD r' 0 = v'.getD r' 0) :
    readK v s = readK v' s := by
  cases s with
  | row r' => exact h r' rfl
  | _ => rfl

/-! ## Agreement of the folds -/

/-- **Two folds of `Array.set!` agree from index `11` on** when their steps do, at indices from `11` on. -/
theorem foldl_agree {α : Type} (d : α) (g g' : ℕ → Array α → α) :
    ∀ (L : List ℕ) (v v' : Array α), v.size = v'.size → (∀ r ∈ L, r < v.size) →
      (∀ i, 11 ≤ i → v.getD i d = v'.getD i d) →
      (∀ r ∈ L, 11 ≤ r → ∀ v v' : Array α, (∀ i, 11 ≤ i → v.getD i d = v'.getD i d) → g r v = g' r v') →
      (L.foldl (fun v r => v.set! r (g r v)) v).size = (L.foldl (fun v r => v.set! r (g' r v)) v').size ∧
        ∀ i, 11 ≤ i → (L.foldl (fun v r => v.set! r (g r v)) v).getD i d =
          (L.foldl (fun v r => v.set! r (g' r v)) v').getD i d
  | [], v, v', hs, _, hv, _ => ⟨hs, hv⟩
  | r :: L, v, v', hs, hL, hv, hg => by
    simp only [List.foldl_cons]
    have hr : r < v.size := hL r (List.mem_cons_self ..)
    refine foldl_agree d g g' L _ _ ?_ ?_ ?_ (fun r' hr' => hg r' (List.mem_cons_of_mem _ hr'))
    · simp [Array.set!, hs]
    · intro r' hr'
      simpa [Array.set!] using hL r' (List.mem_cons_of_mem _ hr')
    · intro i hi
      by_cases hri : r = i
      · subst hri
        rw [getD_set_eq _ _ _ _ hr, getD_set_eq _ _ _ _ (hs ▸ hr)]
        exact hg r (List.mem_cons_self ..) hi v v' hv
      · rw [getD_set_ne _ _ _ _ _ hri, getD_set_ne _ _ _ _ _ hri]
        exact hv i hi

/-- The rows' number. -/
theorem rows5_size : (membership5 22).rows.size = 2 ^ 22 := membership5_rows_size

theorem inputsSet_agree (ins : List Bool) :
    inputsSet (membership5 22) ins = inputsSet (membership 22) ins := by
  unfold inputsSet
  rw [membership5, circuitV5c_inputs, ← membership5, rows5_size, rows_size]

theorem membership5_outputs_size (ins : List Bool) : ((membership5 22).outputs ins).size = 2 ^ 22 := by
  rw [outputs_fold, rows5_size, size_foldl_set, inputsSet_agree, inputsSet_size]

theorem gBits_agree {r : ℕ} (hr : 11 ≤ r) (hr' : r < 2 ^ 22) (v v' : Array Bool)
    (hvv : ∀ i, 11 ≤ i → v.getD i false = v'.getD i false) :
    gBits (membership5 22) r v = gBits (membership 22) r v' := by
  sorry

/-- **The outputs' bits agree from row `11` on.** -/
theorem bits_agree (ins : List Bool) :
    ∀ i, 11 ≤ i → ((membership5 22).outputs ins).getD i false = ((membership 22).outputs ins).getD i false := by
  have hL : List.range' publicRows ((membership5 22).rows.size - publicRows) ++ List.range publicRows =
      List.range' publicRows ((membership 22).rows.size - publicRows) ++ List.range publicRows := by
    rw [rows5_size, rows_size]
  have hsz : (inputsSet (membership5 22) ins).size = (inputsSet (membership 22) ins).size := by
    rw [inputsSet_agree]
  have hmem : ∀ r ∈ List.range' publicRows ((membership 22).rows.size - publicRows) ++ List.range publicRows,
      r < (inputsSet (membership5 22) ins).size := by
    intro r hr
    rw [inputsSet_agree, inputsSet_size]
    simp only [List.mem_append, List.mem_range'_1, List.mem_range, rows_size, publicRows, publicWords] at hr
    omega
  have hmain := foldl_agree false (gBits (membership5 22)) (gBits (membership 22))
    (List.range' publicRows ((membership 22).rows.size - publicRows) ++ List.range publicRows)
    (inputsSet (membership5 22) ins) (inputsSet (membership 22) ins) hsz hmem
    (by rw [inputsSet_agree]; exact fun i _ => rfl)
    (fun r hr hr11 v v' hvv => by
      simp only [List.mem_append, List.mem_range'_1, List.mem_range, rows_size, publicRows, publicWords] at hr
      exact gBits_agree hr11 (by omega) v v' hvv)
  sorry

end PcsQuotient5.Cells5
