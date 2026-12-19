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

open PcsQuotient PcsQuotient5 Kc3Closed Kc3Fold LeanVM.Parameters

namespace PcsQuotient5.Cells5

/-! ## `circuitV5c` -/

theorem circuitV5c_inputs (c : Circuit) : (circuitV5c c).inputs = c.inputs := rfl

theorem circuitV5c_packing (c : Circuit) : (circuitV5c c).packing = c.packing := rfl

theorem circuitV5c_rows_getD (c : Circuit) (r : ℕ) (hr : r < c.rows.size) :
    (circuitV5c c).rows.getD r idle =
      if r < publicRows then ⟨.zero, .zero, (c.rows.getD r idle).c⟩ else c.rows.getD r idle := by
  simp [circuitV5c, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hr]

attribute [local irreducible] PcsQuotient.membershipBuilder Kc3Circuit.membershipBuild PcsQuotient.membership
  PcsQuotient5.membership5 PcsQuotient5.circuitV5c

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

/-- **The outputs' bits agree from row `11` on.** -/
theorem bits_agree (ins : List Bool) :
    ∀ i, 11 ≤ i → ((membership5 22).outputs ins).getD i false = ((membership 22).outputs ins).getD i false := by
  have hL : List.range' publicRows ((membership5 22).rows.size - publicRows) ++ List.range publicRows =
      List.range' publicRows ((membership 22).rows.size - publicRows) ++ List.range publicRows := by
    rw [rows5_size, rows_size]
  rw [outputs_fold, outputs_fold, hL]
  refine (foldl_agree false (gBits (membership5 22)) (gBits (membership 22)) _ _ _ (by rw [inputsSet_agree]) ?_
    (by rw [inputsSet_agree]; exact fun i hi => rfl) ?_).2
  · intro r hr
    rw [inputsSet_size, ← rows_size] at *
    simp only [List.mem_append, List.mem_range'_1, List.mem_range, publicRows, publicWords] at hr
    rw [inputsSet_agree, inputsSet_size]
    omega
  · intro r hr hr11 v v' hvv
    simp only [List.mem_append, List.mem_range'_1, List.mem_range] at hr
    have hr' : r < 2 ^ 22 := by
      rw [rows_size] at hr
      simp only [publicRows, publicWords] at hr
      omega
    unfold gBits
    have e : (membership5 22).rows.getD r idle = (membership 22).rows.getD r idle := by
      rw [rows5_getD r hr', rows_getD r hr']
      unfold Kc5Circuit.v5cRow
      rw [if_neg (by omega)]
    rw [e, readSrc_congr (v := v') (v' := v), readSrc_congr (v := v') (v' := v),
      readSrc_congr (v := v') (v' := v)]
    · intro b hb
      exact (hvv b (reads_ge hr' (Or.inr (Or.inr hb)))).symm
    · intro b hb
      exact (hvv b (reads_ge hr' (Or.inr (Or.inl hb)))).symm
    · intro b hb
      exact (hvv b (reads_ge hr' (Or.inl hb))).symm


/-! ## The outputs over `K` -/

/-- The state the anchors' loop starts from: the bits over `K`, the packing rows set. -/
noncomputable def stateP (c : Circuit) (ins : List Bool) : Array K :=
  (List.range' c.packing.1 c.packing.2).foldl (fun v r => v.set! r (gK c r v))
    ((c.outputs ins).map fun b => if b then (1 : K) else 0)

theorem packing_range {r : ℕ} (hr : r ∈ List.range' (membership 22).packing.1 (membership 22).packing.2) :
    11 ≤ r ∧ r < 2 ^ 22 := by
  rw [packing_eq] at hr
  simp only [List.mem_range'_1] at hr
  have h1 := S_ge
  have h2 := Kc3Closed.size_lt_random
  omega

theorem gK_agree {r : ℕ} (hr : 11 ≤ r) (hr' : r < 2 ^ 22) (v v' : Array K)
    (hvv : ∀ i, 11 ≤ i → v.getD i 0 = v'.getD i 0) : gK (membership5 22) r v' = gK (membership 22) r v := by
  unfold gK
  have e : (membership5 22).rows.getD r idle = (membership 22).rows.getD r idle := by
    rw [rows5_getD r hr', rows_getD r hr']
    unfold Kc5Circuit.v5cRow
    rw [if_neg (by omega)]
  rw [e, readK_congr (v := v') (v' := v), readK_congr (v := v') (v' := v), readK_congr (v := v') (v' := v)]
  · intro b hb
    exact (hvv b (reads_ge hr' (Or.inr (Or.inr hb)))).symm
  · intro b hb
    exact (hvv b (reads_ge hr' (Or.inr (Or.inl hb)))).symm
  · intro b hb
    exact (hvv b (reads_ge hr' (Or.inl hb))).symm

theorem initK_agree (ins : List Bool) :
    (((membership5 22).outputs ins).map fun b => if b then (1 : K) else 0).size =
        (((membership 22).outputs ins).map fun b => if b then (1 : K) else 0).size ∧
      ∀ i, 11 ≤ i → (((membership5 22).outputs ins).map fun b => if b then (1 : K) else 0).getD i 0 =
        (((membership 22).outputs ins).map fun b => if b then (1 : K) else 0).getD i 0 := by
  refine ⟨by rw [Array.size_map, Array.size_map, membership5_outputs_size, (bits_facts ins).2.2], fun i hi => ?_⟩
  rw [getD_map_bK, getD_map_bK, bits_agree ins i hi]

/-- **The packing rows set, the two circuits agree from row `11` on.** -/
theorem stateP_agree (ins : List Bool) :
    (stateP (membership5 22) ins).size = (stateP (membership 22) ins).size ∧
      ∀ i, 11 ≤ i → (stateP (membership5 22) ins).getD i 0 = (stateP (membership 22) ins).getD i 0 := by
  have hp : (membership5 22).packing = (membership 22).packing := by
    rw [membership5, circuitV5c_packing]
  have hsz : ((((membership 22).outputs ins).map fun b => if b then (1 : K) else 0)).size = 2 ^ 22 := by
    rw [Array.size_map, (bits_facts ins).2.2]
  unfold stateP
  rw [hp]
  refine foldl_agree 0 (gK (membership5 22)) (gK (membership 22)) _ _ _ (initK_agree ins).1 ?_ (initK_agree ins).2 ?_
  · intro r hr
    rw [Array.size_map, membership5_outputs_size]
    exact (packing_range hr).2
  · intro r hr hr11 v v' hvv
    exact gK_agree hr11 (packing_range hr).2 v' v (fun i hi => (hvv i hi).symm)


/-- **An anchor's output** is its gate at the state the anchors' loop starts from, when no anchor reads an
anchor (a step reads indices from `11` on only). -/
theorem anchor_fold {g : ℕ → Array K → K}
    (hread : ∀ r < 11, ∀ v v' : Array K, (∀ i, 11 ≤ i → v.getD i 0 = v'.getD i 0) → g r v = g r v') :
    ∀ (L : List ℕ) (s : Array K), (∀ r ∈ L, r < 11 ∧ r < s.size) → L.Nodup →
      ∀ r ∈ L, (L.foldl (fun v r => v.set! r (g r v)) s).getD r 0 = g r s
  | [], _, _, _, r, hr => absurd hr (List.not_mem_nil)
  | a :: L, s, hs, hnd, r, hr => by
    rw [List.nodup_cons] at hnd
    have ha := hs a (List.mem_cons_self ..)
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hr with rfl | hrL
    · rw [foldl_set_out g 0 L _ r hnd.1, getD_set_eq _ _ _ _ ha.2]
    · rw [anchor_fold hread L (s.set! a (g a s)) (fun r' hr' => ⟨(hs r' (List.mem_cons_of_mem _ hr')).1, by
          simpa [Array.set!] using (hs r' (List.mem_cons_of_mem _ hr')).2⟩) hnd.2 r hrL]
      refine hread r (hs r (List.mem_cons_of_mem _ hrL)).1 _ _ fun i hi => ?_
      exact getD_set_ne _ _ _ _ _ (by have := ha.1; omega)

/-- The anchors' loop, for either circuit: `V_r = gK r (stateP)` for `r < 11`, when the anchors read rows from `11` on
only. -/
theorem V_anchor (c : Circuit) (ins : List Bool)
    (hread : ∀ r < 11, ∀ v v' : Array K, (∀ i, 11 ≤ i → v.getD i 0 = v'.getD i 0) → gK c r v = gK c r v')
    (hsz : (stateP c ins).size = 2 ^ 22) {r : ℕ} (hr : r < 11) :
    (c.outputsK ins).getD r 0 = gK c r (stateP c ins) := by
  rw [outputsK_fold, List.foldl_append]
  exact anchor_fold hread (List.range publicRows) (stateP c ins) (fun r' hr' => by
      simp only [List.mem_range, publicRows, publicWords] at hr'
      exact ⟨hr', by rw [hsz]; omega⟩) (List.nodup_range) r
    (by simp only [List.mem_range, publicRows, publicWords]; omega)


theorem stateP_size (c : Circuit) (ins : List Bool) (h : (c.outputs ins).size = 2 ^ 22) :
    (stateP c ins).size = 2 ^ 22 := by
  unfold stateP
  rw [size_foldl_set, Array.size_map, h]

theorem outputsK_eq (c : Circuit) (ins : List Bool) :
    c.outputsK ins = (List.range publicRows).foldl (fun v r => v.set! r (gK c r v)) (stateP c ins) := by
  rw [outputsK_fold, List.foldl_append]
  rfl

/-- **The outputs over `K` agree from row `11` on.** -/
theorem K_agree (ins : List Bool) :
    ∀ i, 11 ≤ i → ((membership5 22).outputsK ins).getD i 0 = ((membership 22).outputsK ins).getD i 0 := by
  have h5 := stateP_size (membership5 22) ins (membership5_outputs_size ins)
  rw [outputsK_eq, outputsK_eq]
  refine (foldl_agree 0 (gK (membership5 22)) (gK (membership 22)) _ _ _ (stateP_agree ins).1 ?_
    (stateP_agree ins).2 ?_).2
  · intro r hr
    rw [h5]
    simp only [List.mem_range, publicRows, publicWords] at hr
    omega
  · intro r hr hr11
    simp only [List.mem_range, publicRows, publicWords] at hr
    omega

/-- The sources an anchor reads are not anchors. -/
theorem anchor_reads {r : ℕ} (hr : r < 11) {b : ℕ} (h : Reads r b) : 11 ≤ b :=
  reads_ge (by omega) h

/-- **The anchors' outputs**: over `K`, `V_r` of v5c's circuit is the anchor's source (`gK` with `x = y = 0`). -/
theorem V5_anchor (ins : List Bool) {r : ℕ} (hr : r < 11) :
    ((membership5 22).outputsK ins).getD r 0 = readK (stateP (membership5 22) ins) (membership 22 |>.rows.getD r idle).c := by
  have h5 := stateP_size (membership5 22) ins (membership5_outputs_size ins)
  rw [outputsK_eq, anchor_fold (g := gK (membership5 22)) ?_ _ _ ?_ (List.nodup_range) r ?_]
  · unfold gK
    have e : (membership5 22).rows.getD r idle = ⟨.zero, .zero, ((membership 22).rows.getD r idle).c⟩ := by
      rw [rows5_getD r (by omega), rows_getD r (by omega)]
      unfold Kc5Circuit.v5cRow
      rw [if_pos hr]
    rw [e]
    simp [readK, gateK]
  · intro r' hr' v v' hvv
    unfold gK
    have e : (membership5 22).rows.getD r' idle = ⟨.zero, .zero, ((membership 22).rows.getD r' idle).c⟩ := by
      rw [rows5_getD r' (by omega), rows_getD r' (by omega)]
      unfold Kc5Circuit.v5cRow
      rw [if_pos hr']
    rw [e]
    simp only [readK, gateK]
    rw [readK_congr (v := v) (v' := v')]
    intro b hb
    exact hvv b (anchor_reads hr' (Or.inr (Or.inr (by rw [← rows_getD r' (by omega)] at hb; exact hb))))
  · intro r' hr'
    simp only [List.mem_range, publicRows, publicWords] at hr'
    exact ⟨hr', by rw [h5]; omega⟩
  · simp only [List.mem_range, publicRows, publicWords]; omega

theorem cells_j0 (c : Circuit) (ins : List Bool) (r : ℕ) (hr : r < c.rows.size) :
    (c.cells ins).getD (4 * r + 0) 0 = readK (c.outputsK ins) (c.rows.getD r idle).x := by
  rw [cells_getD c ins r 0 hr (by norm_num), if_pos rfl]

theorem cells_j1 (c : Circuit) (ins : List Bool) (r : ℕ) (hr : r < c.rows.size) :
    (c.cells ins).getD (4 * r + 1) 0 = readK (c.outputsK ins) (c.rows.getD r idle).y := by
  rw [cells_getD c ins r 1 hr (by norm_num), if_neg (by norm_num), if_pos rfl]

theorem cells_j2 (c : Circuit) (ins : List Bool) (r : ℕ) (hr : r < c.rows.size) :
    (c.cells ins).getD (4 * r + 2) 0 = readK (c.outputsK ins) (c.rows.getD r idle).c := by
  rw [cells_getD c ins r 2 hr (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_pos rfl]

theorem cells_j3 (c : Circuit) (ins : List Bool) (r : ℕ) (hr : r < c.rows.size) :
    (c.cells ins).getD (4 * r + 3) 0 = (c.outputsK ins).getD r 0 := by
  rw [cells_getD c ins r 3 hr (by norm_num), if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]

/-- Today's anchors read rows from `11` on only, so their loop reads the state it starts from. -/
theorem hread_old {r : ℕ} (hr : r < 11) (v v' : Array K) (hvv : ∀ i, 11 ≤ i → v.getD i 0 = v'.getD i 0) :
    gK (membership 22) r v = gK (membership 22) r v' := by
  unfold gK
  have h3 : ∀ b, Reads r b → 11 ≤ b := fun b hb => anchor_reads hr hb
  rw [readK_congr (v := v) (v' := v') (fun b hb => hvv b (h3 b (Or.inl hb))),
    readK_congr (v := v) (v' := v') (fun b hb => hvv b (h3 b (Or.inr (Or.inl hb)))),
    readK_congr (v := v) (v' := v') (fun b hb => hvv b (h3 b (Or.inr (Or.inr hb))))]

/-- **v5c's circuit's cells** are today's but for the `Y` cells `37`, `41` (`0`) and the `V` cells `39`, `43`
(`1`, `3`) of anchors `9`, `10`. -/
theorem cells_v5c (ins : List Bool) {c : ℕ} (hc : c < 4 * 2 ^ 22) :
    ((membership5 22).cells ins).getD c 0 =
      if c = 37 ∨ c = 41 then 0 else if c = 39 then 1 else if c = 43 then three
        else ((membership 22).cells ins).getD c 0 := by
  obtain ⟨r, j, hj, rfl⟩ : ∃ r j, j < 4 ∧ c = 4 * r + j :=
    ⟨c / 4, c % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have hr : r < 2 ^ 22 := by omega
  have hr5 : r < (membership5 22).rows.size := by rw [rows5_size]; exact hr
  have hr0 : r < (membership 22).rows.size := by rw [rows_size]; exact hr
  have hrd : (membership 22).rows.getD r idle = Kc5Circuit.closedRow r := rows_getD r hr
  by_cases h11 : 11 ≤ r
  · have e : (membership5 22).rows.getD r idle = (membership 22).rows.getD r idle := by
      rw [rows5_getD r hr, hrd]; unfold Kc5Circuit.v5cRow; rw [if_neg (by omega)]
    interval_cases j
    · rw [cells_j0 _ ins r hr5, cells_j0 _ ins r hr0, if_neg (by omega), if_neg (by omega), if_neg (by omega), e]
      exact readK_congr fun b hb => K_agree ins b (reads_ge hr (Or.inl hb))
    · rw [cells_j1 _ ins r hr5, cells_j1 _ ins r hr0, if_neg (by omega), if_neg (by omega), if_neg (by omega), e]
      exact readK_congr fun b hb => K_agree ins b (reads_ge hr (Or.inr (Or.inl hb)))
    · rw [cells_j2 _ ins r hr5, cells_j2 _ ins r hr0, if_neg (by omega), if_neg (by omega), if_neg (by omega), e]
      exact readK_congr fun b hb => K_agree ins b (reads_ge hr (Or.inr (Or.inr hb)))
    · rw [cells_j3 _ ins r hr5, cells_j3 _ ins r hr0, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact K_agree ins r h11
  · push Not at h11
    have e : (membership5 22).rows.getD r idle = ⟨.zero, .zero, (Kc5Circuit.closedRow r).c⟩ := by
      rw [rows5_getD r hr]; unfold Kc5Circuit.v5cRow; rw [if_pos h11]
    have hx : (Kc5Circuit.closedRow r).x = .zero := Kc5Circuit.closedRow_anchor_x h11
    have hstate := stateP_agree ins
    have hcsrc : readK (stateP (membership5 22) ins) (Kc5Circuit.closedRow r).c =
        readK (stateP (membership 22) ins) (Kc5Circuit.closedRow r).c :=
      readK_congr fun b hb => hstate.2 b (anchor_reads h11 (Or.inr (Or.inr (by rw [hrd]; exact hb))))
    interval_cases j
    · rw [cells_j0 _ ins r hr5, cells_j0 _ ins r hr0, if_neg (by omega), if_neg (by omega), if_neg (by omega), e,
        hrd, hx]
      simp [readK]
    · by_cases h9 : r = 9 ∨ r = 10
      · rw [cells_j1 _ ins r hr5, e, if_pos (by omega)]
        simp [readK]
      · rw [cells_j1 _ ins r hr5, cells_j1 _ ins r hr0, if_neg (by omega), if_neg (by omega), if_neg (by omega), e,
          hrd, Kc5Circuit.closedRow_anchor_y (by omega)]
        simp [readK]
    · rw [cells_j2 _ ins r hr5, cells_j2 _ ins r hr0, if_neg (by omega), if_neg (by omega), if_neg (by omega), e,
        hrd]
      exact readK_congr fun b hb => K_agree ins b (anchor_reads h11 (Or.inr (Or.inr (by rw [hrd]; exact hb))))
    · rw [cells_j3 _ ins r hr5, V5_anchor ins h11, hrd]
      have hsz0 := stateP_size (membership 22) ins (bits_facts ins).2.2
      by_cases h9 : r = 9
      · subst h9
        have : (Kc5Circuit.closedRow 9).c = .one := by
          rw [Kc5Circuit.closedRow_anchor (by norm_num)]
          show (Kc3Closed.sources.getD 9 .zero) = .one
          rw [Kc5Circuit.sources_ge (by norm_num)]
          rfl
        rw [if_neg (by omega), if_pos (by omega), this]
        rfl
      by_cases h10 : r = 10
      · subst h10
        have : (Kc5Circuit.closedRow 10).c = .three := by
          rw [Kc5Circuit.closedRow_anchor (by norm_num)]
          show (Kc3Closed.sources.getD 10 .zero) = .three
          rw [Kc5Circuit.sources_ge (by norm_num)]
          rfl
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), this]
        rfl
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), cells_j3 _ ins r hr0,
          V_anchor (membership 22) ins (fun r hr => hread_old hr) hsz0 h11]
        unfold gK
        rw [hrd, hx, Kc5Circuit.closedRow_anchor_y (by omega)]
        simp only [readK, gateK, zero_mul, add_zero, zero_add]
        exact hcsrc

end PcsQuotient5.Cells5
