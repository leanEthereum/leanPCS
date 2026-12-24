-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The network's invariant is ported from
-- b928045d:formal/legacy/RecGraph/RecGraph/Sim/FlockNet.lean (`NetInv`, `netInv_step`, `CountInv`, `xorNetwork_inv`), on
-- `Spec.Pi1.Tower.xorNetwork` (its recursion `go`, `mostFrequent`, the rows filtered).
module

public import Pi1.Sound.Code.Pure
public import Pi1.Flock.Uni.Tower

@[expose] public section

/-!
# The verifier's ring-switch target is the tower's: the `XOR` network

The code link's `targetE slices map` (`Spec.Pi1.Tower.target` on `E`) adds the 64 leaves by the Rust's `XOR` network
(`xorNetwork`, Paar's greedy common subexpressions). **`netInv_xorNetwork`**: whatever pairs the greedy choice
picks, every leaf's variables sum, for any 64 slices, to the slices its mask names; the pair chosen is two distinct
variables of one row (`CountInv`, `mostFrequent_spec`). Proved on the loops, never by evaluating them.
-/

namespace Pi1.Ids.TowerNet

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Tower Finset

/-! ## Arrays -/

theorem getD_push_lt {vs : Array E} {i : ℕ} (x : E) (h : i < vs.size) : (vs.push x).getD i 0 = vs.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, h, Nat.ne_of_lt h]

theorem getD_push_size (vs : Array E) (x : E) : (vs.push x).getD vs.size 0 = x := by
  simp [Array.getD_eq_getD_getElem?]

theorem getElem!_eq_getD {vs : Array E} {i : ℕ} (h : i < vs.size) : vs[i]! = vs.getD i 0 := by
  rw [getElem!_pos vs i h, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]

theorem getD_modify_ne (c : Array ℕ) {i j : ℕ} (f : ℕ → ℕ) (h : i ≠ j) : (c.modify i f).getD j 0 = c.getD j 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, h, ite_false]

/-! ## The network's invariant -/

/-- The variables' values: the slices `s`, then each new variable the sum of its two (`target`'s fold). -/
def netVals (s : Array E) (xors : Array (ℕ × ℕ)) : Array E :=
  xors.foldl (fun vs p ↦ vs.push (vs[p.1]! + vs[p.2]!)) s

/-- The sum of a row's variables. -/
def rowSum (vs : Array E) (row : List ℕ) : E := (row.map fun v ↦ vs.getD v 0).sum

/-- A leaf's initial row: the slices its mask names. -/
def leafRow (mask : ℕ) : List ℕ := (List.range Tower.kBits).filter fun i ↦ mask.testBit i

/-- **The network's invariant.** -/
structure NetInv (L : Array ℕ) (rows : Array (List ℕ)) (xors : Array (ℕ × ℕ)) : Prop where
  size : rows.size = L.size
  nodup : ∀ row ∈ rows.toList, row.Nodup
  lt : ∀ row ∈ rows.toList, ∀ v ∈ row, v < Tower.kBits + xors.size
  xlt : ∀ j (h : j < xors.size), xors[j].1 < Tower.kBits + j ∧ xors[j].2 < Tower.kBits + j
  sum : ∀ s : Array E, s.size = Tower.kBits → ∀ w (h : w < rows.size),
    rowSum (netVals s xors) rows[w] = rowSum s (leafRow (L.getD w 0))

theorem netVals_push (s : Array E) (xs : Array (ℕ × ℕ)) (p : ℕ × ℕ) :
    netVals s (xs.push p) = (netVals s xs).push ((netVals s xs)[p.1]! + (netVals s xs)[p.2]!) := by
  unfold netVals
  rw [Array.foldl_push]

theorem netVals_size (s : Array E) (xs : Array (ℕ × ℕ)) : (netVals s xs).size = s.size + xs.size := by
  unfold netVals
  rw [← Array.foldl_toList, ← Array.length_toList (xs := xs)]
  generalize xs.toList = l
  induction l generalizing s with
  | nil => simp
  | cons p l ih => rw [List.foldl_cons, ih, Array.size_push, List.length_cons]; omega

theorem rowSum_push (vs : Array E) (x : E) (row : List ℕ) (h : ∀ v ∈ row, v < vs.size) :
    rowSum (vs.push x) row = rowSum vs row := by
  unfold rowSum
  congr 1
  exact List.map_congr_left fun v hv ↦ getD_push_lt x (h v hv)

theorem rowSum_append (vs : Array E) (l1 l2 : List ℕ) : rowSum vs (l1 ++ l2) = rowSum vs l1 + rowSum vs l2 := by
  simp [rowSum]

/-- Removing two distinct variables of a row without repeats. -/
theorem rowSum_filter_pair (vs : Array E) {row : List ℕ} (hn : row.Nodup) {a b : ℕ} (ha : a ∈ row) (hb : b ∈ row)
    (hab : a ≠ b) :
    rowSum vs row = vs.getD a 0 + vs.getD b 0 + rowSum vs (row.filter fun v ↦ v != a && v != b) := by
  classical
  unfold rowSum
  rw [← List.sum_toFinset _ hn, ← List.sum_toFinset _ (hn.filter _), List.toFinset_filter]
  rw [← Finset.sum_filter_add_sum_filter_not row.toFinset (fun v ↦ v = a ∨ v = b)]
  congr 1
  · have : row.toFinset.filter (fun v ↦ v = a ∨ v = b) = {a, b} := by
      ext v
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h ↦ h.2
      · rintro (rfl | rfl) <;> simp_all
    rw [this, Finset.sum_pair hab]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp only [Finset.mem_filter, List.mem_toFinset, not_or, bne_iff_ne, ne_eq, Bool.and_eq_true]

/-- **One greedy step keeps the invariant**: the pair is two distinct variables. -/
theorem netInv_step {L : Array ℕ} {rows : Array (List ℕ)} {xors : Array (ℕ × ℕ)}
    (h : NetInv L rows xors) {a b : ℕ} (hab : a ≠ b) (ha : a < Tower.kBits + xors.size) (hb : b < Tower.kBits + xors.size) :
    NetInv L (rows.map fun row ↦ if (row.contains a && row.contains b) = true then
      (row.filter fun v ↦ v != a && v != b) ++ [Tower.kBits + xors.size] else row) (xors.push (a, b)) := by
  refine ⟨by simp [h.size], fun row hrow ↦ ?_, fun row hrow v hv ↦ ?_, fun j hj ↦ ?_, fun s hs w hw ↦ ?_⟩
  · simp only [Array.toList_map, List.mem_map] at hrow
    obtain ⟨r, hr, rfl⟩ := hrow
    split
    · refine List.nodup_append.mpr ⟨(h.nodup r hr).filter _, List.nodup_singleton _, ?_⟩
      intro v hv w hw
      simp only [List.mem_singleton] at hw
      subst hw
      have := h.lt r hr v (List.mem_of_mem_filter hv)
      omega
    · exact h.nodup r hr
  · simp only [Array.toList_map, List.mem_map] at hrow
    obtain ⟨r, hr, rfl⟩ := hrow
    simp only [Array.size_push]
    split at hv
    · rcases List.mem_append.mp hv with hv' | hv'
      · have := h.lt r hr v (List.mem_of_mem_filter hv'); omega
      · simp at hv'; omega
    · have := h.lt r hr v hv; omega
  · simp only [Array.size_push] at hj
    rw [Array.getElem_push]
    split
    · exact h.xlt j (by assumption)
    · have : j = xors.size := by omega
      subst this; exact ⟨ha, hb⟩
  · simp only [Array.size_map] at hw
    rw [← h.sum s hs w hw, netVals_push]
    have hsz : (netVals s xors).size = Tower.kBits + xors.size := by rw [netVals_size, hs]
    simp only [Array.getElem_map]
    have hr : rows[w] ∈ rows.toList := by simp
    have hlt : ∀ v ∈ rows[w], v < (netVals s xors).size := fun v hv ↦ hsz ▸ h.lt _ hr v hv
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have hca : a ∈ rows[w] := by simpa using hc.1
      have hcb : b ∈ rows[w] := by simpa using hc.2
      rw [rowSum_append, rowSum_push _ _ _ fun v hv ↦ hlt v (List.mem_of_mem_filter hv),
        rowSum_filter_pair _ (h.nodup _ hr) hca hcb hab]
      simp only [rowSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [← hsz, getD_push_size, getElem!_eq_getD (by omega), getElem!_eq_getD (by omega)]
      ring
    · exact rowSum_push _ _ _ hlt

/-! ## The greedy choice -/

/-- The count array's positive entries are pairs of a row's variables. -/
def CountInv (rows : List (List ℕ)) (V : ℕ) (count : Array ℕ) : Prop :=
  ∀ idx, 0 < count.getD idx 0 → ∃ row ∈ rows, ∃ x y, x < y ∧ y < row.length ∧ idx = row.getD x 0 * V + row.getD y 0

/-- A row's pairs, as `mostFrequent` counts them. -/
def pairsOf (V : ℕ) (row : List ℕ) : List ℕ :=
  row.zipIdx.flatMap fun (a, x) ↦ (row.drop (x + 1)).map fun b ↦ a * V + b

theorem mem_pairsOf {V : ℕ} {row : List ℕ} {idx : ℕ} (h : idx ∈ pairsOf V row) :
    ∃ x y, x < y ∧ y < row.length ∧ idx = row.getD x 0 * V + row.getD y 0 := by
  simp only [pairsOf, List.mem_flatMap, List.mem_map] at h
  obtain ⟨⟨a, x⟩, hax, b, hb, rfl⟩ := h
  rw [List.mem_zipIdx_iff_getElem?] at hax
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  rw [List.length_drop] at hj
  have hx : x < row.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hax
    cases hax
  refine ⟨x, x + 1 + j, by omega, by omega, ?_⟩
  rw [List.getD_eq_getElem?_getD, hax, Option.getD_some, List.getElem_drop,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem countInv_inner (rows : List (List ℕ)) (V : ℕ) (row : List ℕ) (hrow : row ∈ rows) :
    ∀ (l : List ℕ) (c : Array ℕ), (∀ p ∈ l, p ∈ pairsOf V row) → CountInv rows V c →
      CountInv rows V (l.foldl (fun c at_ ↦ c.modify at_ (· + 1)) c)
  | [], _, _, hc => hc
  | p :: l, c, hl, hc => by
    rw [List.foldl_cons]
    refine countInv_inner rows V row hrow l _ (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) ?_
    intro idx hidx
    by_cases he : p = idx
    · subst he
      exact ⟨row, hrow, mem_pairsOf (hl p List.mem_cons_self)⟩
    · rw [getD_modify_ne _ _ he] at hidx
      exact hc idx hidx

theorem countInv_count (rows : List (List ℕ)) (V : ℕ) :
    ∀ (l : List (List ℕ)) (c : Array ℕ), (∀ row ∈ l, row ∈ rows) → CountInv rows V c →
      CountInv rows V (l.foldl (fun count row ↦ (pairsOf V row).foldl (fun c at_ ↦ c.modify at_ (· + 1)) count) c)
  | [], _, _, hc => hc
  | row :: l, c, hl, hc => by
    rw [List.foldl_cons]
    exact countInv_count rows V l _ (fun r hr ↦ hl r (List.mem_cons_of_mem _ hr))
      (countInv_inner rows V row (hl row List.mem_cons_self) _ c (fun _ h ↦ h) hc)

/-- The best entry's step. -/
def bestStep (count : Array ℕ) (bm : ℕ × ℕ) (at_ : ℕ) : ℕ × ℕ :=
  if count.getD at_ 0 > bm.2 then (at_, count.getD at_ 0) else bm

theorem best_spec (count : Array ℕ) :
    ∀ (l : List ℕ) (bm : ℕ × ℕ), (0 < bm.2 → count.getD bm.1 0 = bm.2) →
      0 < (l.foldl (bestStep count) bm).2 → count.getD (l.foldl (bestStep count) bm).1 0 =
        (l.foldl (bestStep count) bm).2
  | [], _, h => h
  | at_ :: l, bm, h => by
    simp only [List.foldl_cons]
    refine best_spec count l _ ?_
    unfold bestStep
    split
    · intro _; rfl
    · exact h

/-- `mostFrequent` with its folds named. -/
theorem mostFrequent_eq (rows : Array (List ℕ)) (V : ℕ) :
    mostFrequent rows V =
      let count := rows.toList.foldl (fun count row ↦ (pairsOf V row).foldl (fun c at_ ↦ c.modify at_ (· + 1)) count)
        (Array.replicate (V * V) 0)
      let r := (List.range count.size).foldl (bestStep count) (0, 0)
      (r.2, r.1 / V, r.1 % V) := by
  unfold mostFrequent pairsOf bestStep
  rw [← Array.foldl_toList]

/-- **The greedy choice**: with a count of two or more, two distinct variables of one row. -/
theorem mostFrequent_spec (rows : Array (List ℕ)) (V : ℕ) (hV : 0 < V)
    (hn : ∀ row ∈ rows.toList, row.Nodup) (hlt : ∀ row ∈ rows.toList, ∀ v ∈ row, v < V)
    (h2 : ¬ (mostFrequent rows V).1 < 2) :
    (mostFrequent rows V).2.1 ≠ (mostFrequent rows V).2.2 ∧ (mostFrequent rows V).2.1 < V ∧
      (mostFrequent rows V).2.2 < V := by
  rw [mostFrequent_eq] at h2 ⊢
  simp only at h2 ⊢
  generalize hcount : rows.toList.foldl (fun count row ↦ (pairsOf V row).foldl (fun c at_ ↦ c.modify at_ (· + 1))
    count) (Array.replicate (V * V) 0) = count at h2 ⊢
  have hCI : CountInv rows.toList V count := by
    rw [← hcount]
    refine countInv_count rows.toList V rows.toList _ (fun _ h ↦ h) ?_
    intro idx hidx
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at hidx
    split at hidx <;> simp at hidx
  generalize hr : (List.range count.size).foldl (bestStep count) (0, 0) = r at h2 ⊢
  have hB : 0 < r.2 → count.getD r.1 0 = r.2 := by
    rw [← hr]; exact best_spec count _ (0, 0) (fun h ↦ absurd h (by simp))
  have hpos : 0 < r.2 := by omega
  obtain ⟨row, hrow, x, y, hxy, hy, hidx⟩ := hCI _ (by rw [hB hpos]; exact hpos)
  have hyv : row.getD y 0 < V := by
    rw [List.getD_eq_getElem _ _ hy]; exact hlt row hrow _ (List.getElem_mem hy)
  have hxv : row.getD x 0 < V := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hlt row hrow _ (List.getElem_mem (by omega))
  have hdiv : r.1 / V = row.getD x 0 := by
    rw [hidx, Nat.add_comm, Nat.add_mul_div_right _ _ hV, Nat.div_eq_of_lt hyv, Nat.zero_add]
  have hmod : r.1 % V = row.getD y 0 := by
    rw [hidx, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hyv]
  refine ⟨?_, by rw [hdiv]; exact hxv, by rw [hmod]; exact hyv⟩
  rw [hdiv, hmod, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hy]
  intro he
  have := ((hn row hrow).getElem_inj_iff).mp he
  omega

/-- **The greedy loop keeps the invariant.** -/
theorem netInv_go (L : Array ℕ) :
    ∀ (fuel : ℕ) (xors : Array (ℕ × ℕ)) (rows : Array (List ℕ)), NetInv L rows xors →
      NetInv L (xorNetwork.go fuel xors rows).2 (xorNetwork.go fuel xors rows).1
  | 0, _, _, h => by simpa [xorNetwork.go] using h
  | fuel + 1, xors, rows, h => by
    have hs := mostFrequent_spec rows (Tower.kBits + xors.size) (by simp [Tower.kBits]) h.nodup h.lt
    rw [xorNetwork.go]
    generalize mostFrequent rows (Tower.kBits + xors.size) = m at hs
    obtain ⟨most, a, b⟩ := m
    simp only at hs ⊢
    split
    · exact h
    · rename_i h2
      obtain ⟨hab, ha, hb⟩ := hs h2
      exact netInv_go L fuel _ _ (netInv_step h hab ha hb)

theorem netInv_xorNetwork : NetInv leaves xorNetwork.2 xorNetwork.1 := by
  unfold xorNetwork
  refine netInv_go leaves _ _ _ ⟨by simp, fun row hrow ↦ ?_, fun row hrow v hv ↦ ?_, fun j hj ↦ by simp at hj,
    fun s hs w hw ↦ ?_⟩
  · simp only [Array.toList_map, List.mem_map] at hrow
    obtain ⟨m, _, rfl⟩ := hrow
    exact List.nodup_range.filter _
  · simp only [Array.toList_map, List.mem_map] at hrow
    obtain ⟨m, _, rfl⟩ := hrow
    simp only [List.mem_filter, List.mem_range] at hv
    simp; omega
  · simp only [Array.size_map] at hw
    simp only [netVals, Array.foldl_empty, Array.getElem_map, leafRow,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw, Option.getD_some]

end Pi1.Ids.TowerNet

end

/-- info: 'Pi1.Ids.TowerNet.netInv_xorNetwork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.TowerNet.netInv_xorNetwork
