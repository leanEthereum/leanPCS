-- New here: what a row of `SHA3` puts on the bus.
module

public import Pi1.Complete.Core.Trace.Bus.Control

/-!
# The rows of `SHA3`

A `SHA3` row reads its thirteen input cells and its thirteen output cells, each a word of the memory; its forms read
each cell back from the row's lanes (`stateLanes`: lane `lo` the cell's limb `0`, lane `hi` its limb `1`). A cell the
machine checks canonical (its `y²` limb zero, the lone lane-16 cell's `y` limb too) is the word the forms read back
(`cell_of_lanes`), so the row pushes and pulls the words it read (`sha3_bus`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Trace.Bus

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Core
open KeccakVmProofs.Tables (SP spEval)

/-- **A `SHA3` row** of its operands, its reads (input cells then output cells, each with its count) and its count. -/
def sha3Row (pc fp om0 om1 om2 om3 otail ocap oout bc : K) (rs : List (E × K)) : List K :=
  [pc, fp, om0, om1, om2, om3, otail, ocap, oout] ++ stateLanes ((rs.take stateCells).map (·.1)) ++
    stateLanes ((rs.drop stateCells).map (·.1)) ++ rs.map (·.2) ++ [bc]

/-- The addresses a `SHA3` row reads: the input cells', then the output cells'. -/
def sha3Addrs (fp om0 om1 om2 om3 otail ocap oout : K) : List K :=
  (List.range stateCells).map (fun c ↦ fp * sha3InOffset om0 om1 om2 om3 otail ocap c) ++
    (List.range stateCells).map (fun c ↦ fp * sha3OutOffset oout c)

theorem length_sha3Row (pc fp om0 om1 om2 om3 otail ocap oout bc : K) (rs : List (E × K)) (h : rs.length = 26) :
    (sha3Row pc fp om0 om1 om2 om3 otail ocap oout bc rs).length = 86 := by
  simp [sha3Row, Pi1.Complete.Core.Trace.stateLanes_length, h]

/-- A cell's lanes: lane `lo` holds its limb `0`, lane `hi` its limb `1`. -/
theorem stateLanes_lo (cells : List E) {c : ℕ} (hc : c < 13) :
    (stateLanes cells).getD (sha3CellLanes c).1 0 = (cells.getD c 0).c0 := by
  have hl : (sha3CellLanes c).1 < 25 := by interval_cases c <;> decide
  have hlc : laneCell (sha3CellLanes c).1 = (c, 0) := by interval_cases c <;> decide
  simp only [stateLanes, List.getD_eq_getElem?_getD, List.getElem?_map, Vector.getElem?_toList,
    Vector.getElem?_eq_getElem hl, Option.map_some, Option.getD_some, stateOfCells, Vector.getElem_ofFn, hlc,
    ↓reduceIte, Array.getD_eq_getD_getElem?, List.getElem?_toArray]

theorem stateLanes_hi (cells : List E) {c h : ℕ} (hc : c < 13) (hh : (sha3CellLanes c).2 = some h) :
    (stateLanes cells).getD h 0 = (cells.getD c 0).c1 := by
  have hl : h < 25 := by interval_cases c <;> simp [sha3CellLanes] at hh <;> omega
  have hlc : laneCell h = (c, 1) := by interval_cases c <;> simp [sha3CellLanes] at hh <;> subst hh <;> decide
  simp only [stateLanes, List.getD_eq_getElem?_getD, List.getElem?_map, Vector.getElem?_toList,
    Vector.getElem?_eq_getElem hl, Option.map_some, Option.getD_some, stateOfCells, Vector.getElem_ofFn, hlc,
    one_ne_zero, ↓reduceIte, Array.getD_eq_getD_getElem?, List.getElem?_toArray]

/-- **A canonical cell read back from its lanes** (from column `base`) is the cell. -/
theorem sha3_cell (R : ℕ → K) (base : ℕ) (cells : List E) {c : ℕ} (hc : c < 13)
    (hx : Sha3Canonical c (cells.getD c 0)) (hR : ∀ l < 25, R (base + l) = (stateLanes cells).getD l 0) :
    (⟨spEval R (vr (base + (sha3CellLanes c).1)), spEval R (((sha3CellLanes c).2.map fun h ↦ vr (base + h)).getD []),
      spEval R []⟩ : E) = cells.getD c 0 := by
  have hl : (sha3CellLanes c).1 < 25 := by interval_cases c <;> decide
  obtain ⟨h2, h1⟩ := hx
  rw [spEval_vr, kc_zero, one_mul, hR _ hl, stateLanes_lo cells hc, spEval_nil]
  cases hcl : (sha3CellLanes c).2 with
  | none =>
    simp only [Option.map_none, Option.getD_none, spEval_nil]
    have h1' := h1 hcl
    generalize cells.getD c 0 = x at h2 h1' ⊢
    obtain ⟨x0, x1, x2⟩ := x
    simp only at h2 h1'
    subst h2 h1'
    rfl
  | some h =>
    have hh : h < 25 := by interval_cases c <;> simp [sha3CellLanes] at hcl <;> omega
    simp only [Option.map_some, Option.getD_some, spEval_vr, kc_zero, one_mul, hR _ hh, stateLanes_hi cells hc hcl]
    generalize cells.getD c 0 = x at h2 ⊢
    obtain ⟨x0, x1, x2⟩ := x
    simp only at h2
    subst h2
    rfl

/-- An address of a read cell, from the row's operands. -/
theorem sha3_inAddr (R : ℕ → K) {fp om0 om1 om2 om3 otail ocap : K} {c : ℕ} (h1 : R 1 = fp)
    (hom : ∀ k < 4, R (2 + k) = [om0, om1, om2, om3].getD k 0) (h6 : R 6 = otail) (h7 : R 7 = ocap) :
    spEval R (sha3InAddr c) = fp * sha3InOffset om0 om1 om2 om3 otail ocap c := by
  unfold sha3InAddr sha3InOffset
  split_ifs with ha hb
  · rw [spEval_pr, kc_zero, one_mul, h1, hom c ha]
  · rw [spEval_pr, kc_eq, h1, h6, gk]; ring
  · rw [spEval_pr, kc_eq, h1, h7, gk]; ring

/-- **A read cell's tuple**, from the row's lanes and counts. -/
theorem sha3_tuple (R : ℕ → K) (base cnt : ℕ) (addr : SP) (a : K) (rs : List (E × K)) (cells : List E) (e : ℕ)
    {c : ℕ} (hc : c < 13) (hx : Sha3Canonical c (cells.getD c 0))
    (hR : ∀ l < 25, R (base + l) = (stateLanes cells).getD l 0) (hcnt : R (cnt + c) = (rs.getD c default).2)
    (hcell : cells.getD c 0 = (rs.getD c default).1) (ha : spEval R addr = a) :
    ev R (mtS addr (vr (cnt + c) e) (sha3Limbs base c)) = mtT a (kc e * (rs.getD c default).2) (rs.getD c default).1 := by
  rw [sha3Limbs, eval_mtS, ha, spEval_vr, hcnt, sha3_cell R base cells hc hx hR, hcell]

/-- The columns of a `SHA3` row. -/
theorem sha3Row_getD {pc fp om0 om1 om2 om3 otail ocap oout bc : K} {rs : List (E × K)} (h : rs.length = 26) :
    let row := sha3Row pc fp om0 om1 om2 om3 otail ocap oout bc rs
    (∀ k < 9, row.getD k 0 = [pc, fp, om0, om1, om2, om3, otail, ocap, oout].getD k 0) ∧
    (∀ l < 25, row.getD (9 + l) 0 = (stateLanes ((rs.take stateCells).map (·.1))).getD l 0) ∧
    (∀ l < 25, row.getD (34 + l) 0 = (stateLanes ((rs.drop stateCells).map (·.1))).getD l 0) ∧
    (∀ j < 26, row.getD (59 + j) 0 = (rs.getD j default).2) ∧ row.getD 85 0 = bc := by
  intro row
  generalize hL1 : stateLanes ((rs.take stateCells).map (·.1)) = L1
  generalize hL2 : stateLanes ((rs.drop stateCells).map (·.1)) = L2
  have l1 : L1.length = 25 := hL1 ▸ Pi1.Complete.Core.Trace.stateLanes_length _
  have l2 : L2.length = 25 := hL2 ▸ Pi1.Complete.Core.Trace.stateLanes_length _
  have lc : (rs.map (·.2)).length = 26 := by simp [h]
  have hrow : row = [pc, fp, om0, om1, om2, om3, otail, ocap, oout] ++ (L1 ++ (L2 ++ (rs.map (·.2) ++ [bc]))) := by
    simp only [row, sha3Row, hL1, hL2, List.append_assoc, List.cons_append, List.nil_append]
  have lp : [pc, fp, om0, om1, om2, om3, otail, ocap, oout].length = 9 := rfl
  refine ⟨fun k hk ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · rw [hrow, List.getD_append _ _ _ _ (by rw [lp]; exact hk)]
  · rw [hrow, List.getD_append_right _ _ _ _ (by omega), lp, show 9 + l - 9 = l by omega,
      List.getD_append _ _ _ _ (by rw [l1]; exact hl)]
  · rw [hrow, List.getD_append_right _ _ _ _ (by omega), lp,
      List.getD_append_right _ _ _ _ (by omega), l1, show 34 + l - 9 - 25 = l by omega,
      List.getD_append _ _ _ _ (by rw [l2]; exact hl)]
  · rw [hrow, List.getD_append_right _ _ _ _ (by omega), lp,
      List.getD_append_right _ _ _ _ (by omega), l1, List.getD_append_right _ _ _ _ (by omega), l2,
      show 59 + j - 9 - 25 - 25 = j by omega, List.getD_append _ _ _ _ (by rw [lc]; exact hj)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases rs[j]? <;> rfl
  · rw [hrow, List.getD_append_right _ _ _ _ (by omega), lp,
      List.getD_append_right _ _ _ _ (by omega), l1, List.getD_append_right _ _ _ _ (by omega), l2,
      List.getD_append_right _ _ _ _ (by omega), lc]
    rfl

/-- A zip of a range's map with a list of its length. -/
theorem zip_map_range {β γ : Type} [Inhabited β] (a : ℕ → K) (l : List β) (n : ℕ) (hl : l.length = n)
    (F : K × β → γ) :
    (((List.range n).map a).zip l).map F = (List.range n).map fun c ↦ F (a c, l.getD c default) := by
  apply List.ext_getElem
  · simp [hl]
  · intro j h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < l.length by omega)]

/-- **A `SHA3` row's reads** on the bus, input cells then output cells. -/
theorem sha3_zip {γ : Type} {fp om0 om1 om2 om3 otail ocap oout : K} {rs : List (E × K)} (h : rs.length = 26)
    (F : K × (E × K) → γ) :
    ((sha3Addrs fp om0 om1 om2 om3 otail ocap oout).zip rs).map F =
      (List.range 13).map (fun c ↦ F (fp * sha3InOffset om0 om1 om2 om3 otail ocap c, rs.getD c default)) ++
        (List.range 13).map (fun c ↦ F (fp * sha3OutOffset oout c, rs.getD (13 + c) default)) := by
  conv_lhs => rw [← List.take_append_drop 13 rs]
  rw [sha3Addrs, show stateCells = 13 from rfl, List.zip_append (by simp [stateCells, h]), List.map_append,
    zip_map_range _ _ _ (by simp [h]), zip_map_range _ _ _ (by simp [h])]
  congr 1
  · apply List.map_congr_left
    intro c hc
    rw [List.mem_range] at hc
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, hc]
  · apply List.map_congr_left
    intro c hc
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]

end Pi1.Complete.Core.Trace.Bus

end
