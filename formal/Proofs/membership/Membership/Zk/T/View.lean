module

public import Membership.Zk.T.Cells

/-!
# The view of `T`'s table vanishes, by cells

`T`'s claim point (`tPointFn`, `Spec.Membership`'s `tEmbedPoint`): the data point's first `d`
coordinates (in-lane), the slot constants `c₁, c₂` (`limbCoordinates`), the lane bit `a = 0`, then
the data point's next five (the group's). With `eKap c₁ c₂ = 0`, every `κ`-mask is invisible on the
claim's lines.

`viewVanishes_tCells`: the view of level `0` of a table with `T`'s cells vanishes when the claim's
value is zero, the lanes weighed by `eq(α, ·)` sum to zero cell by cell, the opened rows are zero,
and the table is zero on the lines `1 … 5` of the claim's point and `0 … 5` of the out-of-domain
point (`LeanPcs.Zk`'s `viewVanishes_of_lines`).
-/

@[expose] public section

namespace Membership.Zk.T

open Spec.Field LeanPcs.Protocol LeanPcs.Protocol.Verifier LeanPcs.Protocol.Whir LeanPcs.Field
open LeanPcs LeanPcs.Zk LeanPcs.ZkAlg Membership.Zk.W

variable {d : ℕ}

/-- **`T`'s claim point** from a data point `q` of `d + 6` coordinates: its first `d` coordinates,
the slot constants `c₁`, `c₂`, the lane bit `a = 0`, then its next five (the group's). -/
def tPointFn (c₁ c₂ : E) (q : Fin (d + 6) → E) : Fin (d + 1 + 7) → E := fun i ↦
  if h : i.val < d then q ⟨i.val, by omega⟩
  else if i.val = d then c₁
  else if i.val = d + 1 then c₂
  else if i.val = d + 2 then 0
  else q ⟨i.val - 3, by omega⟩

/-- The in-lane coordinates of a data point. -/
def qPos (q : Fin (d + 6) → E) : Fin d → E := fun b ↦ q ⟨b.val, by omega⟩

/-- The group coordinates of a data point. -/
def qG (q : Fin (d + 6) → E) : Fin 5 → E := fun b ↦ q ⟨d + b.val, by omega⟩

variable {c₁ c₂ : E} {q : Fin (d + 6) → E}

/-- The `wPos` of `T`'s claim point is `qPos q`. -/
theorem wPos_tPointFn : wPos (tPointFn c₁ c₂ q) = qPos q := by
  funext b; simp [wPos, tPointFn, qPos, b.isLt]

/-- Coordinate `d` of `T`'s claim point is `c₁`. -/
theorem tPointFn_d : tPointFn c₁ c₂ q ⟨d, by omega⟩ = c₁ := by simp [tPointFn]

/-- Coordinate `hC` of `T`'s claim point is `c₂`. -/
theorem tPointFn_hC : tPointFn c₁ c₂ q hC = c₂ := by simp [tPointFn, hC]

/-- The first lane coordinate of `T`'s claim point is `0`. -/
theorem tPointFn_laneC_zero : tPointFn c₁ c₂ q (laneC 0) = 0 := by
  have hv : (laneC (e := d + 1) 0).val = d + 2 := by simp [laneC]
  have h1 : ¬ d + 2 < d := by omega
  have h2 : ¬ d + 2 = d := by omega
  have h3 : ¬ d + 2 = d + 1 := by omega
  simp only [tPointFn, hv, h1, h2, h3, ↓reduceDIte, ↓reduceIte]

/-- Lane coordinate `b + 1` of `T`'s claim point is the group bit `qG q b`. -/
theorem tPointFn_laneC_succ (b : Fin 5) : tPointFn c₁ c₂ q (laneC b.succ) = qG q b := by
  have hv : (laneC (e := d + 1) b.succ).val = d + 3 + b.val := by simp [laneC]; omega
  have h1 : ¬ d + 3 + b.val < d := by omega
  have h2 : ¬ d + 3 + b.val = d := by omega
  have h3 : ¬ d + 3 + b.val = d + 1 := by omega
  have h4 : ¬ d + 3 + b.val = d + 2 := by omega
  simp only [tPointFn, hv, h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, qG]
  exact congrArg q (Fin.ext (by simp; omega))

/-- A line point keeps the in-lane coordinates. -/
theorem wPos_linePoint (α : Fin 6 → E) (w : Fin (d + 1 + 7) → E) (j : ℕ) :
    wPos (linePoint α w j) = wPos w := by
  funext b
  have := linePoint_lo α w j ⟨b.val, by omega⟩
  simpa [wPos, lo] using this

/-- A line point keeps the low slot coordinate. -/
theorem linePoint_d (α : Fin 6 → E) (w : Fin (d + 1 + 7) → E) (j : ℕ) :
    linePoint α w j ⟨d, by omega⟩ = w ⟨d, by omega⟩ := by
  have := linePoint_lo α w j ⟨d, by omega⟩
  simpa [lo] using this

/-- The positions below a bound: the rows of level `0` the opening can show. -/
def inRange (B : ℕ) (Q : List ℕ) : List ℕ := Q.filter fun π ↦ decide (π < B)

section View

variable (D S : (Fin 5 → Bool) → (Fin d → Bool) → Bool → Bool → K)
  (A : (Fin 6 → Bool) → (Fin d → Bool) → K)

/-- A line point's data-or-free part is the point's. -/
theorem dsAt_linePoint (u : Fin 6 → Bool) (α : Fin 6 → E) (w : Fin (d + 1 + 7) → E) (j : ℕ) :
    dsAt D S u (linePoint α w j) = dsAt D S u w := by
  simp only [dsAt, linePoint_hC, linePoint_d, wPos_linePoint]

/-- **The table at a line point**, by lanes. -/
theorem tableEval_linePoint (Δ : Vector K (2 ^ (d + 1 + 7)))
    (hcell : ∀ x h u, cell Δ x h u = tCells D S A x h u) (α : Fin 6 → E)
    (w : Fin (d + 1 + 7) → E) (j : ℕ) :
    tableEval Δ (linePoint α w j) = ∑ u, cubeEq (Rpt α w j) u *
      (dsAt D S u w + eKap (w ⟨d, by omega⟩) (w hC) * mleK (A u) (wPos w)) := by
  rw [tableEval_tCells D S A Δ hcell]
  have hl : (fun b ↦ linePoint α w j (laneC b)) = Rpt α w j := funext fun b ↦ linePoint_lane α w j b
  simp only [hl, dsAt_linePoint, linePoint_d, linePoint_hC, wPos_linePoint]

/-- **The view of `T`'s table vanishes** under the conditions on its cells. -/
theorem viewVanishes_tCells {R : ℕ} (he : d + 1 + 7 ≤ 64) (hk : eKap c₁ c₂ = 0) (α : Fin 6 → E)
    (z : Fin (d + 1 + 7) → E) (Q : List ℕ) (Δ : Vector K (2 ^ (d + 1 + 7)))
    (hcell : ∀ x h u, cell Δ x h u = tCells D S A x h u)
    (hP : tableEval Δ (tPointFn c₁ c₂ q) = 0)
    (hDS : ∀ x'' f₀ f₁, ∑ u, cubeEq α u * algebraMap K E (dsPart D S u x'' f₀ f₁) = 0)
    (hA : ∀ x'', ∑ u, cubeEq α u * algebraMap K E (A u x'') = 0)
    (hRow : ∀ u, ∀ y ∈ rowPoints (inRange (2 ^ (d + 1 + 1 + R)) Q),
      rowDS D S u y + cTwo d y * laneEval (hatW d) (A u) y = 0)
    (hLP : ∀ j, 1 ≤ j → j < 6 →
      ∑ u, cubeEq (Rpt α (tPointFn c₁ c₂ q) j) u * dsAt D S u (tPointFn c₁ c₂ q) = 0)
    (hLZ : ∀ j < 6, ∑ u, cubeEq (Rpt α z j) u *
      (dsAt D S u z + eKap (z ⟨d, by omega⟩) (z hC) * mleK (A u) (wPos z)) = 0)
    (h0 : α 0 ≠ 0) (hlp : ∀ b : Fin 5, α b.succ ≠ qG q b) (hlz : ∀ b, α b ≠ z (laneC b)) :
    ViewVanishes (d + 1 + 7) R (List.ofFn (tPointFn c₁ c₂ q)) (List.ofFn z) (List.ofFn α) Q Δ := by
  have hk' : ∀ b : Fin 6, (⟨d + 1 + 7 - 6 + b, by omega⟩ : Fin (d + 1 + 7)) = laneC b := fun b ↦
    Fin.ext (by simp only [laneC]; omega)
  refine viewVanishes_of_lines (by omega) α (tPointFn c₁ c₂ q) z Q Δ ?_ ?_ ?_ ?_
  · intro w hw j hj
    rcases List.mem_pair.mp hw with rfl | rfl
    · rcases Nat.eq_zero_or_pos j with rfl | hj1
      · rw [linePoint_zero]; exact hP
      · rw [tableEval_linePoint D S A Δ hcell, tPointFn_d, tPointFn_hC, hk]
        simp only [zero_mul, add_zero]
        exact hLP j hj1 hj
    · rw [tableEval_linePoint D S A Δ hcell]
      exact hLZ j hj
  · exact foldAll_stack₀_getD_eq_zero α Δ (fold_tCells D S A Δ hcell α hDS hA)
  · intro w hw b
    rw [hk']
    rcases List.mem_pair.mp hw with rfl | rfl
    · refine Fin.cases ?_ (fun b' ↦ ?_) b
      · rw [tPointFn_laneC_zero]; exact h0
      · rw [tPointFn_laneC_succ]; exact hlp b'
    · exact hlz b
  · intro π hπ
    by_cases hr : π < 2 ^ (d + 1 + 1 + R)
    · refine stackWordFast_eq_zero he R Δ π fun u ↦ ?_
      rw [laneAt_tCells D S A Δ hcell]
      exact hRow u _ ⟨π, List.mem_filter.2 ⟨hπ, by simpa using hr⟩, rfl⟩
    · rw [stackWordFast_eq_laneAt he]
      simp [hr]

end View

end Membership.Zk.T

end
