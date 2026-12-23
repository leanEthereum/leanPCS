module

public import Pi2.Circuit.S32
public import Pi2.Circuit.Poly

/-!
# S32's rows: their roles and what they evaluate to

The roles of `keccak32/theta` (`rows32 true`), `keccak32/slice` (`rows32 false`) and `keccak32/chi` (`chiRows32`) as
lists (`s32RowList`, `s32ChiList`; the checks compare the circuit's regions with them), and their formulas' values:
role `l = x + 5y` of a round-`j` row pushes `thetaPush j` (`s32_role_lane`), role `25 + x` the column sum `colOf j`
(`s32_role_col`), role `5k + x` of a χ row `chiQ` (`s32_chi_role`).
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi2 Spec.Pi2.Compile

/-- The state's builder at `(x, y)`: the θ row's cell, or a slice row's `χ` (`chi32`). -/
def stateB (lin : Bool) (x y : Nat) : PolyBuilder := if lin then (PolyBuilder.mk []).linear (cell32 x y) 1 else chi32 x y

/-- Role `x + 5y` of a θ (`lin`) or slice row. -/
def laneRole (lin : Bool) (x y : Nat) : Layout.Formula :=
  expr (((stateB lin x y).add (column32 (x + 4) lin)).linear (25 + (x + 1) % 5) 1)

/-- **The roles of a θ (`lin`) or slice row** (`rows32`): lanes `x + 5y`, the column sums, two spares. -/
def s32RowList (lin : Bool) : List Layout.Formula :=
  (List.range 25).map (fun l ↦ laneRole lin (l % 5) (l / 5)) ++ (List.range 5).map (fun x ↦ expr (column32 x lin)) ++
    [spare, spare]

/-- χ's builder at `5k + x` (`chiRows32`). -/
def chiB32 (k x : Nat) : PolyBuilder :=
  let p := (PolyBuilder.mk []).linear (5 * k + x) 1 |>.linear (5 * k + (x + 2) % 5) 1
    |>.quadratic (5 * k + (x + 1) % 5) (5 * k + (x + 2) % 5) 1
  if x == 0 then p.linear (25 + k) 1 else p

/-- **The roles of a χ row** (`chiRows32`). -/
def s32ChiList : List Layout.Formula :=
  (List.range 25).map (fun i ↦ expr (chiB32 (i / 5) (i % 5))) ++ List.replicate 7 spare

theorem s32RowList_ne (lin : Bool) : s32RowList lin ≠ [] := by simp [s32RowList]
theorem s32ChiList_ne : s32ChiList ≠ [] := by simp [s32ChiList]

theorem s32Row_lane (lin : Bool) {l : Nat} (hl : l < 25) :
    (s32RowList lin).getD l .forward = laneRole lin (l % 5) (l / 5) := by
  unfold s32RowList
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hl)]
  simp [hl]

theorem s32Row_col (lin : Bool) {x : Nat} (hx : x < 5) :
    (s32RowList lin).getD (25 + x) .forward = expr (column32 x lin) := by
  unfold s32RowList
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using hx)]
  simp [hx]

theorem s32Chi_role {k x : Nat} (hk : k < 5) (hx : x < 5) :
    s32ChiList.getD (5 * k + x) .forward = expr (chiB32 k x) := by
  unfold s32ChiList
  have h : 5 * k + x < 25 := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
  simp only [List.getElem?_map, List.getElem?_range h, Option.map_some, Option.getD_some]
  rw [show (5 * k + x) / 5 = k by omega, show (5 * k + x) % 5 = x by omega]

/-! ### The builders' values -/

theorem cell32_lt {x y : Nat} (hy : y < 5) : cell32 x y < 25 := by unfold cell32; omega

theorem sem_chi32 {x y : Nat} (hy : y < 5) (c : Nat → K) : (chi32 x y).sem c = chi32v c x y := by
  have hq : max (cell32 (x % 5 + 1) y) (cell32 (x % 5 + 2) y) ≠ linearKey := by
    have := @cell32_lt (x % 5 + 1) y hy; have := @cell32_lt (x % 5 + 2) y hy; unfold linearKey; omega
  unfold chi32 chi32v cell32
  simp only [Nat.mod_mod, Nat.mod_add_mod]
  by_cases h : x % 5 = 0 ∧ y = 0
  · rw [ite_eq_left (by simpa using h), ite_eq_left h, sem_linear, sem_quadratic _ _ _ _ _ (by unfold cell32 at hq; simpa using hq),
      sem_linear, sem_linear, sem_empty]
    simp only [ofLane_one]; ring
  · rw [ite_eq_right (by simpa using h), ite_eq_right h, sem_quadratic _ _ _ _ _ (by unfold cell32 at hq; simpa using hq),
      sem_linear, sem_linear, sem_empty]
    simp only [ofLane_one]; ring

theorem sem_stateB (lin : Bool) {j x y : Nat} (hj : lin = true ↔ j = 0) (hy : y < 5) (c : Nat → K) :
    (stateB lin x y).sem c = stateOf j c x y := by
  unfold stateB stateOf
  cases lin
  · rw [ite_eq_right (by simp), ite_eq_right (by simpa using hj), sem_chi32 hy]
  · rw [ite_eq_left rfl, ite_eq_left (hj.mp rfl), sem_linear, sem_empty, ofLane_one, one_mul, zero_add]; rfl

theorem sem_column32 (lin : Bool) {j : Nat} (hj : lin = true ↔ j = 0) (x : Nat) (c : Nat → K) :
    (column32 x lin).sem c = colOf j c x := by
  unfold column32 colOf
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases lin
  · simp only [Bool.false_eq_true, ↓reduceIte, sem_add, sem_empty, zero_add]
    rw [← sem_stateB false hj (by decide), ← sem_stateB false hj (by decide), ← sem_stateB false hj (by decide),
      ← sem_stateB false hj (by decide), ← sem_stateB false hj (by decide)]
    rfl
  · simp only [↓reduceIte, sem_linear, sem_empty, ofLane_one, one_mul, zero_add]
    rw [← sem_stateB true hj (by decide), ← sem_stateB true hj (by decide), ← sem_stateB true hj (by decide),
      ← sem_stateB true hj (by decide), ← sem_stateB true hj (by decide)]
    simp only [stateB, ↓reduceIte, sem_linear, sem_empty, ofLane_one, one_mul, zero_add]

/-- **Role `l` of a round-`j` row pushes `thetaPush j`.** -/
theorem s32_lane_eval (lin : Bool) {j l : Nat} (hj : lin = true ↔ j = 0) (hl : l < 25) (c : Nat → K) :
    (((stateB lin (l % 5) (l / 5)).add (column32 (l % 5 + 4) lin)).linear (25 + (l % 5 + 1) % 5) 1).build.eval c =
      thetaPush j c l := by
  rw [build_eval, sem_linear, sem_add, sem_stateB lin hj (by omega), sem_column32 lin hj, ofLane_one, one_mul]
  rfl

theorem s32_col_eval (lin : Bool) {j : Nat} (hj : lin = true ↔ j = 0) (x : Nat) (c : Nat → K) :
    (column32 x lin).build.eval c = colOf j c x := by
  rw [build_eval, sem_column32 lin hj]

theorem s32_chi_eval {k x : Nat} (hk : k < 5) (hx : x < 5) (c : Nat → K) : (chiB32 k x).build.eval c = chiQ c k x := by
  have hq : max (5 * k + (x + 1) % 5) (5 * k + (x + 2) % 5) ≠ linearKey := by unfold linearKey; omega
  rw [build_eval]
  unfold chiB32 chiQ
  by_cases h : x = 0
  · subst h
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [sem_linear, sem_quadratic _ _ _ _ _ hq, sem_linear, sem_linear, sem_empty]
    simp only [ofLane_one]; ring
  · simp only [beq_iff_eq, h, ↓reduceIte]
    rw [sem_quadratic _ _ _ _ _ hq, sem_linear, sem_linear, sem_empty]
    simp only [ofLane_one]; ring

end Pi2.Circuit

end
