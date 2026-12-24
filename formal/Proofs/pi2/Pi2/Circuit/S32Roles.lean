module

public import Pi2.Circuit.S32
public import Pi2.Circuit.Poly

/-!
# S32's rows: their roles and what they evaluate to

The roles of `keccak32/theta` (`rows32 true`), `keccak32/slice` (`rows32 false`) and `keccak32/chi` (`chiRows32`) as
lists (`s32RowList`, `s32ChiList`; the checks compare the circuit's regions with them): the table's roles (`s32RowTable`,
`s32ChiTable`) at their places, role `i` at `at32 i` (`placed32`; `getD_placed`). Their formulas' values, on the row's
cells `c` read in the table's order (`c ∘ at32`): role `l = x + 5y` of a round-`j` row pushes `thetaPush j`
(`s32_lane_eval`), role `25 + x` the column sum `colOf j` (`s32_col_eval`), role `5k + x` of a χ row `chiQ`
(`s32_chi_eval`).
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi2 Spec.Pi2.Compile

/-! ### Placement -/

/-- `at32 i` is at most `31`. -/
theorem at32_le (i : Nat) : at32 i ≤ 31 := by unfold at32; split_ifs <;> omega

/-- The table's cell at row cell `p` (`at32`'s inverse on `0 .. 32`). -/
def inv32 (p : Nat) : Nat := if p ≤ 14 ∨ p = 31 then p else if p = 15 then 30 else p - 1

theorem inv32_at32 {i : Nat} (hi : i < 32) : inv32 (at32 i) = i := by
  unfold inv32 at32; split_ifs <;> omega

/-- A table of 32 roles at their places: role `i` at `at32 i` (`placed32`). -/
def placedList (table : List Layout.Formula) : List Layout.Formula :=
  (List.range 32).map fun p ↦ table.getD (inv32 p) spare

theorem placedList_ne (table : List Layout.Formula) : placedList table ≠ [] := by simp [placedList]

theorem getD_placed (table : List Layout.Formula) {i : Nat} (hi : i < 32) (d : Layout.Formula) :
    (placedList table).getD (at32 i) d = table.getD i spare := by
  have h := Nat.lt_succ_of_le (at32_le i)
  unfold placedList
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, Option.map_some, Option.getD_some,
    inv32_at32 hi]

/-! ### The roles -/

/-- The state's builder at `(x, y)`: the θ row's cell, or a slice row's `χ` (`chi32`). -/
def stateB (lin : Bool) (x y : Nat) : PolyBuilder := if lin then (PolyBuilder.mk []).linear (cell32 x y) 1 else chi32 x y

/-- Role `x + 5y` of a θ (`lin`) or slice row. -/
def laneRole (lin : Bool) (x y : Nat) : Layout.Formula :=
  expr (((stateB lin x y).add (column32 (x + 4) lin)).linear (at32 (25 + (x + 1) % 5)) 1)

/-- The table of a θ (`lin`) or slice row (`rows32` before `placed32`): lanes `x + 5y`, the column sums, two spares. -/
def s32RowTable (lin : Bool) : List Layout.Formula :=
  (List.range 25).map (fun l ↦ laneRole lin (l % 5) (l / 5)) ++ (List.range 5).map (fun x ↦ expr (column32 x lin)) ++
    [spare, spare]

/-- **The roles of a θ (`lin`) or slice row** (`rows32`). -/
def s32RowList (lin : Bool) : List Layout.Formula := placedList (s32RowTable lin)

/-- χ's builder at table role `5k + x` (`chiRows32`). -/
def chiB32 (k x : Nat) : PolyBuilder :=
  let p := (PolyBuilder.mk []).linear (at32 (5 * k + x)) 1 |>.linear (at32 (5 * k + (x + 2) % 5)) 1
    |>.quadratic (at32 (5 * k + (x + 1) % 5)) (at32 (5 * k + (x + 2) % 5)) 1
  if x == 0 then p.linear (at32 (25 + k)) 1 else p

/-- The table of a χ row (`chiRows32` before `placed32`). -/
def s32ChiTable : List Layout.Formula :=
  (List.range 25).map (fun i ↦ expr (chiB32 (i / 5) (i % 5))) ++ List.replicate 7 spare

/-- **The roles of a χ row** (`chiRows32`). -/
def s32ChiList : List Layout.Formula := placedList s32ChiTable

/-- S32's row list of roles is not empty. -/
theorem s32RowList_ne (lin : Bool) : s32RowList lin ≠ [] := placedList_ne _
/-- S32's χ list of roles is not empty. -/
theorem s32ChiList_ne : s32ChiList ≠ [] := placedList_ne _

/-- The S32 row's role at lane `l`'s place is that lane's role. -/
theorem s32Row_lane (lin : Bool) {l : Nat} (hl : l < 25) :
    (s32RowList lin).getD (at32 l) .forward = laneRole lin (l % 5) (l / 5) := by
  unfold s32RowList
  rw [getD_placed _ (by omega)]
  unfold s32RowTable
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hl)]
  simp [hl]

/-- The S32 row's role `25 + x` is the column formula of `x`. -/
theorem s32Row_col (lin : Bool) {x : Nat} (hx : x < 5) :
    (s32RowList lin).getD (at32 (25 + x)) .forward = expr (column32 x lin) := by
  unfold s32RowList
  rw [getD_placed _ (by omega)]
  unfold s32RowTable
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using hx)]
  simp [hx]

/-- The S32 χ row's role `5k + x` is the formula `chiB32 k x`. -/
theorem s32Chi_role {k x : Nat} (hk : k < 5) (hx : x < 5) :
    s32ChiList.getD (at32 (5 * k + x)) .forward = expr (chiB32 k x) := by
  have h : 5 * k + x < 25 := by omega
  unfold s32ChiList
  rw [getD_placed _ (by omega)]
  unfold s32ChiTable
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
  simp only [List.getElem?_map, List.getElem?_range h, Option.map_some, Option.getD_some]
  rw [show (5 * k + x) / 5 = k by omega, show (5 * k + x) % 5 = x by omega]

/-! ### The builders' values, on the row's cells `c` read in the table's order -/

theorem sem_chi32 {x y : Nat} (c : Nat → K) : (chi32 x y).sem c = chi32v (fun i ↦ c (at32 i)) x y := by
  have hq : max (cell32 (x % 5 + 1) y) (cell32 (x % 5 + 2) y) ≠ linearKey := by
    have := at32_le ((x % 5 + 1) % 5 + 5 * y); have := at32_le ((x % 5 + 2) % 5 + 5 * y)
    unfold linearKey cell32; omega
  unfold chi32 chi32v cell32
  simp only [Nat.mod_mod, Nat.mod_add_mod]
  by_cases h : x % 5 = 0 ∧ y = 0
  · rw [ite_eq_left (by simpa using h), ite_eq_left h, sem_linear, sem_quadratic _ _ _ _ _ (by unfold cell32 at hq; simpa using hq),
      sem_linear, sem_linear, sem_empty]
    simp only [ofLane_one]; ring
  · rw [ite_eq_right (by simpa using h), ite_eq_right h, sem_quadratic _ _ _ _ _ (by unfold cell32 at hq; simpa using hq),
      sem_linear, sem_linear, sem_empty]
    simp only [ofLane_one]; ring

theorem sem_stateB (lin : Bool) {j x y : Nat} (hj : lin = true ↔ j = 0) (c : Nat → K) :
    (stateB lin x y).sem c = stateOf j (fun i ↦ c (at32 i)) x y := by
  unfold stateB stateOf
  cases lin
  · rw [ite_eq_right (by simp), ite_eq_right (by simpa using hj), sem_chi32]
  · rw [ite_eq_left rfl, ite_eq_left (hj.mp rfl), sem_linear, sem_empty, ofLane_one, one_mul, zero_add]; rfl

theorem sem_column32 (lin : Bool) {j : Nat} (hj : lin = true ↔ j = 0) (x : Nat) (c : Nat → K) :
    (column32 x lin).sem c = colOf j (fun i ↦ c (at32 i)) x := by
  unfold column32 colOf
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases lin
  · simp only [Bool.false_eq_true, ↓reduceIte, sem_add, sem_empty, zero_add]
    rw [← sem_stateB false hj, ← sem_stateB false hj, ← sem_stateB false hj, ← sem_stateB false hj,
      ← sem_stateB false hj]
    rfl
  · simp only [↓reduceIte, sem_linear, sem_empty, ofLane_one, one_mul, zero_add]
    rw [← sem_stateB true hj, ← sem_stateB true hj, ← sem_stateB true hj, ← sem_stateB true hj,
      ← sem_stateB true hj]
    simp only [stateB, ↓reduceIte, sem_linear, sem_empty, ofLane_one, one_mul, zero_add]

/-- **Role `l` of a round-`j` row pushes `thetaPush j`.** -/
theorem s32_lane_eval (lin : Bool) {j l : Nat} (hj : lin = true ↔ j = 0) (c : Nat → K) :
    (((stateB lin (l % 5) (l / 5)).add (column32 (l % 5 + 4) lin)).linear (at32 (25 + (l % 5 + 1) % 5)) 1).build.eval c =
      thetaPush j (fun i ↦ c (at32 i)) l := by
  rw [build_eval, sem_linear, sem_add, sem_stateB lin hj, sem_column32 lin hj, ofLane_one, one_mul]
  rfl

/-- The column formula of an S32 round evaluates to the column sum `colOf j`. -/
theorem s32_col_eval (lin : Bool) {j : Nat} (hj : lin = true ↔ j = 0) (x : Nat) (c : Nat → K) :
    (column32 x lin).build.eval c = colOf j (fun i ↦ c (at32 i)) x := by
  rw [build_eval, sem_column32 lin hj]

/-- The χ formula of S32 evaluates to `chiQ` on the row's cells. -/
theorem s32_chi_eval {k x : Nat} (c : Nat → K) :
    (chiB32 k x).build.eval c = chiQ (fun i ↦ c (at32 i)) k x := by
  have hq : max (at32 (5 * k + (x + 1) % 5)) (at32 (5 * k + (x + 2) % 5)) ≠ linearKey := by
    have := at32_le (5 * k + (x + 1) % 5); have := at32_le (5 * k + (x + 2) % 5); unfold linearKey; omega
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
