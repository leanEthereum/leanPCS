module

public import Pi2.Circuit.Flow

/-!
# π2's compiled circuit: rows and their roles

A row's roles (`rowRoles`: its block's region's, none outside the blocks), the formula at a position of a row whose
roles are known (`formulaAt_row`), its cells (`rowCells_row`), the push of an expression slot in a constant-free
circuit (`push_expr`), and a placement's word as its value's producer's push (`cell_push`).
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi2 Spec.Pi2.Compile Lay

/-- The roles of the row holding position `q`: its region's, none in no block. -/
def rowRoles (c : Layout.Circuit) (q : Nat) : List Layout.Formula :=
  match regionAt c (q / width c) with
  | none => []
  | some r => (c.regions.getD r default).roles

/-- A circuit's row width is positive. -/
theorem width_pos (c : Layout.Circuit) : 0 < width c := Nat.two_pow_pos _

theorem row_div {c : Layout.Circuit} {q r : Nat} (hq : q % width c = 0) (hr : r < width c) :
    (q + r) / width c = q / width c := by
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hq
  rw [Nat.mul_add_div (width_pos c), Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_div_cancel_left _ (width_pos c)]

/-- **The formula at a position of a row with known roles.** -/
theorem formulaAt_row {c : Layout.Circuit} {q r : Nat} {roles : List Layout.Formula} (hq : q % width c = 0)
    (hr : r < width c) (h : rowRoles c q = roles) (hne : roles ≠ []) :
    formulaAt c (q + r) = roles.getD r .forward := by
  have hdiv : (q + r) / width c = q / width c := row_div hq hr
  have hmod : (q + r) % width c = r := by
    rw [Nat.add_mod, hq, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  unfold formulaAt
  unfold rowRoles at h
  rw [hdiv, hmod]
  split
  · rename_i hn; rw [hn] at h; exact absurd h.symm hne
  · rename_i r' hr'; rw [hr'] at h; dsimp only at h; rw [h]

/-- The cells of a position of a row. -/
theorem rowCells_row {c : Layout.Circuit} {w : Nat → K} {q r : Nat} (hq : q % width c = 0) (hr : r < width c) :
    rowCells c w (q + r) = fun i ↦ w (q + i) := by
  have hdiv : (q + r) / width c * width c = q := by
    rw [row_div hq hr, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hq)]
  funext i
  unfold rowCells
  rw [hdiv]

/-- The cells of a position, its row's start `q − q mod W`. -/
theorem rowCells_eq (c : Layout.Circuit) (w : Nat → K) (q : Nat) :
    rowCells c w q = fun i ↦ w (q - q % width c + i) := by
  funext i
  unfold rowCells
  have := Nat.mod_add_div q (width c)
  have e : q / width c * width c = q - q % width c := by rw [Nat.mul_comm]; omega
  rw [e]

/-- **An expression slot's push** in a constant-free circuit: its formula on its row's cells. -/
theorem push_expr {c : Layout.Circuit} {w : Nat → K} {q : Nat} {P : Layout.Poly} (h : formulaAt c q = .expr P)
    (hk : c.kappa = []) : push c w q = P.eval (rowCells c w q) := by
  unfold push
  rw [h]
  dsimp only
  have : kappaAt c q = 0 := by unfold kappaAt; rw [hk]; rfl
  rw [this, add_zero]

namespace Flow

variable (c : Layout.Circuit) (F : Flow)

/-- **A placement's word is its value's producer's push** on a satisfying witness. -/
theorem cell_push (hok : F.ok c = true) {w : Nat → K} (hw : Satisfied c w) {q : Nat} (hq : q < size c)
    (hu : F.cellAt q ≠ noneV) (hp : F.producerOf (F.cellAt q) ≠ noneV) :
    w q = push c w (F.producerOf (F.cellAt q)) := by
  rw [F.val_holds c hok hw q hq hu]
  unfold val
  rw [ite_eq_right (by simpa using hp)]

end Flow

end Pi2.Circuit

end
