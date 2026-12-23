module

public import Spec.Pi2.Layout
public import Common.FieldLaws

/-!
# π2's compiled circuit: what a satisfying witness is

`crates/leanvm/rec/src/circuit/spec.rs` (`Spec.Pi2.Layout.Circuit`): `N = 2^logN` positions `i = W·row + role`
(`W = 2^logWidth`). Position `i` pulls its word `w_i` and pushes `P_i`: its own pull if its role forwards (or its row is
in no block), else its role's formula on its row's cells, plus `κ_i`; a port role is a hole, whose push goes to an outside
tag. `σ` sends each push to the pull it must equal. **Satisfied** (`Satisfied`): every push that `σ` sends inside equals
the pull there. This is the copy argument's relation on the positions (π2's PIOP, `Pi2.Piop.balanced_iff`: every pull
inside equals the push meant for it), read on `K`, where every word of the witness and every non-port formula lives;
what the ports' pushes equal (the public side) is the PIOP's.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi2

namespace Lay

/-- `W`. -/
def width (c : Layout.Circuit) : Nat := 2 ^ c.logWidth

/-- `N`. -/
def size (c : Layout.Circuit) : Nat := 2 ^ c.logN

/-- The region of the block holding a row (`Circuit::region_of_row`), if any. -/
def regionAt (c : Layout.Circuit) (row : Nat) : Option Nat :=
  (c.blocks.find? fun b ↦ decide (b.row ≤ row ∧ row < b.row + 2 ^ b.logRows)).map (·.region)

/-- **The formula of position `i`**: its role's in its row's region, a forward in no block. -/
def formulaAt (c : Layout.Circuit) (i : Nat) : Layout.Formula :=
  match regionAt c (i / width c) with
  | none => .forward
  | some r => (c.regions.getD r default).roles.getD (i % width c) .forward

/-- `κ_i` (zero but at its listed positions). -/
def kappaAt (c : Layout.Circuit) (i : Nat) : K := ((c.kappa.find? (·.1 == i)).map (·.2)).getD 0

/-- `σ(i)`. -/
def sigmaAt (c : Layout.Circuit) (i : Nat) : Nat := c.sigma.getD i 0

/-- The cells of position `i`'s row: cell `r` is position `W·row + r`'s word. -/
def rowCells (c : Layout.Circuit) (w : Nat → K) (i : Nat) (r : Nat) : K := w (i / width c * width c + r)

/-- **The push of a non-port position** (`P_i`): its pull (a forward), or its formula on its row's cells plus `κ_i`. -/
def push (c : Layout.Circuit) (w : Nat → K) (i : Nat) : K :=
  match formulaAt c i with
  | .forward => w i
  | .expr p => p.eval (rowCells c w i) + kappaAt c i
  | .port _ => 0

/-- Position `i` is a port (a hole). -/
def IsPort (c : Layout.Circuit) (i : Nat) : Prop := ∃ limbs, formulaAt c i = .port limbs

/-- **A witness satisfies the compiled circuit**: every non-port push that `σ` sends to a position equals the pull
there. -/
def Satisfied (c : Layout.Circuit) (w : Nat → K) : Prop :=
  ∀ i < size c, ¬ IsPort c i → sigmaAt c i < size c → w (sigmaAt c i) = push c w i

end Lay

end Pi2.Circuit

end
