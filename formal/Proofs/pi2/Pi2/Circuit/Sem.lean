module

public import LeanPCS.Spec.Pi2.Layout
public import LeanPcs.Common.FieldLaws
public import Pi2.Eval.Circuit.Sem

/-!
# π2's compiled circuit: what a satisfying witness is

`crates/leanvm/rec_2/src/circuit/spec.rs` (`Spec.Pi2.Layout.Circuit`): `N = 2^logN` positions `i = W·row + role`
(`W = 2^logWidth`). Position `i` pulls its word `w_i` and pushes `P_i`: its own pull if its role forwards (or its row is
in no block), else its role's formula on its row's cells, plus `κ_i`; a port role is a hole, whose push goes to an
outside tag. `σ` sends each push to the pull it must equal. **Satisfied** (`Satisfied`): every push that `σ` sends
inside equals the pull there. This is the copy argument's relation on the positions (π2's PIOP, `Pi2.Piop.balanced_iff`:
every pull inside equals the push meant for it), read on `K`, where every word of the witness and every non-port formula
lives; what the ports' pushes equal (the public side) is the PIOP's.
-/

open LeanPCS

@[expose] public section

namespace Pi2.Circuit

open Spec.Field Spec.Pi2

namespace Lay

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
