module

public import LeanPCS.Spec.Pi2.Layout

/-!
# `Pi2.Circuit.Sem`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.Sem` that `middle-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.Sem`), so that the runner compiles no proof module.
-/

open LeanPCS

@[expose] public section

namespace Pi2.Circuit

open Spec.Field Spec.Pi2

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

end Lay

end Pi2.Circuit

end
