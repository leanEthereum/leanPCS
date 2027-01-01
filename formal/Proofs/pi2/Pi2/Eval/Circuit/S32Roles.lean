module

public import Pi2.Eval.Circuit.S32
public import LeanPCS.Spec.Pi2.Compile.Builder

/-!
# `Pi2.Circuit.S32Roles`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.S32Roles` that `middle-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.S32Roles`), so that the runner compiles no proof module.
-/

open LeanPCS

@[expose] public section

namespace Pi2.Circuit

open Spec.Pi2 Spec.Pi2.Compile

/-- The table's cell at row cell `p` (`at32`'s inverse on `0 .. 32`). -/
def inv32 (p : Nat) : Nat := if p ≤ 14 ∨ p = 31 then p else if p = 15 then 30 else p - 1

/-- A table of 32 roles at their places: role `i` at `at32 i` (`placed32`). -/
def placedList (table : List Layout.Formula) : List Layout.Formula :=
  (List.range 32).map fun p ↦ table.getD (inv32 p) spare

/-- The state's builder at `(x, y)`: the θ row's cell, or a slice row's `χ` (`chi32`). -/
def stateB (lin : Bool) (x y : Nat) : PolyBuilder :=
    if lin then (PolyBuilder.mk []).linear (cell32 x y) 1 else chi32 x y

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

end Pi2.Circuit

end
