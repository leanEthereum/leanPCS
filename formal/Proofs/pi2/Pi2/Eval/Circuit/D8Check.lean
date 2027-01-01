module

public import Pi2.Eval.Circuit.Rounds
public import Pi2.Eval.Circuit.Rows
public import LeanPCS.Spec.Pi2.Compile.Builder
public import LeanPCS.Spec.Pi2.Compile.Keccak

/-!
# `Pi2.Circuit.D8Check`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.D8Check` that `middle-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.D8Check`), so that the runner compiles no proof module.
-/

open LeanPCS

@[expose] public section

namespace Pi2.Circuit

open Spec.Field Spec.Pi2 Spec.Pi2.Compile Lay

/-- **A D8t Keccak-f instance**: its Θ and Χ rows (final row numbers) and the last round's planes made. -/
structure D8Inst where
  theta : Array Nat
  chi : Array Nat
  planes : Nat
  deriving Inhabited

namespace D8Inst

/-- Θ row `(x, z)` of round `j`'s first position. -/
def th (I : D8Inst) (j x z : Nat) : Nat := I.theta.getD (320 * j + 64 * x + z) 0 * 8

/-- Χ row `(y, z)` of round `j`'s first position. -/
def ch (I : D8Inst) (j y z : Nat) : Nat := I.chi.getD (320 * j + 64 * y + z) 0 * 8

/-- Round `j`'s Χ rows of plane `y` are made. -/
def made (I : D8Inst) (j y : Nat) : Bool := decide (j < 23) || decide (y < I.planes)

end D8Inst

/-- D8t's Θ roles (`D8::new`'s `keccak8/theta`): `b_y = c_y + c_7`, the column sum twice, a spare. -/
def d8ThetaList : List Layout.Formula :=
  [expr ((PolyBuilder.mk []).linear 0 1 |>.linear 7 1), expr ((PolyBuilder.mk []).linear 1 1 |>.linear 7 1),
    expr ((PolyBuilder.mk []).linear 2 1 |>.linear 7 1), expr ((PolyBuilder.mk []).linear 3 1 |>.linear 7 1),
    expr ((PolyBuilder.mk []).linear 4 1 |>.linear 7 1),
    expr ((List.range 5).foldl (fun p y ↦ p.linear y 1) (PolyBuilder.mk [])),
    expr ((List.range 5).foldl (fun p y ↦ p.linear y 1) (PolyBuilder.mk [])), spare]

/-- D8t's Χ roles (`keccak8/chi`): `χ_0 + c_7`, `χ_1 .. χ_4`, a D slot `c_5 + c_6`, a spare, a forward. -/
def d8ChiList : List Layout.Formula :=
  [expr ((PolyBuilder.mk []).linear 0 1 |>.linear 2 1 |>.quadratic 1 2 1 |>.linear 7 1),
    expr (chi8 1), expr (chi8 2), expr (chi8 3), expr (chi8 4), dUnit 5, spare, .forward]

/-- A D slot's formula: `c_s + c_(s+1)`. -/
def dPoly (s : Nat) : Layout.Poly := ((PolyBuilder.mk []).linear s 1 |>.linear (s + 1) 1).build

/-- A constant slot's formula. -/
def constPoly (k : K) : Layout.Poly := ⟨[], [], k⟩

/-- The lane ρπ brings to cell `x'` of a plane-`y` row, and its slice offset. -/
def srcLane (x' y : Nat) : Nat :=
  (3 * ((x' + 5 * y) / 5) + (x' + 5 * y) % 5) % 5 + 5 * ((x' + 5 * y) % 5)
def srcSlice (x' y z : Nat) : Nat := (z + 64 - rho (srcLane x' y)) % 64

section Checks

variable (c : Layout.Circuit) (F : Flow) (I : D8Inst)

/-- **Θ row `(x, z)` of round `j`**: D8t's Θ region; cells 0–4 and 7 placed; for `j ≥ 1` cell `y` holds round `j − 1`'s
Χ push of lane `(x, y)`; cell 7 a D slot's push, whose cells hold the column sums. -/
def d8ThetaOk (j x z : Nat) : Bool :=
  let q := I.th j x z
  decide (q + 8 ≤ size c) && rowRoles c q == d8ThetaList &&
    [0, 1, 2, 3, 4, 7].all (fun r ↦ F.cellAt (q + r) != noneV) &&
    (j == 0 || (List.range 5).all fun y ↦ F.producerOf (F.cellAt (q + y)) == I.ch (j - 1) y z + x) &&
    (let p := F.producerOf (F.cellAt (q + 7))
     decide (p + 1 < size c) && decide (p % 8 + 1 < 8) && formulaAt c p == .expr (dPoly (p % 8)) &&
      F.cellAt p != noneV && F.cellAt (p + 1) != noneV &&
      F.producerOf (F.cellAt p) == I.th j ((x + 4) % 5) z + 5 &&
      F.producerOf (F.cellAt (p + 1)) == I.th j ((x + 1) % 5) ((z + 63) % 64) + 6)

/-- **Χ row `(y, z)` of round `j`**: D8t's Χ region; cell `x'` holds Θ's `b` push of the lane ρπ brings; cell 7 a
constant slot's push, ι's bit at plane 0, else `0`. -/
def d8ChiOk (j y z : Nat) : Bool :=
  let q := I.ch j y z
  decide (q + 8 ≤ size c) && rowRoles c q == d8ChiList &&
    (List.range 5).all (fun x' ↦ F.cellAt (q + x') != noneV &&
      F.producerOf (F.cellAt (q + x')) ==
        I.th j (srcLane x' y % 5) (srcSlice x' y z) + srcLane x' y / 5) &&
    F.cellAt (q + 7) != noneV &&
    (let p := F.producerOf (F.cellAt (q + 7))
     decide (p < size c) && formulaAt c p == .expr (constPoly (if y = 0 then rcBit j z else 0)))

/-- **The instance check**: rows of 8, a constant-free circuit, every Θ row and every Χ row made. -/
def d8InstOk : Bool :=
  c.logWidth == 3 && c.kappa.isEmpty && decide (1 ≤ I.planes) && decide (I.planes ≤ 5) &&
    allFrom (fun j ↦ allFrom (fun x ↦ allFrom (fun z ↦ d8ThetaOk c F I j x z) 0 64) 0 5) 0 24 &&
    allFrom (fun j ↦ allFrom (fun y ↦ !(I.made j y) || allFrom (fun z ↦ d8ChiOk c F I j y z) 0 64) 0 5) 0 24

end Checks

end Pi2.Circuit

end
