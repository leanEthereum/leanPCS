module

public import Pi2.Eval.Circuit.D8Check
public import Pi2.Eval.Circuit.S32Roles

/-!
# `Pi2.Circuit.S32Check`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.S32Check` that `pi2-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.S32Check`), so that the runner compiles no proof module.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters LeanVM.Semantics Spec.Pi2 Spec.Pi2.Compile Lay

/-- **An S32 Keccak-f instance**: its round rows and χ rows (final row numbers) and the last round's planes made. -/
structure S32Inst where
  rows : Array Nat
  chi : Array Nat
  planes : Nat
  deriving Inhabited

namespace S32Inst

/-- Round `j`'s row of slice `z`'s first position. -/
def rw (I : S32Inst) (j z : Nat) : Nat := I.rows.getD (64 * j + z) 0 * 32

/-- The χ row holding (plane `y`, slice `z`)'s first position. -/
def cq (I : S32Inst) (y z : Nat) : Nat := I.chi.getD (planeRow y z).1 0 * 32

end S32Inst

section Checks

variable (c : Layout.Circuit) (F : Flow) (I : S32Inst)

/-- **Round `j`'s row of slice `z`**: S32's θ (`j = 0`) or slice region; the table cells `0 .. 30` it reads placed;
cell `25 + x` the previous slice's push at `25 + x`; for `j ≥ 1` cell 30 ι's constant and lane `x' + 5y'` round
`j − 1`'s push of the lane ρπ brings. -/
def s32RowOk (j z : Nat) : Bool :=
  let q := I.rw j z
  decide (q + 32 ≤ size c) && rowRoles c q == s32RowList (j == 0) &&
    (List.range 30).all (fun r ↦ F.cellAt (q + at32 r) != noneV) &&
    (List.range 5).all (fun x ↦
      F.producerOf (F.cellAt (q + at32 (25 + x))) == I.rw j ((z + 63) % 64) + at32 (25 + x)) &&
    (j == 0 ||
      (F.cellAt (q + at32 30) != noneV &&
        (let p := F.producerOf (F.cellAt (q + at32 30))
         decide (p < size c) && formulaAt c p == .expr (constPoly (rcBit (j - 1) z))) &&
        (List.range 25).all fun l ↦
          F.producerOf (F.cellAt (q + at32 l)) ==
            I.rw (j - 1) (srcSlice (l % 5) (l / 5) z) + at32 (srcLane (l % 5) (l / 5))))

/-- **The χ row of (plane `y`, slice `z`)**: S32's χ region; its plane-row `k`'s cells round 23's pushes of the lanes
ρπ brings, cell `25 + k` ι's constant. -/
def s32ChiOk (y z : Nat) : Bool :=
  let q := I.cq y z
  let k := (planeRow y z).2
  decide (q + 32 ≤ size c) && rowRoles c q == s32ChiList &&
    (List.range 5).all (fun x' ↦ F.cellAt (q + at32 (5 * k + x')) != noneV &&
      F.producerOf (F.cellAt (q + at32 (5 * k + x'))) == I.rw 23 (srcSlice x' y z) + at32 (srcLane x' y)) &&
    F.cellAt (q + at32 (25 + k)) != noneV &&
    (let p := F.producerOf (F.cellAt (q + at32 (25 + k)))
     decide (p < size c) && formulaAt c p == .expr (constPoly (if y = 0 then rcBit 23 z else 0)))

/-- **The instance check**: rows of 32, a constant-free circuit, every round row and every χ row made. -/
def s32InstOk : Bool :=
  c.logWidth == 5 && c.kappa.isEmpty && decide (1 ≤ I.planes) && decide (I.planes ≤ 5) &&
    allFrom (fun j ↦ allFrom (fun z ↦ s32RowOk c F I j z) 0 64) 0 24 &&
    allFrom (fun y ↦ allFrom (fun z ↦ s32ChiOk c F I y z) 0 64) 0 I.planes

end Checks

end Pi2.Circuit

end
