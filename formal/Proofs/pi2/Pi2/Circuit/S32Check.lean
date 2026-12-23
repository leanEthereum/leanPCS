module

public import Pi2.Circuit.S32Roles
public import Pi2.Circuit.D8Check

/-!
# S32's Keccak-f instances in the compiled circuit

An S32 Keccak-f instance (`S32Inst`): its round rows (`24 · 64`: round `j`'s slice `z` at `64j + z`, the θ row for
`j = 0`, a slice row after) and its χ rows, as final row numbers. `s32InstOk`, an evaluable check against the circuit
and a flow, asks that the rows have S32's regions and that every cell they read holds the value `keccak32.rs` places
there, named by its producer: cell `25 + x` the previous slice's column push, cell 30 (slice rows) a constant slot's push
(ι), the lanes round `j − 1`'s pushes at the lanes ρπ sends there; the χ rows' cells round 23's pushes and ι. Then on
any satisfying witness (`s32_inst_keccakF`), the χ rows push `keccakF1600` of the state the θ rows hold.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakGkr Spec.Pi2 Spec.Pi2.Compile Lay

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

/-- **Round `j`'s row of slice `z`**: S32's θ (`j = 0`) or slice region; the cells it reads placed; cell `25 + x` the
previous slice's push at `25 + x`; for `j ≥ 1` cell 30 ι's constant and lane `x' + 5y'` round `j − 1`'s push of the
lane ρπ brings. -/
def s32RowOk (j z : Nat) : Bool :=
  let q := I.rw j z
  decide (q + 32 ≤ size c) && rowRoles c q == s32RowList (j == 0) &&
    (List.range 30).all (fun r ↦ F.cellAt (q + r) != noneV) &&
    (List.range 5).all (fun x ↦ F.producerOf (F.cellAt (q + 25 + x)) == I.rw j ((z + 63) % 64) + 25 + x) &&
    (j == 0 ||
      (F.cellAt (q + 30) != noneV &&
        (let p := F.producerOf (F.cellAt (q + 30))
         decide (p < size c) && formulaAt c p == .expr (constPoly (rcBit (j - 1) z))) &&
        (List.range 25).all fun l ↦
          F.producerOf (F.cellAt (q + l)) == I.rw (j - 1) (srcSlice (l % 5) (l / 5) z) + srcLane (l % 5) (l / 5)))

/-- **The χ row of (plane `y`, slice `z`)**: S32's χ region; its plane-row `k`'s cells round 23's pushes of the lanes
ρπ brings, cell `25 + k` ι's constant. -/
def s32ChiOk (y z : Nat) : Bool :=
  let q := I.cq y z
  let k := (planeRow y z).2
  decide (q + 32 ≤ size c) && rowRoles c q == s32ChiList &&
    (List.range 5).all (fun x' ↦ F.cellAt (q + 5 * k + x') != noneV &&
      F.producerOf (F.cellAt (q + 5 * k + x')) == I.rw 23 (srcSlice x' y z) + srcLane x' y) &&
    F.cellAt (q + 25 + k) != noneV &&
    (let p := F.producerOf (F.cellAt (q + 25 + k))
     decide (p < size c) && formulaAt c p == .expr (constPoly (if y = 0 then rcBit 23 z else 0)))

/-- **The instance check**: rows of 32, a constant-free circuit, every round row and every χ row made. -/
def s32InstOk : Bool :=
  c.logWidth == 5 && c.kappa.isEmpty && decide (1 ≤ I.planes) && decide (I.planes ≤ 5) &&
    allFrom (fun j ↦ allFrom (fun z ↦ s32RowOk c F I j z) 0 64) 0 24 &&
    allFrom (fun y ↦ allFrom (fun z ↦ s32ChiOk c F I y z) 0 64) 0 I.planes

end Checks

end Pi2.Circuit

end
