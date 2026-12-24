module

public import Pi2.Sound.Table
public import Pi2.Circuit
public import Security.Recursion

/-!
# Where π2's witness holds π1's stream

`streamCells`: the cells of π2's circuit's plan at a deployment and π1's setup commitment, read off the compiler's run
(`Pi2.Circuit.runFlow`, `Pi2.Circuit.runTrace`) as `Pi2.Circuit.streamOf` reads the stream: a hashed byte's eight free
bits' places (`placeOf` of the values `Trace.bitSelf`: their producers), a byte of a read never hashed its owner's
limb's place (limb `2 − q/8`, byte `q % 8`; a free value's anchor). Where each of those values sits at its place (the
evaluated `Pi2.Sound.streamOk`), these are the positions `streamOf` reads (`Pi2.Sound.streamOf_eq`). And `valueAt` (what `Pi2.Sound.Table` proves `W`'s polynomial takes on `V_m`) is
`Spec.Pi2.positionValue` (`valueAt_eq_positionValue`), the positions' values π2's extractor reads.
-/

@[expose] public section

namespace Pi2.Sound

open Finset LeanVM.Parameters Spec.Pi2 Pi2.Circuit
open Spec.Pi2.Compile (Trace)

/-- **Where a value sits**: its producer, or a free value's anchor. -/
def placeOf (F : Flow) (u : Nat) : Nat :=
  if F.producerOf u == Spec.Pi2.Compile.noneV then F.anchor.getD u Spec.Pi2.Compile.noneV else F.producerOf u

/-- **The cells of a compiler's run**: per stream byte, its eight free bits' places, or its limb's place and index. -/
def cellsOf (F : Flow) (tr : Trace) : List StreamCell :=
  let owner := freeOwner tr
  (List.range tr.hashed.size).map fun i ↦
    if tr.hashed.getD i false then
      .bits ((List.range 8).map fun j ↦ placeOf F (tr.bitSelf.getD (8 * i + j) 0))
    else
      let id := owner.getD i Spec.Pi2.Compile.noneV
      match tr.nodes.getD id default with
      | .input o _ => .limb (placeOf F ((limbsOf tr id).getD (2 - (i - o) / 8) 0)) ((i - o) % 8)
      | _ => .zero

/-- **π2's stream cells** at a deployment and π1's setup commitment: those of the compiler's run on π1's recorded
graph there. -/
def streamCells : Security.Recursion.StreamCells := fun d s ↦
  let graph := Spec.Pi1.record d.pi1Shape s
  let iv := Spec.Pi1.contractIv d.pi1Shape Security.Recursion.programIv s
  cellsOf (runFlow d.fold.rows graph iv) (runTrace d.fold.rows graph iv)

/-! ## The positions' values -/

theorem foldl_add_range {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∀ (n : ℕ) (init : M), (List.range n).foldl (fun acc k ↦ acc + f k) init = init + ∑ k ∈ range n, f k
  | 0, init => by simp
  | n + 1, init => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, foldl_add_range f n init,
      sum_range_succ, add_assoc]

theorem foldl_mul_range {M : Type} [CommMonoid M] (f : ℕ → M) :
    ∀ (n : ℕ) (init : M), (List.range n).foldl (fun acc k ↦ acc * f k) init = init * ∏ k ∈ range n, f k
  | 0, init => by simp
  | n + 1, init => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, foldl_mul_range f n init,
      prod_range_succ, mul_assoc]

/-- **`W`'s values on `V_m` are π2's extractor's** (`Spec.Pi2.positionValue`). -/
theorem valueAt_eq_positionValue (m : ℕ) (words : List K) (i : ℕ) :
    valueAt m words i = positionValue m words i := by
  unfold valueAt positionValue
  rw [foldl_add_range, zero_add]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [foldl_mul_range, one_mul]

end Pi2.Sound

/-- info: 'Pi2.Sound.valueAt_eq_positionValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.valueAt_eq_positionValue

end
