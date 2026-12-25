/-
  LeanVM.Protocol.EndToEnd.Front.LayoutStack

  The verifier's `stack_offsets` and `Placement::stack_point` as statements about sorted
  lists and cube points: the order is the stable sort by size, the offsets are prefix sums of the
  heights in that order, and a placed point is the claim's point between the bits of its index.
-/

module

import LeanVM.Protocol.EndToEnd.Front.LayoutArith
public import LeanVM.Protocol.EndToEnd.Claims

/-!
# `stack_offsets` and `stack_point`

Facts about the transcriptions of `crates/verifier/src/multilinear.rs` at leanVM `40f877dc`
(`Placement`, `stack_offsets`, `selector_point`), in the form the layout correspondence uses:

* `stackOffsets_eq`: the order of `stack_offsets`, sorted by "larger first, ties by index", is
  the *stable* sort of the indices by size (`mergeSort_range_stackLe`), and the offsets are the
  prefix sums of the heights in that order (`placeFold_getElem?`, `placeFold_snd`);
* `stackPoint_aligned`, `stackPoint_slice`: a placed point is the claim's point followed by the
  bits of the index above the window, the slot bits below the window for a slice placement.
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Protocol.Verifier List

@[expose] public section

/-! ## The order of `stack_offsets` -/

/-! ## Placed points -/

/-- Dropping the low `v` coordinates of the cube point of `n` leaves the cube point of
`n / 2 ^ v`. -/
theorem drop_boolPoint (μ v n : ℕ) :
    (boolPoint μ n).drop v = boolPoint (μ - v) (n / 2 ^ v) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_drop, getElem_boolPoint, Nat.testBit_div_two_pow]
  rw [Nat.add_comm]

/-- The low `k` coordinates of the cube point of `n`. -/
theorem take_boolPoint (μ k n : ℕ) (hk : k ≤ μ) :
    (boolPoint μ n).take k = boolPoint k n := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.getElem_take, getElem_boolPoint]

/-- The cube point of `n` on `k` coordinates depends only on `n % 2 ^ k`. -/
theorem boolPoint_mod (k n : ℕ) : boolPoint k (n % 2 ^ k) = boolPoint k n := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [getElem_boolPoint, Nat.testBit_mod_two_pow]
  simp only [length_boolPoint] at h1
  simp [h1]

end
end LeanVM.Protocol.EndToEnd.Front
