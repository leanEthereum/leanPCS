/-
  LeanPcs.Protocol.EndToEnd.Front.LayoutStack

  The cube point of an index under taking and dropping coordinates.
-/

module

import LeanPcs.Protocol.EndToEnd.Front.LayoutArith
public import LeanPcs.Protocol.EndToEnd.Claims

/-!
# Slices of a cube point

* `drop_boolPoint`: dropping the low `v` coordinates of the cube point of `n` leaves the cube point
  of `n / 2 ^ v`;
* `take_boolPoint`: the low `k` coordinates of the cube point of `n`;
* `boolPoint_mod`: the cube point of `n` on `k` coordinates depends only on `n % 2 ^ k`.
-/

namespace LeanPcs.Protocol.EndToEnd.Front

open Spec.Field LeanPcs.Protocol.Verifier List

@[expose] public section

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
end LeanPcs.Protocol.EndToEnd.Front
