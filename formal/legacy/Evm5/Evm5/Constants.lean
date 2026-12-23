-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- `formal/Implementation/Constants.lean` for v5z's constants.
import Evm5.Tau
import Evm5.Blocks
import Evm5.Formula
import Implementation.Constants

/-!
# v5z's graph's constants are the Statement's

The constants v5z's graph carries (`Evm5/Graph.lean`, written by the Rust: `tau`, `pinPoints`, `pinWeights`,
`gamma` (`γ`; the contract uses `γ + 1`), `y3`, `e0`, `e1`, `scale`) are the elements `formal/Statement5` computes (`rowsVanishing5 23`, `pinPoints5`,
`pinWeights5`, `point (2^23)`, `y3`, `limbCoordinates`): the words by kernel evaluation (`tau_lanes` through
`Tau.lean`'s elimination steps, `pinPoints_lanes`, `gamma_lane`), the inverses (the pins' weights, the limb
coordinates and their scale) by their defining products (`mulE` evaluated; the limb coordinates are today's
`extension` swapped, `Implementation.elem_y0`, `elem_y1`, `elem_scale`), and the constants `λ_k v_k` of the anchors
of `1` and `3` (`elem_pinConst`).
-/

set_option linter.unusedSectionVars false

namespace Evm5

open LeanVM.Parameters LeanVM.Protocol PcsQuotient PcsQuotient.Domain PcsQuotient5 Implementation

local notation "EL" => elem limbsEquiv

/-! ## The rows' polynomial -/

/-- **`rowsVanishing5 23`'s words** are the graph's `tau` (`Tau.lean`: the elimination, step by step). -/
theorem tau_lanes : (rowsVanishing5 23).map K.lane = Evm5.Emitted.tau.map Nat.toUInt64 := by
  rw [Tau.rowsVanishing5_23_lanes]
  decide +kernel

theorem tau_small : ∀ x ∈ Evm5.Emitted.tau, x < 2 ^ 64 := by decide +kernel

theorem elem_tau (k : ℕ) : EL (Evm5.Emitted.tau.getD k 0) = ofK ((rowsVanishing5 23).getD k 0) :=
  elem_list tau_lanes tau_small k

/-! ## `γ` -/

theorem gamma_lane : [point (2 ^ 23) + 1].map K.lane = [Evm5.Emitted.gamma ^^^ 1].map Nat.toUInt64 := by
  decide +kernel

/-- **The shifted offset** `γ + 1` the copy slot's `ṽ`-cell is labelled with: the graph's constant is its `gamma`
(`point(2^23)`) plus one. -/
theorem elem_gamma : EL (Evm5.Emitted.gamma ^^^ 1) = gamma5 23 := by
  have h := elem_list gamma_lane (by decide +kernel) 0
  simpa [gamma5] using h

/-! ## The pins -/

/-- **v5z's pins' points** are the graph's (kernel evaluation of `point (2k + 1)`). -/
theorem pinPoints_lanes : pinPoints5.map K.lane = Evm5.Emitted.pinPoints.map Nat.toUInt64 := by
  decide +kernel

theorem pinPoints_small : ∀ x ∈ Evm5.Emitted.pinPoints, x < 2 ^ 64 := by decide +kernel

theorem elem_pinPoint (k : ℕ) : EL (Evm5.Emitted.pinPoints.getD k 0) = ofK (pinPoints5.getD k 0) :=
  elem_list pinPoints_lanes pinPoints_small k

theorem pinPoints5_length : pinPoints5.length = 11 := by
  simp [pinPoints5, publicRows, publicWords]

/-- `Π_(j ≠ k) (p_k + p_j)` on the graph's words. -/
def pinProd (k : ℕ) : ℕ :=
  (List.range 11).foldl (fun acc j ↦ if j = k then acc else
    mulE acc (Evm5.Emitted.pinPoints.getD k 0 ^^^ Evm5.Emitted.pinPoints.getD j 0)) 1

/-- **The graph's pin weights invert the products** (`mulE` evaluated in the kernel). -/
theorem pinWeights_mul : ∀ k < 11, mulE (Evm5.Emitted.pinWeights.getD k 0) (pinProd k) = 1 := by
  decide +kernel

theorem fold_pinProd (k : ℕ) : ∀ (l : List ℕ) (a : K) (n : ℕ), ofK a = EL n →
    ofK (l.foldl (fun acc j ↦ if j = k then acc else
        acc * (pinPoints5.getD k 0 + pinPoints5.getD j 0)) a) =
      EL (l.foldl (fun acc j ↦ if j = k then acc else
        mulE acc (Evm5.Emitted.pinPoints.getD k 0 ^^^ Evm5.Emitted.pinPoints.getD j 0)) n)
  | [], _, _, h => h
  | j :: l, a, n, h => by
    simp only [List.foldl_cons]
    apply fold_pinProd k l
    split_ifs
    · exact h
    · rw [Implementation.ofK_mul, Implementation.ofK_add, h, elem_mulE isF192_primitives, elem_xor isF192_primitives, elem_pinPoint,
        elem_pinPoint]

theorem pinWeights_getD (k : ℕ) (hk : k < 11) :
    pinWeights5.getD k 0 = ((List.range 11).foldl (fun acc j ↦ if j = k then acc else
        acc * (pinPoints5.getD k 0 + pinPoints5.getD j 0)) 1)⁻¹ := by
  simp [pinWeights5, List.getD_eq_getElem?_getD, hk, publicRows, publicWords]

/-- **v5z's pins' Lagrange weights** are the graph's. -/
theorem elem_pinWeight (k : ℕ) (hk : k < 11) :
    EL (Evm5.Emitted.pinWeights.getD k 0) = ofK (pinWeights5.getD k 0) := by
  have hp : ofK ((List.range 11).foldl (fun acc j ↦ if j = k then acc else
        acc * (pinPoints5.getD k 0 + pinPoints5.getD j 0)) 1) = EL (pinProd k) :=
    fold_pinProd k _ 1 1 (by rw [Implementation.ofK_one, elem_one isF192_primitives])
  have h1 : EL (Evm5.Emitted.pinWeights.getD k 0) * EL (pinProd k) = 1 := by
    rw [← elem_mulE isF192_primitives, pinWeights_mul k hk, elem_one isF192_primitives]
  have hinv : ∀ x : K, ofK x⁻¹ = (ofK x)⁻¹ := fun x => map_inv₀ (algebraMap K E) x
  rw [pinWeights_getD k hk, hinv, hp]
  exact eq_inv_of_mul_eq_one_left h1

/-- The constants of anchors `9` and `10`, `λ_k · v_k`, are the graph's. -/
theorem elem_pinConst (k : ℕ) (hk : 9 ≤ k ∧ k < 11) :
    EL (mulE (Evm5.Emitted.pinWeights.getD k 0) (if k = 9 then 1 else 3)) =
      ofK (pinWeights5.getD k 0 * anchorValues [] k) := by
  rw [elem_mulE isF192_primitives, elem_pinWeight k (by omega), Implementation.ofK_mul]
  congr 1
  obtain ⟨h9, h11⟩ := hk
  rcases (by omega : k = 9 ∨ k = 10) with rfl | rfl
  · simp [anchorValues, publicWords, elem_one isF192_primitives]
  · simp [anchorValues, publicWords, elem_three]

/-! ## `Y³` and the limb coordinates -/

theorem y3_eq : Evm5.Emitted.y3 = 1 ^^^ B64 := by decide

/-- `y3()`: `Y³ = Y + 1`. -/
theorem elem_y3 : EL Evm5.Emitted.y3 = PcsQuotient5.y3 := by
  rw [y3_eq, elem_1B64, PcsQuotient5.y3, add_comm]

/-- `limb_coordinates()`: `Y² / (1 + Y²)` (today's `extension().1.2`). -/
theorem elem_e0 : EL Evm5.Emitted.e0 = limbCoordinates.1.1 := by
  rw [show Evm5.Emitted.e0 = Implementation.Emitted.y1 from rfl, elem_y1]
  rfl

/-- `limb_coordinates()`: `Y / (1 + Y)` (today's `extension().1.1`). -/
theorem elem_e1 : EL Evm5.Emitted.e1 = limbCoordinates.1.2 := by
  rw [show Evm5.Emitted.e1 = Implementation.Emitted.y0 from rfl, elem_y0]
  rfl

/-- `limb_coordinates()`: `1 / ((1 + Y) (1 + Y²))` (today's `extension().2`). -/
theorem elem_scale5 : EL Evm5.Emitted.scale = limbCoordinates.2 := by
  rw [show Evm5.Emitted.scale = Implementation.Emitted.scale from rfl, elem_scale]
  rfl

end Evm5
