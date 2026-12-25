-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Spec.Membership.Half
public import Base.Field.KernelMul

/-!
# The rows' polynomial's coefficients, by kernel evaluation

`Spec.Membership.rowsVanishing 23` (`τ`, the Gauss–Jordan solution of `22` equations over `K`: `Z_{R'} = Σ_k τ_k w_k`
vanishing on `R' = span(β₁ … β₂₂)`) evaluated by the kernel with `K`'s product on the lanes' values
(`Base.KernelMul`): `eliminate` and `rowsVanishing` are written again over a product and an inverse taken as
arguments (`eliminateWith`, `rowsVanishingWith`), equal to the statement's at `(· * ·)` and `(·⁻¹)`.
Also the pinned points' count (`pinPoints_length`) and the copy slot's offset in `E` (`gammaE`).
-/

@[expose] public section

namespace Membership.Claims

open LeanVM.Parameters Spec.Membership Base.KernelMul

/-- `eliminate` over `mul` and `inv`. -/
def eliminateWith (mul : K → K → K) (inv : K → K) (n : Nat) (rows : Array (Array K)) (col : Nat) :
    Array (Array K) :=
  let at_ (r c : Nat) : K := (rows.getD r #[]).getD c 0
  match (List.range (n - col)).find? (fun d ↦ at_ (col + d) col ≠ 0) with
  | none => rows
  | some d =>
    let p := col + d
    let swapped : Array (Array K) := Array.ofFn (n := rows.size) fun r ↦
      if r.val = col then rows.getD p #[] else if r.val = p then rows.getD col #[] else rows.getD r #[]
    let pivotRow := (swapped.getD col #[]).map (mul · (inv ((swapped.getD col #[]).getD col 0)))
    Array.ofFn (n := swapped.size) fun r ↦
      if r.val = col then pivotRow
      else
        let row := swapped.getD r #[]
        let factor := row.getD col 0
        if factor = 0 then row else Array.zipWith (fun x q ↦ x + mul factor q) row pivotRow

/-- `rowsVanishing` over `mul` and `inv`. -/
def rowsVanishingWith (mul : K → K → K) (inv : K → K) (h : Nat) : List K :=
  let n := h - 1
  let rows : Array (Array K) := Array.ofFn (n := n) fun r ↦
    let j := r.val + 1
    Array.ofFn (n := n + 1) fun k ↦
      if k.val < n then (if k.val ≤ j then betaAt (j - k.val) else 0)
      else if j + 1 ≥ h then betaAt (j + 1 - h) else 0
  let reduced := (List.range n).foldl (eliminateWith mul inv n) rows
  (List.range n).map (fun k ↦ (reduced.getD k #[]).getD n 0) ++ [1]

/-- **`rowsVanishing h`, evaluated with `mulNat`.** Stated for any `h` and `L`, so that the kernel checks the
rewriting on open terms and evaluates only `hL`. -/
theorem rowsVanishing_of {h : Nat} {L : List K} (hL : rowsVanishingWith mulNat (invWith mulNat) h = L) :
    rowsVanishing h = L := by
  have e : rowsVanishing h = rowsVanishingWith (· * ·) (fun a ↦ a⁻¹) h := rfl
  rw [e, inv_eq_with, mul_fun_eq]
  exact hL

/-- `rowsVanishing 23`'s words. -/
def tauWords : List UInt64 :=
  [12574829467031319600, 5412467898386589124, 376418937769132462, 12807901542430970830,
    16874527197428644132, 761358524559585181, 16944651310356736696, 13450852293578251329,
    16504180293718936755, 12929083807067838750, 2294489027496840849, 5339217141573596510,
    18301408546150464634, 6531211566752151411, 17131653214840492612, 6868745207040840145,
    12861222185595957664, 5110855267711007986, 17145096228969496078, 5980824841849896569,
    17296736649452092676, 6302990251345341097, 1]

set_option maxRecDepth 10000 in
/-- **`rowsVanishing 23`**, by the kernel. -/
theorem rowsVanishing_23 : rowsVanishing 23 = tauWords.map K.ofLane := rowsVanishing_of (by decide +kernel)

/-- **`rowsVanishing 23`, as words.** -/
theorem rowsVanishing_23_lanes : (rowsVanishing 23).map K.lane =
    [12574829467031319600, 5412467898386589124, 376418937769132462, 12807901542430970830,
    16874527197428644132, 761358524559585181, 16944651310356736696, 13450852293578251329,
    16504180293718936755, 12929083807067838750, 2294489027496840849, 5339217141573596510,
    18301408546150464634, 6531211566752151411, 17131653214840492612, 6868745207040840145,
    12861222185595957664, 5110855267711007986, 17145096228969496078, 5980824841849896569,
    17296736649452092676, 6302990251345341097, 1] := by
  rw [rowsVanishing_23]
  rfl

/-- **The system `τ` solves**: `Σ_k τ_k w_k(β_j) = 0` for `1 ≤ j ≤ 22` (`w_k(β_j) = β_{j−k}`), by kernel
evaluation with `mulNat`. -/
theorem tau_system : ∀ j < 23, 1 ≤ j →
    ((List.range 23).map fun k ↦ (if k ≤ j then betaAt (j - k) else 0) * K.ofLane (tauWords.getD k 0)).sum = 0 := by
  have h : ∀ j < 23, 1 ≤ j → ((List.range 23).map fun k ↦
      mulNat (if k ≤ j then betaAt (j - k) else 0) (K.ofLane (tauWords.getD k 0))).sum = 0 := by
    decide +kernel
  simpa only [mul_eq_mulNat] using h

/-- There are `11` pinned points, one a public row (`publicRows`). -/
theorem pinPoints_length : pinPoints.length = 11 := by simp [pinPoints, publicRows, publicWords]

/-- The copy slot.s shifted offset `γ + 1 = gamma1 (2^23)`, in `E` (the claims, completeness and the contract read it). -/
def gammaE : E := ofK (gamma1 (2 ^ 23))

end Membership.Claims

/-- info: 'Membership.Claims.rowsVanishing_23_lanes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Claims.rowsVanishing_23_lanes

/-- info: 'Membership.Claims.tau_system' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Claims.tau_system

end
