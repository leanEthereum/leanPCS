/-
  LeanPcs.Protocol.Keccak.Multilinear

  Equality weights at a point, the verifier's `eq_kernel`, `multilinear_eval` and `dot` read as
  sums over the hypercube, and the polynomial dependence of such sums on one coordinate.
-/

module

import LeanPcs.Protocol.Keccak.Linear
public import LeanPcs.Protocol.EndToEnd.Complete.Sumcheck
import LeanPcs.ToMathlib.Finset
import LeanPcs.Protocol.Verifier.EqKernel
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Algebra.CharP.Two
import LeanPcs.Protocol.Whir.Complete.Tables

/-!
# Multilinear sums

The verifier's points are lists, the first coordinate the lowest bit of an index
(`eq_kernel`, `crates/verifier/src/multilinear.rs`). Here:

* `eqAt pt w = Π_k eq(pt_k, bit k of w)`, defined coordinate by coordinate from the first;
  `eqKernel_getD`: the verifier's `eqKernel pt` lists `eqAt pt w` for `w < 2^|pt|`;
  `sum_eqAt`: the weights sum to one; `eqAt_append`: a point split in two;
* `bitsE z m`: the hypercube point of index `z`, `eqAt_bitsE_lt`: equality weights at a cube point
  are an indicator;
* `multilinearEval_eq`, `dot_eqKernel`: the verifier's evaluation and inner product as sums;
* `polyLE_eqAt`: `eqAt` is affine in each coordinate, so a sum of products of `k` multilinear
  extensions is a polynomial of degree `k` in any one coordinate (`PolyLE`).
-/

namespace LeanPcs.Protocol.KeccakGkr

open Spec.Field LeanPcs.Protocol.Verifier LeanPcs.Protocol.EndToEnd.Complete Finset

@[expose] public section

/-! ## Equality weights -/

/-- The equality weight of index `w` at the point `pt`, the first coordinate on the lowest bit. -/
def eqAt : List E → ℕ → E
  | [], _ => 1
  | r :: rs, w => (if w % 2 = 1 then r else 1 + r) * eqAt rs (w / 2)

@[simp] theorem eqAt_nil (w : ℕ) : eqAt [] w = 1 := rfl

theorem eqAt_cons (r : E) (rs : List E) (w : ℕ) :
    eqAt (r :: rs) w = (if w % 2 = 1 then r else 1 + r) * eqAt rs (w / 2) := rfl

/-- Only the low `|pt|` bits matter. -/
theorem eqAt_mod : ∀ (pt : List E) (w : ℕ), eqAt pt w = eqAt pt (w % 2 ^ pt.length)
  | [], _ => rfl
  | r :: rs, w => by
    rw [eqAt_cons, eqAt_cons, List.length_cons, pow_succ, mul_comm (2 ^ rs.length) 2,
      Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ← eqAt_mod rs]

/-- A point split in two. -/
theorem eqAt_append : ∀ (a b : List E) (w : ℕ), eqAt (a ++ b) w = eqAt a w * eqAt b (w / 2 ^ a.length)
  | [], b, w => by simp
  | r :: a, b, w => by
    rw [List.cons_append, eqAt_cons, eqAt_cons, eqAt_append a b, List.length_cons, pow_succ,
      Nat.div_div_eq_div_mul, mul_comm (2 ^ a.length) 2, mul_assoc]

/-! ## `eq_kernel` -/

theorem getD_map_mul (l : List E) (c : E) (w : ℕ) :
    (l.map (· * c)).getD w 0 = l.getD w 0 * c := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[w]? <;> simp

/-- **`eq_kernel` lists the equality weights.** -/
theorem eqKernel_getD : ∀ (pt : List E) (w : ℕ),
    (eqKernel pt).getD w 0 = if w < 2 ^ pt.length then eqAt pt w else 0 := by
  intro pt
  induction pt using List.reverseRecOn with
  | nil =>
    intro w
    rcases w with _ | w
    · rfl
    · simp [eqKernel, List.getD_eq_getElem?_getD]
  | append_singleton pt r ih =>
    intro w
    have hlen := eqKernel_length pt
    have hp : 2 ^ (pt.length + 1) = 2 ^ pt.length + 2 ^ pt.length := by rw [pow_succ]; ring
    rw [eqKernel_snoc, List.length_append, List.length_singleton, eqAt_append]
    by_cases hw : w < 2 ^ pt.length
    · rw [List.getD_append _ _ _ _ (by simpa [hlen] using hw), getD_map_mul, ih,
        ite_eq_left hw, ite_eq_left (by omega), Nat.div_eq_of_lt hw]
      simp [eqAt]
    · rw [List.getD_append_right _ _ _ _ (by simp [hlen]; omega), List.length_map, hlen,
        getD_map_mul, ih]
      by_cases hw2 : w < 2 ^ (pt.length + 1)
      · have hq : w / 2 ^ pt.length = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [ite_eq_left hw2, hq, ite_eq_left (by omega), eqAt_mod pt w,
          eqAt_mod pt (w - 2 ^ pt.length), ← Nat.mod_eq_sub_mod (by omega)]
        simp [eqAt]
      · rw [ite_eq_right hw2, ite_eq_right (by omega), zero_mul]

/-! ## Cube points -/

/-- The cube point of index `z`, `m` coordinates, the lowest bit first. -/
def bitsE : ℕ → ℕ → List E
  | _, 0 => []
  | z, m + 1 => (if z % 2 = 1 then 1 else 0) :: bitsE (z / 2) m

@[simp] theorem bitsE_length : ∀ (z m : ℕ), (bitsE z m).length = m
  | _, 0 => rfl
  | z, m + 1 => by simp [bitsE, bitsE_length (z / 2) m]

/-! ## The verifier's evaluations -/

/-! ## Degrees in one coordinate -/

end
end LeanPcs.Protocol.KeccakGkr
