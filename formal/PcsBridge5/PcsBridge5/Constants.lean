-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-M); `vT'_eval` follows `formal/EndToEnd/PcsBridge/Kc3Deployed.lean`'s `vCells_ofCantor`,
-- `vRows1_eval` its `vRows_ofCantor` (after `formal/QuotientSecurity/Concrete.lean`'s `rowsPoly_eq_vRows`, adapted
-- from leanVM, branch PCS-openings-aggregation, commit 651453c6) for v5z's half domain.
import PcsBridge5.Claims
import PcsBridge5.Tau5
import Kc5Cantor
import Bridge.Claims.Constants

/-!
# The deployed instance's fixed polynomials at `s`, as the verifier evaluates them

On `deployedParams5` (`R' = span(β₁ … β₂₂)`, `T' = span(β₀ … β₂₂)`, the statement's basis `cB`):

* **`vT'_eval`**: `Z'(s) = w₂₃(s)` (`digitPoly 23`: monic of degree `2^23`, zero on `T'`);
* **`vRows1_eval`**: `Z_{R'+1}(s) = rowsNextAt5 s 23` (`Z_{R'} = Σ_k τ_k w_k`, `τ = rowsVanishing5 23`, zero on the
  basis vectors `β₁ … β₂₂` by kernel evaluation, evaluated at `s + 1`).
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 20000

open Finset Polynomial

namespace PcsBridge5

open LeanVM.Parameters LeanVM.Protocol QuotientSecurity PcsQuotient.Domain PcsQuotient5
open Kc5Deployed (deployedParams5)
open Kc5Circuit (cB)

theorem R'_eq : deployedParams5.R' = Kc5.cantorR' cB 22 := by
  unfold Kc5Deployed.deployedParams5 Kc5.Params.ofCantor5; rfl

theorem T'_eq_image : deployedParams5.T' = univ.image (cB.point : (Fin 23 → Bool) → K) := by
  unfold V5zCore.Kc5.Params.T'
  rw [R'_eq, Kc5.T'_eq]

/-- `S^m` vanishes on the span of the first `m` vectors. -/
theorem sq_iterate_cB {m : ℕ} (hm : m ≤ 28) (x : Fin m → Bool) : sq^[m] (cB.point x) = 0 := by
  unfold CantorBasis.point
  rw [sq_iterate_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs
  · rw [cB.iterate _ _ (by omega), ite_eq_right (by omega)]
  · exact sq_iterate_zero _

theorem point_inj23 : Function.Injective (cB.point : (Fin 23 → Bool) → K) := cB.point_injective (by norm_num)

/-- **`Z' = w₂₃`.** -/
theorem vT'_eq : Kc5.vT' deployedParams5 = digitPoly 23 := by
  obtain ⟨hmon, hdeg⟩ := digitPoly_monic_natDegree (F := K) 23
  have e := eq_prod_of_monic_of_roots hmon (by rw [hdeg]; simp) point_inj23
    fun x => by rw [digitPoly_eval]; exact sq_iterate_cB (by norm_num) x
  unfold Kc5.vT'
  rw [T'_eq_image, prod_image fun a _ b _ h => point_inj23 h, ← e]

/-- **`Z'(s) = w₂₃(s)`.** -/
theorem vT'_eval (s : E) : (Kc5.mapE (Kc5.vT' deployedParams5) : E[X]).eval s = sq^[23] s := by
  rw [vT'_eq, Kc5.mapE, Compose.map_digitPoly, digitPoly_eval]

/-! ## The rows' polynomial -/

/-- `rowsVanishing5 23`'s words. -/
def tau5Words : List UInt64 :=
  [12574829467031319600, 5412467898386589124, 376418937769132462, 12807901542430970830,
    16874527197428644132, 761358524559585181, 16944651310356736696, 13450852293578251329,
    16504180293718936755, 12929083807067838750, 2294489027496840849, 5339217141573596510,
    18301408546150464634, 6531211566752151411, 17131653214840492612, 6868745207040840145,
    12861222185595957664, 5110855267711007986, 17145096228969496078, 5980824841849896569,
    17296736649452092676, 6302990251345341097, 1]

/-- `τ` in `K`. -/
def tauK (k : Fin (22 + 1)) : K := (rowsVanishing5 23).getD k 0

theorem tauK_eq (k : ℕ) : (rowsVanishing5 23).getD k 0 = K.ofLane (tau5Words.getD k 0) :=
  Bridge.getD_of_words rowsVanishing5_23_lanes k

theorem tauK_last : tauK (Fin.last 22) = 1 := by
  unfold tauK; rw [tauK_eq]; decide +kernel

/-- **The system `τ` solves**: `Σ_k τ_k w_k(β_j) = 0` for `1 ≤ j ≤ 22`, by kernel evaluation. -/
theorem tau5_system : ∀ j < 23, 1 ≤ j →
    ((List.range 23).map fun k ↦ (if k ≤ j then betaAt (j - k) else 0) * K.ofLane (tau5Words.getD k 0)).sum = 0 := by
  decide +kernel

/-- The rows' polynomial vanishes on `β_j`, `1 ≤ j ≤ 22`. -/
theorem rowsPoly_tauK_basis (j : ℕ) (hj : j < 23) (hj1 : 1 ≤ j) : (rowsPoly tauK).eval (cB.β j) = 0 := by
  rw [rowsPoly_eval]
  have e : ∀ k : Fin (22 + 1), tauK k * sq^[(k : ℕ)] (cB.β j) =
      (if (k : ℕ) ≤ j then betaAt (j - k) else 0) * K.ofLane (tau5Words.getD k 0) := by
    intro k
    rw [cB.iterate _ _ (by omega), mul_comm, tauK, tauK_eq]
    rfl
  rw [Finset.sum_congr rfl fun k _ => e k, Fin.sum_univ_eq_sum_range (fun k => (if k ≤ j then betaAt (j - k) else 0) *
    K.ofLane (tau5Words.getD k 0)) (22 + 1), PcsBridge.Kc3.sum_range_eq_listK, tau5_system j hj hj1]

/-- **`Z_{R'}` vanishes on `R' = span(β₁ … β₂₂)`.** -/
theorem rowsPoly_tauK_root (x : Fin 22 → Bool) :
    (rowsPoly tauK).eval (cB.point (Fin.cons false x : Fin 23 → Bool)) = 0 := by
  rw [rowsPoly_eval]
  unfold CantorBasis.point
  simp only [sq_iterate_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : (Fin.cons false x : Fin 23 → Bool) j = true
  · have h1 : 1 ≤ (j : ℕ) := by
      by_contra h
      have : j = 0 := Fin.ext (by simp; omega)
      rw [this, Fin.cons_zero] at hj
      exact Bool.false_ne_true hj
    simp only [hj, ite_true]
    rw [← rowsPoly_eval]
    exact rowsPoly_tauK_basis j j.isLt h1
  · simp [hj, sq_iterate_zero]

theorem cons_inj22 : Function.Injective (fun x : Fin 22 → Bool => cB.point (Fin.cons false x : Fin 23 → Bool)) :=
  fun _ _ h => Fin.cons_right_injective _ (point_inj23 h)

/-- **`Z_{R'} = ∏_{r ∈ R'} (X − r)`.** -/
theorem rowsPoly_eq_prod : rowsPoly tauK = ∏ x : Fin 22 → Bool, (X - C (cB.point (Fin.cons false x : Fin 23 → Bool))) := by
  obtain ⟨hmon, hdeg⟩ := rowsPoly_monic tauK tauK_last
  exact eq_prod_of_monic_of_roots hmon (by rw [hdeg]; simp) cons_inj22 rowsPoly_tauK_root

/-- **`Z_{R'+1}(s) = Z_{R'}(s + 1)`**, as the verifier evaluates it. -/
theorem vRows1_eval (s : E) : (Kc5.mapE (Kc5.vRows1 deployedParams5) : E[X]).eval s = rowsNextAt5 s 23 := by
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  -- the product, at `s`
  have hprod : (Kc5.mapE (Kc5.vRows1 deployedParams5) : E[X]).eval s =
      ((rowsPoly tauK).map (algebraMap K E)).eval (s + 1) := by
    unfold Kc5.vRows1
    rw [R'_eq, Kc5.cantorR', prod_image fun a _ b _ h => cons_inj22 h, rowsPoly_eq_prod, Kc5.mapE]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_add, map_one, Polynomial.map_add,
      Polynomial.map_one, Polynomial.eval_add, Polynomial.eval_one]
    refine prod_congr rfl fun x _ => ?_
    linear_combination (-1 : E) * two
  have hmap : ∀ t : E, ((rowsPoly tauK).map (algebraMap K E)).eval t =
      ∑ k ∈ range 23, ofK ((rowsVanishing5 23).getD k 0) * sq^[k] t := by
    intro t
    rw [rowsPoly, Polynomial.map_sum, eval_finsetSum]
    rw [← Fin.sum_univ_eq_sum_range (fun k => ofK ((rowsVanishing5 23).getD k 0) * sq^[k] t) 23]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Compose.map_digitPoly, Polynomial.eval_mul, Polynomial.eval_C,
      digitPoly_eval]
    rfl
  rw [hprod, hmap]
  unfold rowsNextAt5
  rw [PcsBridge.Kc3.foldl_add_range, sum_range_succ' (fun k => ofK ((rowsVanishing5 23).getD k 0) * sq^[k] (s + 1)) 22,
    sum_range_succ' (fun e => ofK ((rowsVanishing5 23).getD e 0) * wAt5 s 23 e) 22]
  have hw : ∀ k ∈ range 22, ofK ((rowsVanishing5 23).getD (k + 1) 0) * sq^[k + 1] (s + 1) =
      ofK ((rowsVanishing5 23).getD (k + 1) 0) * wAt5 s 23 (k + 1) := fun k hk => by
    rw [sq_iterate_succ_add_one, wAt5_eq (by simp at hk; omega)]
  rw [sum_congr rfl hw, wAt5_eq (by norm_num)]
  simp only [Function.iterate_zero, id_eq]
  ring

/-! ## `γ` and the pins -/

theorem point_zero : point 0 = (0 : K) := by
  rw [Kc5Circuit.point_eq_sum_of_lt (M := 0) (by unfold basisSize; norm_num) (by norm_num)]
  simp

theorem point_two_pow_23 : point (2 ^ 23) = betaAt 23 := by
  have := Kc5Circuit.point_add_top (m := 0) (by norm_num)
  rwa [zero_add, point_zero, zero_add] at this

theorem gamma_eq : deployedParams5.γ = point (2 ^ 23) := by
  rw [point_two_pow_23]; unfold Kc5Deployed.deployedParams5 Kc5.Params.ofCantor5; rfl

theorem wiring_eq : deployedParams5.wiring = Kc5Deployed.wiring5 := by
  unfold Kc5Deployed.deployedParams5 Kc5.Params.ofCantor5; rfl

/-- **The pins' positions** are the statement's `p_k = B(2k + 1)`. -/
theorem pinPos_eq (k : Fin V5zCore.Kc5.pinCount) : Kc5.pinPos deployedParams5 k = pinPoints5.getD k 0 := by
  unfold Kc5.pinPos
  rw [wiring_eq]
  show ((Kc5Deployed.rowE ⟨k.val, _⟩ : Kc5Deployed.R5) : K) + 1 = _
  rw [Kc5Deployed.rowE_val, ← Kc5Circuit.point_two_mul_add_one, pinPoints5,
    PcsBridge.Kc3.getD_map_range _ (by have := k.isLt; unfold V5zCore.Kc5.pinCount at this; exact this)]

theorem T'_def : deployedParams5.T' = deployedParams5.R' ∪ deployedParams5.R'.image (· + 1) := rfl

theorem pinSet_sub : Kc5.pinSet deployedParams5 ⊆ deployedParams5.T' := by
  intro y hy
  obtain ⟨k, -, rfl⟩ := mem_image.mp hy
  rw [T'_def]
  exact mem_union_right _ (mem_image_of_mem _ (deployedParams5.wiring.pins k).2)

/-- `∏_k (s + p_k)`. -/
noncomputable def nodE (s : E) : E := ∏ k : Fin V5zCore.Kc5.pinCount, (s + ofK (pinPoints5.getD k 0))

theorem prod_pinSet_eval (s : E) :
    ∏ y ∈ Kc5.pinSet deployedParams5, (s - algebraMap K E y) = nodE s := by
  unfold Kc5.pinSet nodE
  rw [prod_image fun a _ b _ h => Kc5.pinPos_injective _ h]
  refine prod_congr rfl fun k _ => ?_
  rw [pinPos_eq, CharTwo.sub_eq_add]
  rfl

theorem vT'_split_gen (Q : V5zCore.Kc5.Params K) (h : Kc5.pinSet Q ⊆ Q.T') :
    Kc5.vT' Q = Kc5.cofPins Q * ∏ y ∈ Kc5.pinSet Q, (X - C y) := by
  unfold Kc5.vT' Kc5.cofPins
  exact (prod_sdiff h).symm

theorem vT'_split : Kc5.vT' deployedParams5 =
    Kc5.cofPins deployedParams5 * ∏ y ∈ Kc5.pinSet deployedParams5, (X - C y) :=
  vT'_split_gen _ pinSet_sub

/-- **`Z'(s) = (Z'/Z_{P'})(s) · Z_{P'}(s)`.** -/
theorem cofPins_mul_nodE (s : E) :
    (Kc5.mapE (Kc5.cofPins deployedParams5) : E[X]).eval s * nodE s = sq^[23] s := by
  rw [← vT'_eval, ← prod_pinSet_eval, vT'_split]
  simp only [Kc5.mapE, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_prod, Polynomial.eval_prod,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]

end PcsBridge5
