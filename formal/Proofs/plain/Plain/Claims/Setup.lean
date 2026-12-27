-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from
-- `Proofs/membership/Membership/Claims/Setup.lean` (membership's half domain at `2^22` rows), at `2^23` rows.
module

public import Plain.Claims.Tau
public import Plain.Basis
public import Membership.Claims.Setup
public import Membership.Claims.Mle
public import Base.QuotientSecurity.Concrete
public import Base.QuotientSecurity.Tables
public import LeanPcs.Field
public import Base.Ntt.Basis
import Base.Facts

/-!
# The deployed half domain's fixed polynomials, as the verifier evaluates them

On `P = Params.ofCantor cB 23 _ wiring` (`R' = span(β₁ … β₂₃)`, `T' = span(β₀ … β₂₃)`, `γ = β₂₄`), for any wiring
whose pin `k` is row `k`:

* `chain_getD`: the verifier's digits `chain s n` are `w_k(s) = S^k(s)`;
* **`vT'_eval`**: `Z'(s) = w₂₄(s)` (`digitPoly 24`: monic of degree `2^24`, zero on `T'`);
* **`vRows1_eval`**: `Z_{R'+1}(s)` is the verifier's `τ₀ + Σ_k τ_k w_k(s)` (`τ = rowsVanishing 24`, by `Tau`);
* **`kap_eq`**: `(Z'/Z_{P'})(s)(x + v(s)) = Z'(s) · pinned`, the verifier's barycentric `pinned`, the pins' positions
  being the statement's `pinPoints` (`pinPos_eq`).
-/

@[expose] public section

open Finset Polynomial

namespace Plain.Claims

open Base.Ntt

open Spec.Field Spec.Membership QuotientSecurity LeanPcs.Field
open Plain (R' rowE)
open Membership.Claims (chain_getD sq_iterate_succ_add_one getD_of_words pinPoints_getD vE_injective ofK_pinWeights
  pinnedAt pinnedAt_eq nodE nodE_ne_zero vE sq_iterate_cB)
open Base.Ntt (cB)
open Membership.F1 (Wiring pinCount)

/-! ## The parameters -/

variable (wiring : Wiring R')

/-- **The deployed half domain** with the wiring `wiring`: F1's `Params.ofCantor` on the statement's basis. -/
noncomputable abbrev params : Membership.F1.Params K := Membership.F1.Params.ofCantor cB 23 (by decide) wiring

theorem params_R' : (params wiring).R' = R' := rfl

/-- `T'` is the image of the `24`-bit cube under the basis' `point`. -/
theorem T'_eq_image : (params wiring).T' = univ.image (cB.point : (Fin 24 → Bool) → K) :=
  Membership.F1.T'_eq cB 23

/-- The basis' `point` is injective on `24` bits. -/
theorem point_inj24 : Function.Injective (cB.point : (Fin 24 → Bool) → K) := cB.point_injective (by decide)

/-- `T'` has `2^24` points. -/
theorem card_T' : (params wiring).T'.card = 2 ^ 24 := by
  rw [T'_eq_image, card_image_of_injective _ (point_inj24)]
  simp

/-- **`Z' = w₂₄`.** -/
theorem vT'_eq : Membership.F1.vT' (params wiring) = digitPoly 24 := by
  obtain ⟨hmon, hdeg⟩ := digitPoly_monic_natDegree (F := K) 24
  have e := eq_prod_of_monic_of_roots hmon (by rw [hdeg]; simp) point_inj24
    fun x => by rw [digitPoly_eval]; exact sq_iterate_cB (by decide) x
  unfold Membership.F1.vT'
  rw [T'_eq_image, prod_image fun a _ b _ h => point_inj24 h, ← e]

/-- **`Z'(s) = w₂₄(s)`.** -/
theorem vT'_eval (s : E) : (Membership.F1.mapE (E := E) (Membership.F1.vT' (params wiring)) : E[X]).eval s =
    QuotientSecurity.sq^[24] s := by
  rw [vT'_eq, Membership.F1.mapE, map_digitPoly, digitPoly_eval]

/-! ## The rows' polynomial -/

/-- `τ` in `K`. -/
def tauK (k : Fin (23 + 1)) : K := (rowsVanishing 24).getD k 0

theorem tauK_eq (k : ℕ) : (rowsVanishing 24).getD k 0 = K.ofLane (tauWords.getD k 0) :=
  getD_of_words rowsVanishing_24_lanes k

theorem tauK_last : tauK (Fin.last 23) = 1 := by
  unfold tauK; rw [tauK_eq]; decide +kernel

/-- The rows' polynomial vanishes on `β_j`, `1 ≤ j ≤ 23`. -/
theorem rowsPoly_tauK_basis (j : ℕ) (hj : j < 24) (hj1 : 1 ≤ j) : (rowsPoly tauK).eval (cB.β j) = 0 := by
  rw [rowsPoly_eval]
  have e : ∀ k : Fin (23 + 1), tauK k * QuotientSecurity.sq^[(k : ℕ)] (cB.β j) =
      (if (k : ℕ) ≤ j then betaAt (j - k) else 0) * K.ofLane (tauWords.getD k 0) := by
    intro k
    rw [cB.iterate _ _ (show j < basisSize by unfold basisSize; omega), mul_comm, tauK, tauK_eq]
    rfl
  rw [Finset.sum_congr rfl fun k _ => e k, Fin.sum_univ_eq_sum_range (fun k => (if k ≤ j then betaAt (j - k) else 0) *
    K.ofLane (tauWords.getD k 0)) (23 + 1), Base.sum_range_eq_list, tau_system j hj hj1]

/-- **`Z_{R'}` vanishes on `R' = span(β₁ … β₂₃)`.** -/
theorem rowsPoly_tauK_root (x : Fin 23 → Bool) :
    (rowsPoly tauK).eval (cB.point (Fin.cons false x : Fin 24 → Bool)) = 0 := by
  rw [rowsPoly_eval]
  unfold CantorBasis.point
  simp only [sq_iterate_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : (Fin.cons false x : Fin 24 → Bool) j = true
  · have h1 : 1 ≤ (j : ℕ) := by
      by_contra h
      have : j = 0 := Fin.ext (by simp; omega)
      rw [this, Fin.cons_zero] at hj
      exact Bool.false_ne_true hj
    simp only [hj, ite_true]
    rw [← rowsPoly_eval]
    exact rowsPoly_tauK_basis j j.isLt h1
  · simp [hj, sq_iterate_zero]

theorem cons_inj23 : Function.Injective (fun x : Fin 23 → Bool => cB.point (Fin.cons false x : Fin 24 → Bool)) :=
  fun _ _ h => Fin.cons_right_injective _ (point_inj24 h)

/-- **`Z_{R'} = ∏_{r ∈ R'} (X − r)`.** -/
theorem rowsPoly_eq_prod :
    rowsPoly tauK = ∏ x : Fin 23 → Bool, (X - C (cB.point (Fin.cons false x : Fin 24 → Bool))) := by
  obtain ⟨hmon, hdeg⟩ := rowsPoly_monic tauK tauK_last
  exact eq_prod_of_monic_of_roots hmon (by rw [hdeg]; simp) cons_inj23 rowsPoly_tauK_root

/-- The verifier's `Z_{R'+1}(s)`: `τ₀ + Σ_{k < 24} τ_k w_k(s)`. -/
def rowsNextAt (s : E) : E :=
  let tau := rowsVanishing 24
  let w := chain s 25
  (List.range 24).foldl (fun acc k ↦ acc + ofK (tau.getD k 0) * w.getD k 0) (ofK (tau.getD 0 0))

/-- **`Z_{R'+1}(s) = Z_{R'}(s + 1)`**, as the verifier evaluates it. -/
theorem vRows1_eval (s : E) :
    (Membership.F1.mapE (E := E) (Membership.F1.vRows1 (params wiring)) : E[X]).eval s = rowsNextAt s := by
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  have hprod : (Membership.F1.mapE (E := E) (Membership.F1.vRows1 (params wiring)) : E[X]).eval s =
      ((rowsPoly tauK).map (algebraMap K E)).eval (s + 1) := by
    unfold Membership.F1.vRows1
    rw [params_R']
    unfold Plain.R' Membership.F1.cantorR'
    rw [prod_image fun a _ b _ h => cons_inj23 h, rowsPoly_eq_prod,
      Membership.F1.mapE]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_add, map_one, Polynomial.map_add,
      Polynomial.map_one, Polynomial.eval_add, Polynomial.eval_one]
    refine prod_congr rfl fun x _ => ?_
    linear_combination (-1 : E) * two
  have hmap : ∀ t : E, ((rowsPoly tauK).map (algebraMap K E)).eval t =
      ∑ k ∈ range 24, ofK ((rowsVanishing 24).getD k 0) * QuotientSecurity.sq^[k] t := by
    intro t
    rw [rowsPoly, Polynomial.map_sum, eval_finsetSum]
    rw [← Fin.sum_univ_eq_sum_range (fun k => ofK ((rowsVanishing 24).getD k 0) * QuotientSecurity.sq^[k] t) 24]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, map_digitPoly, Polynomial.eval_mul, Polynomial.eval_C,
      digitPoly_eval]
    rfl
  rw [hprod, hmap]
  unfold rowsNextAt
  simp only
  rw [Base.foldl_add_eq, ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range,
    sum_range_succ' (fun k => ofK ((rowsVanishing 24).getD k 0) * QuotientSecurity.sq^[k] (s + 1)) 23,
    sum_range_succ' (fun e => ofK ((rowsVanishing 24).getD e 0) * (chain s 25).getD e 0) 23]
  · have hw : ∀ k ∈ range 23, ofK ((rowsVanishing 24).getD (k + 1) 0) * QuotientSecurity.sq^[k + 1] (s + 1) =
        ofK ((rowsVanishing 24).getD (k + 1) 0) * (chain s 25).getD (k + 1) 0 := fun k hk => by
      rw [sq_iterate_succ_add_one, chain_getD _ (by simp at hk; omega)]
    rw [sum_congr rfl hw, chain_getD _ (by norm_num)]
    simp only [Function.iterate_zero, id_eq]
    ring

/-! ## `γ` and the pins -/

theorem point_two_pow_24 : point (2 ^ 24) = betaAt 24 := by
  have := Membership.F0.point_add_two_pow (k := 24) (m := 0) (by decide) (by norm_num)
  rwa [zero_add, point_zero, zero_add] at this

/-- The verifier's `γ + 1`: `gamma1 (2^24)`, the copy slot's shifted offset. -/
theorem gamma1_eq : gamma1 (2 ^ 24) = (params wiring).γ + 1 := by
  rw [gamma1, point_two_pow_24]; rfl

variable {wiring}

/-- **The pins' positions** are the statement's `p_k = point (2k + 1)`. -/
theorem pinPos_eq (hpins : ∀ k : Fin pinCount, wiring.pins k = rowE ⟨k.val, lt_of_lt_of_le k.isLt (by decide)⟩)
    (k : Fin pinCount) : Membership.F1.pinPos (params wiring) k = pinPoints.getD k 0 := by
  show ((wiring.pins k : R') : K) + 1 = _
  rw [hpins k, Plain.rowE_val, ← Base.Ntt.point_two_mul_add_one,
    pinPoints_getD k.isLt]

/-- The pin set lies in `T'`. -/
theorem pinSet_sub : Membership.F1.pinSet (params wiring) ⊆ (params wiring).T' := by
  intro y hy
  obtain ⟨k, -, rfl⟩ := mem_image.mp hy
  exact mem_union_right _ (mem_image_of_mem _ ((params wiring).wiring.pins k).2)

theorem prod_pinSet_eval (hpins : ∀ k : Fin pinCount, wiring.pins k = rowE ⟨k.val, lt_of_lt_of_le k.isLt (by decide)⟩)
    (s : E) : ∏ y ∈ Membership.F1.pinSet (params wiring), (s - algebraMap K E y) = nodE s := by
  unfold Membership.F1.pinSet nodE
  rw [prod_image fun a _ b _ h => Membership.F1.pinPos_injective _ h]
  refine prod_congr rfl fun k _ => ?_
  rw [pinPos_eq hpins, CharTwo.sub_eq_add]
  rfl

/-- **`Z'(s) = (Z'/Z_{P'})(s) · Z_{P'}(s)`.** -/
theorem cofPins_mul_nodE (hpins : ∀ k : Fin pinCount, wiring.pins k = rowE ⟨k.val, lt_of_lt_of_le k.isLt (by decide)⟩)
    (s : E) : (Membership.F1.mapE (E := E) (Membership.F1.cofPins (params wiring)) : E[X]).eval s * nodE s =
        QuotientSecurity.sq^[24] s := by
  rw [← vT'_eval wiring, ← prod_pinSet_eval hpins]
  have hsplit : Membership.F1.vT' (params wiring) =
      Membership.F1.cofPins (params wiring) * ∏ y ∈ Membership.F1.pinSet (params wiring), (X - C y) := by
    unfold Membership.F1.vT' Membership.F1.cofPins
    exact (prod_sdiff pinSet_sub).symm
  rw [hsplit]
  simp only [Membership.F1.mapE, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_prod, Polynomial.eval_prod,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]

theorem vE_eq (hpins : ∀ k : Fin pinCount, wiring.pins k = rowE ⟨k.val, lt_of_lt_of_le k.isLt (by decide)⟩)
    (k : Fin pinCount) : vE k = algebraMap K E (Membership.F1.pinPos (params wiring) k) := by
  rw [vE, pinPos_eq hpins]; rfl

/-- **The pins' term**: `(Z'/Z_{P'})(s)(x + v(s)) = Z'(s) · pinned`. -/
theorem kap_eq (hpins : ∀ k : Fin pinCount, wiring.pins k = rowE ⟨k.val, lt_of_lt_of_le k.isLt (by decide)⟩)
    (words : List K) (s x : E) (hp : ∀ k < 8, s + ofK (pinPoints.getD k 0) ≠ 0) :
    (Membership.F1.mapE (E := E) (Membership.F1.cofPins (params wiring)) : E[X]).eval s *
        (x + (Membership.F1.mapE (E := E) (Membership.F1.pinPoly (params wiring) (fun k ↦ anchorValues words k.val)) :
          E[X]).eval s) =
      QuotientSecurity.sq^[24] s * pinnedAt words s x := by
  set f : E[X] := Membership.F1.mapE (Membership.F1.pinPoly (params wiring) (fun k ↦ anchorValues words k.val))
    with hf
  have hN := nodE_ne_zero hp
  have hne : ∀ i ∈ (univ : Finset (Fin pinCount)), s ≠ vE i := fun i _ h => by
    have := hp i i.isLt
    rw [show ofK (pinPoints.getD i 0) = vE i from rfl, ← h, CharTwo.add_self_eq_zero] at this
    exact this rfl
  have hdeg : f.degree < (univ : Finset (Fin pinCount)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt (degree_le_natDegree) ?_
    have : f.natDegree ≤ 7 := natDegree_map_le.trans (Membership.F1.natDegree_pinPoly_le (params wiring) _)
    exact_mod_cast (show f.natDegree < 8 by omega)
  have hval : ∀ i, f.eval (vE i) = ofK (anchorValues words i.val) := fun i => by
    rw [hf, vE_eq hpins, Membership.F1.mapE, eval_map, eval₂_at_apply, Membership.F1.pinPoly_eval_pin]; rfl
  have hfs : f.eval s = nodE s * ∑ i, Lagrange.nodalWeight univ vE i * (s - vE i)⁻¹ *
      ofK (anchorValues words i.val) := by
    rw [Lagrange.eq_interpolate (vE_injective.injOn) hdeg, Lagrange.eval_interpolate_not_at_node _ hne,
      Lagrange.eval_nodal]
    simp only [hval]
    rw [show ∏ i ∈ (univ : Finset (Fin pinCount)), (s - vE i) = nodE s from by
      unfold nodE vE; exact prod_congr rfl fun k _ => CharTwo.sub_eq_add _ _]
  have hcof : (Membership.F1.mapE (E := E) (Membership.F1.cofPins (params wiring)) : E[X]).eval s =
      QuotientSecurity.sq^[24] s * (nodE s)⁻¹ := by
    rw [← cofPins_mul_nodE hpins s, mul_assoc, mul_inv_cancel₀ hN, mul_one]
  have hw : ∀ i : Fin pinCount, Lagrange.nodalWeight univ vE i = ofK (pinWeights.getD i 0) := fun i => by
    rw [ofK_pinWeights i.isLt, Lagrange.nodalWeight, prod_inv_distrib]
    refine congrArg (·⁻¹) ?_
    refine Finset.prod_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h), Finset.mem_range.mpr j.isLt⟩
    · intro a _ b _ h
      exact Fin.ext h
    · intro j hj
      have hj11 : j < 8 := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
      exact ⟨⟨j, hj11⟩, Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hj) (congrArg Fin.val h),
        mem_univ _⟩, rfl⟩
    · intro j _
      rw [CharTwo.sub_eq_add]
      rfl
  rw [hcof, hfs, pinnedAt_eq]
  have hsum : ∑ i, Lagrange.nodalWeight univ vE i * (s - vE i)⁻¹ * ofK (anchorValues words i.val) =
      ∑ k : Fin pinCount, ofK (pinWeights.getD k 0 * anchorValues words k) * (s + vE k)⁻¹ :=
    sum_congr rfl fun i _ => by
      rw [hw, CharTwo.sub_eq_add, ofK_mul]
      ring
  rw [hsum]
  field_simp

end Plain.Claims

end
