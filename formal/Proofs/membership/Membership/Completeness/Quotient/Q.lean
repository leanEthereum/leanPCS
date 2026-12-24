-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.Completeness.Quotient.H
import Membership.Completeness.Tables

/-!
# The prover's quotient on the coset

`quotientCoefficients` computes, at each point `x` of the coset `β₂₄ + span(β₀ … β₂₃)`, the numerator `N(x)` divided
by `Z'(x)`, and `D_u D_v(x)`, then interpolates (`coefficients 24 β₂₄`):

* the prover's scalars are the instance's polynomials: `rho_eval` (`Z'/Π(x + p_k)` is `Z'/Z_{P'}` off `T'`),
  `pinInterp_eval` (the pins' interpolant is `v`), `rows_eval` (`Z_{R'}(x + 1) = Z_{R'+1}(x)`);
* **`numer_eval_T'`**: `N = h D_u D_v + rest` vanishes on `T'` for cells satisfying the instance, so `Z' Q = N`
  (`mul_quot`) with `deg Q < 2^24` (`natDegree_quot`);
* **`nov_qC`**: `q`'s coefficients hold `Q`; **`nov_ddC`**: `D_u D_v`'s hold `L + c_u c_v`,
  `L = D_u D_v − c_u c_v w₂₄` of degree below `2^24` (on the coset `w₂₄ = 1`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Polynomial QuotientSecurity

attribute [local irreducible] Spec.Membership.membership

namespace Membership.Completeness.Honest

open Base.Novel

open LeanVM.Parameters Spec.Membership
open Membership.Completeness.Novel Base.Novel
open Membership.Claims (params)
open Base.Ntt (cubeIdx)
open Membership.F1 (Cell pinCount)

/-! ## The pins -/

theorem foldl_ite_mul (f : ℕ → K) (k : ℕ) (l : List ℕ) (a : K) :
    l.foldl (fun pr j ↦ if j = k then pr else pr * f j) a = l.foldl (fun pr j ↦ pr * (if j = k then 1 else f j)) a :=
  Membership.F0.foldl_congr_mem _ _ l a fun j _ pr => by split_ifs <;> simp

theorem prod_ite_erase {M : Type*} [CommMonoid M] (k : Fin 11) (f : Fin 11 → M) :
    ∏ j : Fin 11, (if (j : ℕ) = (k : ℕ) then 1 else f j) = ∏ j ∈ univ.erase k, f j := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ k), ite_eq_left rfl, one_mul]
  exact Finset.prod_congr rfl fun j hj => ite_eq_right fun h => Finset.ne_of_mem_erase hj (Fin.ext h)

theorem pinPos_eq' (k : Fin pinCount) : Membership.F1.pinPos P0 k = point (2 * (k : ℕ) + 1) := by
  rw [Membership.Claims.pinPos_eq (wiring := Membership.F0.wiring) (fun _ ↦ rfl),
    Membership.Claims.pinPoints_getD k.isLt]

theorem fold_pins (x : K) :
    pinPoints.foldl (fun acc p ↦ acc * (x + p)) 1 = ∏ y ∈ Membership.F1.pinSet P0, (x - y) := by
  have hl : pinPoints.foldl (fun acc p ↦ acc * (x + p)) 1 = ∏ k ∈ range 11, (x + point (2 * k + 1)) := by
    unfold pinPoints
    rw [List.foldl_map, Membership.Claims.foldl_mul_eq_prod, one_mul, ← List.prod_toFinset _ List.nodup_range,
      List.toFinset_range]
    rfl
  unfold Membership.F1.pinSet
  rw [hl, prod_image fun a _ b _ h => Membership.F1.pinPos_injective _ h, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun k _ => by rw [pinPos_eq', CharTwo.sub_eq_add]

/-- **`Z'/Π(x + p_k)` is `Z'/Z_{P'}`** off `T'`. -/
theorem rho_eval (x : K) (hx : x ∉ P0.T') :
    (Membership.F1.vT' P0).eval x * (pinPoints.foldl (fun acc p ↦ acc * (x + p)) 1)⁻¹ =
      (Membership.F1.cofPins P0).eval x := by
  have hev : ∀ S : Finset K, (∏ y ∈ S, (X - C y)).eval x = ∏ y ∈ S, (x - y) := fun S => by
    rw [Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun y _ => by rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hne : ∏ y ∈ Membership.F1.pinSet P0, (x - y) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y hy h0 =>
    hx (by rw [sub_eq_zero.mp h0]; exact Membership.Claims.pinSet_sub hy)
  unfold Membership.F1.vT' Membership.F1.cofPins
  rw [hev, hev, fold_pins, ← Finset.prod_sdiff Membership.Claims.pinSet_sub, mul_inv_cancel_right₀ hne]

theorem pinWeights_getD (k : Fin 11) :
    pinWeights.getD k 0 = (∏ j ∈ univ.erase k, (point (2 * (k : ℕ) + 1) + point (2 * (j : ℕ) + 1)))⁻¹ := by
  unfold pinWeights
  rw [Membership.Claims.getD_map_range _ _ (show (k : ℕ) < publicRows from k.isLt)]
  congr 1
  rw [show publicRows = 11 from rfl, foldl_ite_mul, Membership.Claims.foldl_mul_eq_prod, one_mul,
    ← List.prod_toFinset _ List.nodup_range, List.toFinset_range,
    ← Fin.prod_univ_eq_prod_range (fun j ↦ if j = (k : ℕ) then 1 else pinPoints.getD k 0 + pinPoints.getD j 0) 11,
    prod_ite_erase]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Membership.Claims.pinPoints_getD k.isLt, Membership.Claims.pinPoints_getD j.isLt]

theorem inner_eq (x : K) (k : Fin 11) :
    (List.range 11).foldl (fun pr j ↦ if j = (k : ℕ) then pr else pr * (x + pinPoints.getD j 0)) 1 =
      ∏ j ∈ univ.erase k, (x + point (2 * (j : ℕ) + 1)) := by
  rw [foldl_ite_mul, Membership.Claims.foldl_mul_eq_prod, one_mul, ← List.prod_toFinset _ List.nodup_range,
    List.toFinset_range,
    ← Fin.prod_univ_eq_prod_range (fun j ↦ if j = (k : ℕ) then 1 else x + pinPoints.getD j 0) 11, prod_ite_erase]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Membership.Claims.pinPoints_getD j.isLt]

/-- **The prover's pins' interpolant is `v`**, at every `x ∈ K`. -/
theorem pinInterp_eval (st : Statement) (x : K) :
    pinInterpolantAt (anchorValues st.words) x =
      (Membership.F1.pinPoly P0 (Membership.F0.stmtOf st)).eval x := by
  unfold pinInterpolantAt Membership.F1.pinPoly
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, show publicRows = 11 from rfl,
    Membership.Claims.foldl_add_eq_sum, zero_add, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ pinWeights.getD k 0 * anchorValues st.words k *
      (List.range 11).foldl (fun pr j ↦ if j = k then pr else pr * (x + pinPoints.getD j 0)) 1) 11]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_eq x k, pinWeights_getD k, Polynomial.eval_mul, Polynomial.eval_C]
  unfold Lagrange.basis Lagrange.basisDivisor
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
    Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, pinPos_eq', CharTwo.sub_eq_add]
  show _ = anchorValues st.words k * _
  ring

/-! ## The rows -/

theorem chain_length {F : Type} [Add F] [Mul F] : ∀ (n : ℕ) (x : F), (chain x n).length = n
  | 0, _ => rfl
  | n + 1, x => by rw [chain, List.length_cons, chain_length n]

theorem evalLinearized_eq (tau : List K) (y : K) :
    evalLinearized tau y = ∑ k ∈ range tau.length, tau.getD k 0 * QuotientSecurity.sq^[k] y := by
  unfold evalLinearized
  have key : ∀ (ws ts : List K) (n : ℕ), ws.length = n → ts.length = n → ∀ a : K,
      (ws.zip ts).foldl (fun acc (p : K × K) ↦ acc + p.2 * p.1) a =
        a + ∑ k ∈ range n, ts.getD k 0 * ws.getD k 0 := by
    intro ws
    induction ws with
    | nil => intro ts n h1 _ a; subst h1; simp
    | cons w ws ih =>
      intro ts n h1 h2 a
      rcases ts with _ | ⟨t, ts⟩
      · simp at h1 h2; omega
      · rcases n with _ | n
        · simp at h1
        simp only [List.zip_cons_cons, List.foldl_cons]
        rw [ih ts n (by simpa using h1) (by simpa using h2), sum_range_succ', add_assoc]
        simp [add_comm]
  rw [key _ tau tau.length (chain_length _ _) rfl 0, zero_add]
  exact Finset.sum_congr rfl fun k hk => by rw [Membership.Claims.chain_getD _ (Finset.mem_range.mp hk)]

theorem rowsNextAt_eq (s : E) : Membership.Claims.rowsNextAt s =
    (List.range 23).foldl (fun acc k ↦ acc + ofK ((rowsVanishing 23).getD k 0) * (chain s 24).getD k 0)
      (ofK ((rowsVanishing 23).getD 0 0)) := rfl

theorem tau_length : (rowsVanishing 23).length = 23 := by
  simp only [rowsVanishing, List.length_append, List.length_map, List.length_range, List.length_singleton]

theorem sq_iterate_one (k : ℕ) : QuotientSecurity.sq^[k] (1 : K) = if k = 0 then 1 else 0 := by
  have h := Base.Ntt.iterate_betaAt (Base.Ntt.cantorUpTo (N := 1) (by decide))
    (i := 0) (by norm_num) k
  rw [show betaAt 0 = 1 from Base.Ntt.cB.zero] at h
  rw [← Base.Ntt.S_eq_sq, h]
  by_cases hk : k = 0
  · subst hk; rw [ite_eq_left le_rfl, ite_eq_left rfl]; exact Base.Ntt.cB.zero
  · rw [ite_eq_right (by omega), ite_eq_right hk]

/-- **`Z_{R'}(x + 1) = Z_{R'+1}(x)`**, as the prover computes it. -/
theorem rows_eval (x : K) : evalLinearized (rowsVanishing 23) (x + 1) = (Membership.F1.vRows1 P0).eval x := by
  apply ofK_injective
  rw [← map_eval_ofK, Membership.Claims.vRows1_eval Membership.F0.wiring, evalLinearized_eq, tau_length, ofK_sum,
    rowsNextAt_eq, Membership.Claims.foldl_add_eq_sum, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have e1 : ∀ k ∈ range 23, ofK ((rowsVanishing 23).getD k 0 * QuotientSecurity.sq^[k] (x + 1)) =
      ofK ((rowsVanishing 23).getD k 0) * (chain (ofK x) 24).getD k 0 +
        (if k = 0 then ofK ((rowsVanishing 23).getD k 0) else 0) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [Membership.Claims.chain_getD _ (by omega), sq_iterate_add, sq_iterate_one, mul_add, ofK_add, ofK_mul,
      ofK_mul, ofK_sq_iterate]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_ite_eq' (range 23) 0, ite_eq_left (by simp)]
  exact add_comm _ _

/-! ## The numerator -/

section Generic

variable {P : Membership.F1.Params K}

/-- **The numerator** `N = h D_u D_v + rest` (`θ = Y³`). -/
noncomputable def numer (I : Membership.F1.Index P) (st : Membership.F1.Params.Stmt K)
    (g : Membership.F1.WMsg K) (h : E[X]) (α : E) : E[X] :=
  h * (Membership.F1.DuPoly I α * Membership.F1.DvPoly I α) + Membership.F1.restPoly y3 I st g α

theorem exists_pos {y : K} (hy : y ∈ P.T') : ∃ r j, Membership.F1.pos P r j = y := by
  unfold Membership.F1.Params.T' at hy
  rcases mem_union.mp hy with h | h
  · exact ⟨⟨y, h⟩, 0, by simp [Membership.F1.pos]⟩
  · obtain ⟨r, hr, rfl⟩ := mem_image.mp h
    exact ⟨⟨r, hr⟩, 1, by simp [Membership.F1.pos]⟩

/-- `κ` and `z` vanish on `T'` for cells satisfying the instance. -/
theorem kz_pos (st : Membership.F1.Params.Stmt K) (g : Membership.F1.WMsg K)
    (hsat : P.Sat st (Membership.F1.cells P g)) (r : P.R') (j : Fin 2) :
    (Membership.F1.kapPoly P st g).eval (Membership.F1.pos P r j) = 0 ∧
      (Membership.F1.zPoly P g).eval (Membership.F1.pos P r j) = 0 := by
  have hpos : Membership.F1.pos P r j = r.1 ∨ Membership.F1.pos P r j = r.1 + 1 := by
    unfold Membership.F1.pos; split_ifs <;> simp
  rcases hpos with e | e <;> rw [e]
  · refine ⟨Membership.F1.hk0_of P st g r, ?_⟩
    have e := Membership.F1.errOf_row P st g r
    rw [hsat.1 r, mul_zero] at e
    exact e
  · refine ⟨?_, Membership.F1.hz_of P g r⟩
    by_cases hp : ∃ k, P.wiring.pins k = r
    · obtain ⟨k, hk⟩ := hp
      have e := Membership.F1.errOf_pin P st g k
      rw [hsat.2.2 k, CharTwo.add_self_eq_zero, mul_zero] at e
      rw [← hk]
      exact e
    · exact Membership.F1.hk1_of P st g r fun k hk => hp ⟨k, hk⟩

/-- **`N` vanishes on `T'`.** -/
theorem numer_eval_T' (I : Membership.F1.Index P) (st : Membership.F1.Params.Stmt K) (g : Membership.F1.WMsg K)
    (h : E[X]) (α : E) (hsat : P.Sat st (Membership.F1.cells P g))
    (hh : ∀ r j, h.eval (algebraMap K E (Membership.F1.pos P r j)) *
        ((Membership.F1.DuPoly I α).eval (algebraMap K E (Membership.F1.pos P r j)) *
          (Membership.F1.DvPoly I α).eval (algebraMap K E (Membership.F1.pos P r j))) =
      (Membership.F1.mapE (g.u * Membership.F1.SuPoly I) * Membership.F1.DvPoly I α +
        Membership.F1.mapE (g.v.comp (X + 1) * Membership.F1.SvPoly I) * Membership.F1.DuPoly I α).eval
          (algebraMap K E (Membership.F1.pos P r j)))
    {y : K} (hy : y ∈ P.T') : (numer I st g h α).eval (algebraMap K E y) = 0 := by
  obtain ⟨r, j, rfl⟩ := exists_pos hy
  have hk := kz_pos st g hsat r j
  have hY : (Membership.F1.mapE (Membership.F1.kapPoly P st g) * Membership.F1.DvPoly I α +
      Membership.F1.mapE (Membership.F1.zPoly P g)).eval (algebraMap K E (Membership.F1.pos P r j)) = 0 := by
    rw [Polynomial.eval_add, Polynomial.eval_mul, Membership.F1.mapE, Membership.F1.mapE,
      Base.Ntt.mapE_eval, Base.Ntt.mapE_eval, hk.1, hk.2, map_zero, zero_mul, add_zero]
  have hA := hh r j
  unfold numer Membership.F1.restPoly
  rw [Polynomial.eval_add, Polynomial.eval_add,
    show ∀ (t : E) (B : E[X]), (C y3 * B).eval t = y3 * B.eval t from fun t B => by
      rw [Polynomial.eval_mul, Polynomial.eval_C], hY, mul_zero, add_zero,
    show ∀ t : E, (h * (Membership.F1.DuPoly I α * Membership.F1.DvPoly I α)).eval t =
      h.eval t * ((Membership.F1.DuPoly I α).eval t * (Membership.F1.DvPoly I α).eval t) from fun t => by
        rw [Polynomial.eval_mul, Polynomial.eval_mul], hA, CharTwo.add_self_eq_zero]

/-- `Z'` divides what vanishes on `T'`. -/
theorem vT'_dvd (p : E[X]) (hp : ∀ y ∈ P.T', p.eval (algebraMap K E y) = 0) :
    Membership.F1.mapE (Membership.F1.vT' P) ∣ p := by
  unfold Membership.F1.mapE Membership.F1.vT'
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_) (fun y hy => dvd_iff_isRoot.mpr (hp y hy))
  exact Polynomial.pairwise_coprime_X_sub_C (algebraMap K E).injective hab

/-- **`deg N ≤ 3 n' − 1`.** -/
theorem natDegree_numer_le (I : Membership.F1.Index P) (st : Membership.F1.Params.Stmt K)
    (g : Membership.F1.WMsg K) (hu : g.u.natDegree < P.T'.card) (hv : g.v.natDegree < P.T'.card) (h : E[X])
    (hh : h.natDegree < P.T'.card) (α : E) : (numer I st g h α).natDegree ≤ 3 * P.T'.card - 1 := by
  have hN : 22 ≤ P.T'.card := by
    rw [Membership.F1.card_T']; have := Membership.F1.eleven_le_card_R' P; omega
  have hsu := I.hdu
  have hsv := I.hdv
  have hZ : (Membership.F1.vRows1 P).natDegree ≤ P.T'.card :=
    (Membership.F1.natDegree_prod_sub_C_le _ _).trans (by rw [Membership.F1.card_T']; omega)
  have hcp : (Membership.F1.cofPins P).natDegree ≤ P.T'.card :=
    (Membership.F1.natDegree_prod_sub_C_le _ _).trans (card_le_card sdiff_subset)
  have hpin := Membership.F1.natDegree_pinPoly_le P st
  have hX : (X : E[X]).natDegree ≤ 1 := natDegree_X_le
  have hXK : (X : K[X]).natDegree ≤ 1 := natDegree_X_le
  have hCα := (natDegree_C (R := E) α).le
  have hCY := (natDegree_C (R := E) y3).le
  have hCγ := (natDegree_C (R := E) (algebraMap K E (P.γ + 1))).le
  have hCγK := (natDegree_C (R := K) (P.γ + 1)).le
  have hmU := Membership.F1.natDegree_mapE_le (E := E) I.sigmaU
  have hmV := Membership.F1.natDegree_mapE_le (E := E) I.sigmaV
  have hcu := Membership.F1.natDegree_comp_X_add_one_le g.u
  have hcv := Membership.F1.natDegree_comp_X_add_one_le g.v
  generalize P.T'.card = N at hN hu hv hh hsu hsv hZ hcp ⊢
  have hDu : (Membership.F1.DuPoly I α).natDegree ≤ N := by
    unfold Membership.F1.DuPoly
    refine natDegree_mul_le_of_le (m := 1) (n := N - 1) ?_ ?_ |>.trans (by omega)
    · exact natDegree_add_le_of_degree_le (hCα.trans (by omega)) hX
    · exact natDegree_add_le_of_degree_le (hCα.trans (by omega)) (hmU.trans (by omega))
  have hDv : (Membership.F1.DvPoly I α).natDegree ≤ N := by
    unfold Membership.F1.DvPoly
    refine natDegree_mul_le_of_le (m := 1) (n := N - 1) ?_ ?_ |>.trans (by omega)
    · exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (hCα.trans (by omega)) hX)
        (hCγ.trans (by omega))
    · exact natDegree_add_le_of_degree_le (hCα.trans (by omega)) (hmV.trans (by omega))
  have hSu : (Membership.F1.SuPoly I).natDegree ≤ N - 1 := by
    unfold Membership.F1.SuPoly
    exact natDegree_add_le_of_degree_le (hXK.trans (by omega)) (by omega)
  have hSv : (Membership.F1.SvPoly I).natDegree ≤ N - 1 := by
    unfold Membership.F1.SvPoly
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (hXK.trans (by omega))
      (hCγK.trans (by omega))) (by omega)
  have huS : (g.u * Membership.F1.SuPoly I).natDegree ≤ 2 * N - 2 :=
    (natDegree_mul_le_of_le (m := N - 1) (n := N - 1) (by omega) hSu).trans (by omega)
  have hvS : (g.v.comp (X + 1) * Membership.F1.SvPoly I).natDegree ≤ 2 * N - 2 :=
    (natDegree_mul_le_of_le (m := N - 1) (n := N - 1) (hcv.trans (by omega)) hSv).trans (by omega)
  have hkap : (Membership.F1.kapPoly P st g).natDegree ≤ 2 * N - 1 := by
    unfold Membership.F1.kapPoly
    refine (natDegree_mul_le_of_le (m := N) (n := N - 1) hcp ?_).trans (by omega)
    exact natDegree_add_le_of_degree_le (by omega) (hpin.trans (by omega))
  have hG : (Membership.F1.gPoly g).natDegree ≤ 2 * N - 2 := by
    unfold Membership.F1.gPoly
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (by omega) (hcu.trans (by omega))) (hcv.trans (by omega))) ?_
    exact (natDegree_mul_le_of_le (m := N - 1) (n := N - 1) (by omega) (hcv.trans (by omega))).trans
      (by omega)
  have hz : (Membership.F1.zPoly P g).natDegree ≤ 3 * N - 2 := by
    unfold Membership.F1.zPoly
    exact (natDegree_mul_le_of_le hZ hG).trans (by omega)
  have hrest : (Membership.F1.restPoly y3 I st g α).natDegree ≤ 3 * N - 1 := by
    unfold Membership.F1.restPoly
    have t1 := natDegree_mul_le_of_le ((Membership.F1.natDegree_mapE_le (E := E) _).trans huS) hDv
    have t2 := natDegree_mul_le_of_le ((Membership.F1.natDegree_mapE_le (E := E) _).trans hvS) hDu
    have t3 := natDegree_mul_le_of_le ((Membership.F1.natDegree_mapE_le (E := E) _).trans hkap) hDv
    have t4 := (Membership.F1.natDegree_mapE_le (E := E) _).trans hz
    have t5 : (Membership.F1.mapE (Membership.F1.kapPoly P st g) * Membership.F1.DvPoly I α +
        Membership.F1.mapE (Membership.F1.zPoly P g)).natDegree ≤ 3 * N - 1 :=
      natDegree_add_le_of_degree_le (t3.trans (by omega)) (t4.trans (by omega))
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (t1.trans (by omega))
      (t2.trans (by omega))) ?_
    exact (natDegree_mul_le_of_le hCY t5).trans (by omega)
  have hhD := natDegree_mul_le_of_le (show h.natDegree ≤ N - 1 by omega) (natDegree_mul_le_of_le hDu hDv)
  unfold numer
  exact natDegree_add_le_of_degree_le (hhD.trans (by omega)) hrest

/-- **The code's value at a coset point is `Q(x)`**: `quotientCoefficients`' first part, its atoms read. -/
theorem code_point (I : Membership.F1.Index P) (st : Membership.F1.Params.Stmt K) (g : Membership.F1.WMsg K)
    (H Q : E[X]) (α : E) (x u u1 v v1 s1 s2 gam zp fold pinI zr1 : K) (hX : E)
    (hs1 : s1 = I.sigmaU.eval x) (hs2 : s2 = I.sigmaV.eval x) (hgam : gam = P.γ + 1)
    (hu : u = g.u.eval x) (hu1 : u1 = g.u.eval (x + 1)) (hv : v = g.v.eval x) (hv1 : v1 = g.v.eval (x + 1))
    (hrho : zp * fold⁻¹ = (Membership.F1.cofPins P).eval x) (hpin : pinI = (Membership.F1.pinPoly P st).eval x)
    (hzr : zr1 = (Membership.F1.vRows1 P).eval x) (hzp : zp = (Membership.F1.vT' P).eval x) (hz0 : zp ≠ 0)
    (hh : hX = H.eval (ofK x)) (hQ : Membership.F1.mapE (Membership.F1.vT' P) * Q = numer I st g H α) :
    (hX * (pairD α x s1 * pairD α (x + gam) s2) + pairD α (x + gam) s2 * ofK (u * (x + s1)) +
        pairD α x s1 * ofK (v1 * (x + gam + s2)) +
        y3 * (pairD α (x + gam) s2 * ofK (zp * fold⁻¹ * (u + pinI)) + ofK (zr1 * (v + u1 + v1 + u * v1)))) *
      ofK zp⁻¹ = Q.eval (ofK x) := by
  rw [hrho]
  have hZ : (Membership.F1.mapE (Membership.F1.vT' P) : E[X]).eval (ofK x) = ofK zp := by
    rw [hzp]; exact map_eval_ofK _ _
  have hz0' : (ofK zp : E) ≠ 0 := fun h0 => hz0 (ofK_injective (h0.trans ofK_zero.symm))
  have hN : (numer I st g H α).eval (ofK x) = ofK zp * Q.eval (ofK x) := by
    rw [← hQ, Polynomial.eval_mul, hZ]
  rw [Membership.Claims.ofK_inv, eq_comm, eq_mul_inv_iff_mul_eq₀ hz0', mul_comm (Q.eval (ofK x)), ← hN]
  subst hs1 hs2 hgam hu hu1 hv hv1 hpin hzr hh
  unfold numer Membership.F1.restPoly Membership.F1.DuPoly Membership.F1.DvPoly Membership.F1.SuPoly
    Membership.F1.SvPoly Membership.F1.kapPoly Membership.F1.zPoly Membership.F1.gPoly pairD
  simp only [ofK_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Membership.F1.mapE, Base.Ntt.mapE_eval, Polynomial.eval_comp, Polynomial.eval_one, map_add, map_mul]
  ring

/-- `D_u D_v` at a coset point. -/
theorem code_point2 (I : Membership.F1.Index P) (α : E) (x s1 s2 gam : K)
    (hs1 : s1 = I.sigmaU.eval x) (hs2 : s2 = I.sigmaV.eval x) (hgam : gam = P.γ + 1) :
    pairD α x s1 * pairD α (x + gam) s2 =
      (Membership.F1.DuPoly I α * Membership.F1.DvPoly I α).eval (ofK x) := by
  subst hs1 hs2 hgam
  unfold Membership.F1.DuPoly Membership.F1.DvPoly pairD
  simp only [ofK_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Membership.F1.mapE, Base.Ntt.mapE_eval, map_add]
  ring

end Generic

/-! ## The deployed instance -/

/-- The vanishing polynomial of `T'`, mapped to `E`, is `digitPoly 23`. -/
theorem mapE_vT' : Membership.F1.mapE (Membership.F1.vT' P0) = (digitPoly 23 : E[X]) := by
  rw [Membership.F1.mapE, Membership.Claims.vT'_eq, Base.Ntt.map_digitPoly]

theorem monic_vT' : (Membership.F1.mapE (Membership.F1.vT' P0) : E[X]).Monic := by
  rw [mapE_vT']; exact digit_monic 23

theorem natDegree_vT' : (Membership.F1.mapE (Membership.F1.vT' P0) : E[X]).natDegree = 2 ^ 23 := by
  rw [mapE_vT']; exact digit_natDegree 23

theorem vT'_eval_K (x : K) : (Membership.F1.vT' P0).eval x = QuotientSecurity.sq^[23] x := by
  rw [Membership.Claims.vT'_eq, digitPoly_eval]

theorem xc_not_mem {i : ℕ} (hi : i < 2 ^ 24) : xc i ∉ P0.T' := fun h => by
  have e := Membership.F1.vT'_eval_eq_zero P0 h
  rw [vT'_eval_K] at e
  exact w23_coset_ne hi e

/-- **The quotient** `Q = N / Z'`. -/
noncomputable def quot (st : Membership.F1.Params.Stmt K) (g : Membership.F1.WMsg K) (h : E[X]) (α : E) : E[X] :=
  numer I0 st g h α /ₘ Membership.F1.mapE (Membership.F1.vT' P0)

/-- If the numerator vanishes on `T'`, the vanishing polynomial times `quot` is the numerator. -/
theorem mul_quot (st : Membership.F1.Params.Stmt K) (g : Membership.F1.WMsg K) (h : E[X]) (α : E)
    (hN : ∀ y ∈ P0.T', (numer I0 st g h α).eval (algebraMap K E y) = 0) :
    Membership.F1.mapE (Membership.F1.vT' P0) * quot st g h α = numer I0 st g h α := by
  have h0 : numer I0 st g h α %ₘ Membership.F1.mapE (Membership.F1.vT' P0) = 0 :=
    (modByMonic_eq_zero_iff_dvd monic_vT').mpr (vT'_dvd _ hN)
  have := modByMonic_add_div (numer I0 st g h α) (Membership.F1.mapE (Membership.F1.vT' P0))
  rw [h0, zero_add] at this
  exact this

/-- The quotient has degree below `2^24` when the numerator has degree at most `3·2^23 - 1`. -/
theorem natDegree_quot (st : Membership.F1.Params.Stmt K) (g : Membership.F1.WMsg K) (h : E[X]) (α : E)
    (hd : (numer I0 st g h α).natDegree ≤ 3 * 2 ^ 23 - 1) : (quot st g h α).natDegree < 2 ^ 24 := by
  rw [quot, natDegree_divByMonic _ monic_vT', natDegree_vT']
  omega

/-! ## `D_u D_v`'s top coefficient -/

theorem coeff_lin_one (a b : E) : ((C a + X + C b : E[X])).coeff 1 = 1 := by
  rw [coeff_add, coeff_add, coeff_C, coeff_C, coeff_X_one]; simp

theorem natDegree_sigma (p : K[X]) (hp : p.natDegree < P0.T'.card) :
    (Membership.F1.mapE p : E[X]).natDegree ≤ 2 ^ 23 - 1 := by
  have := Membership.F1.natDegree_mapE_le (E := E) p
  rw [Membership.Claims.card_T'] at hp
  omega

/-- **`D_u D_v`'s coefficient `2^24` is `c_u c_v`.** -/
theorem coeff_DuDv_top (α : E) :
    (Membership.F1.DuPoly I0 α * Membership.F1.DvPoly I0 α).coeff (2 ^ 24) = ofK sigmaTop := by
  have hsu := natDegree_sigma I0.sigmaU I0.hdu
  have hsv := natDegree_sigma I0.sigmaV I0.hdv
  have hc : ∀ a : E, (C a : E[X]).natDegree ≤ 1 := fun a => (natDegree_C a).le.trans (Nat.zero_le 1)
  have hc' : ∀ a : E, (C a : E[X]).natDegree ≤ 2 ^ 23 - 1 := fun a => (natDegree_C a).le.trans (Nat.zero_le _)
  have hlin : ∀ a b : E, (C a + X + C b : E[X]).natDegree ≤ 1 := fun a b =>
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (hc a) natDegree_X_le) (hc b)
  have e : Membership.F1.DuPoly I0 α * Membership.F1.DvPoly I0 α =
      ((C α + X + C 0) * (C α + X + C (algebraMap K E (P0.γ + 1)))) *
        ((C α + Membership.F1.mapE I0.sigmaU) * (C α + Membership.F1.mapE I0.sigmaV)) := by
    unfold Membership.F1.DuPoly Membership.F1.DvPoly; rw [C_0, add_zero]; ring
  have hA : ((C α + X + C 0) * (C α + X + C (algebraMap K E (P0.γ + 1)))).natDegree ≤ 1 + 1 :=
    natDegree_mul_le_of_le (hlin _ _) (hlin _ _)
  have hB : ((C α + Membership.F1.mapE I0.sigmaU) * (C α + Membership.F1.mapE I0.sigmaV) : E[X]).natDegree ≤
      (2 ^ 23 - 1) + (2 ^ 23 - 1) :=
    natDegree_mul_le_of_le (natDegree_add_le_of_degree_le (hc' α) hsu) (natDegree_add_le_of_degree_le (hc' α) hsv)
  have htopU : (Membership.F1.mapE I0.sigmaU : E[X]).coeff (2 ^ 23 - 1) =
      ofK (deployedIndex.sigmaU.getD (2 ^ 23 - 1) 0) := by
    rw [I0_sigmaU, Membership.F1.mapE, map_nov, coeff_nov_top, algebraMap_apply_eq_ofK]
  have htopV : (Membership.F1.mapE I0.sigmaV : E[X]).coeff (2 ^ 23 - 1) =
      ofK (deployedIndex.sigmaV.getD (2 ^ 23 - 1) 0) := by
    rw [I0_sigmaV, Membership.F1.mapE, map_nov, coeff_nov_top, algebraMap_apply_eq_ofK]
  rw [e, show (2 ^ 24 : ℕ) = (1 + 1) + ((2 ^ 23 - 1) + (2 ^ 23 - 1)) by norm_num,
    coeff_mul_add_eq_of_natDegree_le hA hB, coeff_mul_add_eq_of_natDegree_le (hlin _ _) (hlin _ _),
    coeff_mul_add_eq_of_natDegree_le (natDegree_add_le_of_degree_le (hc' α) hsu)
      (natDegree_add_le_of_degree_le (hc' α) hsv),
    coeff_lin_one, coeff_lin_one, coeff_add, coeff_add, coeff_C, ite_eq_right (show ¬ (2 ^ 23 - 1 = 0) by norm_num),
    zero_add, htopU, htopV, sigmaTop, ofK_mul]
  ring

theorem natDegree_DuDv (α : E) :
    (Membership.F1.DuPoly I0 α * Membership.F1.DvPoly I0 α).natDegree ≤ 2 ^ 24 := by
  have hsu := natDegree_sigma I0.sigmaU I0.hdu
  have hsv := natDegree_sigma I0.sigmaV I0.hdv
  have hc : ∀ a : E, (C a : E[X]).natDegree ≤ 1 := fun a => (natDegree_C a).le.trans (Nat.zero_le 1)
  have hc' : ∀ a : E, (C a : E[X]).natDegree ≤ 2 ^ 23 - 1 := fun a => (natDegree_C a).le.trans (Nat.zero_le _)
  have hDu : (Membership.F1.DuPoly I0 α).natDegree ≤ 1 + (2 ^ 23 - 1) := by
    unfold Membership.F1.DuPoly
    exact natDegree_mul_le_of_le (natDegree_add_le_of_degree_le (hc α) natDegree_X_le)
      (natDegree_add_le_of_degree_le (hc' α) hsu)
  have hDv : (Membership.F1.DvPoly I0 α).natDegree ≤ 1 + (2 ^ 23 - 1) := by
    unfold Membership.F1.DvPoly
    exact natDegree_mul_le_of_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (hc α) natDegree_X_le) (hc _)) (natDegree_add_le_of_degree_le (hc' α) hsv)
  exact (natDegree_mul_le_of_le hDu hDv).trans (by norm_num)

/-- `L = D_u D_v − c_u c_v w₂₄`. -/
noncomputable def lowDD (α : E) : E[X] :=
  Membership.F1.DuPoly I0 α * Membership.F1.DvPoly I0 α - C (ofK sigmaTop) * digitPoly 24

/-- **`deg L < 2^24`.** -/
theorem natDegree_lowDD (α : E) : (lowDD α).natDegree < 2 ^ 24 := by
  have hc : ∀ m, 2 ^ 24 ≤ m → (lowDD α).coeff m = 0 := by
    intro m hm
    unfold lowDD
    rw [coeff_sub, coeff_C_mul]
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · have h1 := (digit_monic (F := E) 24).coeff_natDegree
      rw [digit_natDegree] at h1
      rw [coeff_DuDv_top α, h1, mul_one, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_DuDv α).trans_lt hlt),
        coeff_eq_zero_of_natDegree_lt (by rw [digit_natDegree]; exact hlt), mul_zero, sub_zero]
  by_cases h0 : lowDD α = 0
  · rw [h0, natDegree_zero]; norm_num
  · exact (natDegree_lt_iff_degree_lt h0).mpr ((degree_lt_iff_coeff_zero _ _).mpr hc)

/-! ## `quotientCoefficients` -/

/-- `quotientCoefficients`' pair at the coset point `i`: `N(x)/Z'(x)` and `D_u D_v(x)`. -/
noncomputable def qPair (m : ℕ) (words : List K) (uX vX suX svX : Array K) (hX : Array E) (α : E) (i : ℕ) :
    E × E :=
  let x := cosetOffset m + point i
  let gamma := gamma1 (2 ^ (m - 1))
  let (u, v) := (uX.getD i 0, vX.getD i 0)
  let (u1, v1) := (uX.getD (i ^^^ 1) 0, vX.getD (i ^^^ 1) 0)
  let (s1, s2) := (suX.getD i 0, svX.getD i 0)
  let du := pairD α x s1
  let dv := pairD α (x + gamma) s2
  let zp := (chain x m).getD (m - 1) 0
  let rho := zp * (pinPoints.foldl (fun acc p ↦ acc * (x + p)) 1)⁻¹
  let pin := rho * (u + pinInterpolantAt (anchorValues words) x)
  let g := v + u1 + v1 + u * v1
  let copy := hX.getD i 0 * (du * dv) + dv * ofK (u * (x + s1)) + du * ofK (v1 * (x + gamma + s2))
  ((copy + y3 * (dv * ofK pin + ofK (evalLinearized (rowsVanishing (m - 1)) (x + 1) * g))) * ofK zp⁻¹, du * dv)

/-- The coset values of an array at `m` variables, `2 n'` points. -/
noncomputable abbrev cv {M : Type} [Scalable M] [Zero M] (m : ℕ) (a : Array M) : Array M :=
  values m (cosetOffset m) (padTo a (2 * 2 ^ (m - 1)))

/-- The pairs of `quotientCoefficients` at `m` variables. -/
noncomputable abbrev qParts (m : ℕ) (index : Index) (words : List K) (uC vC : Array K) (hC : Array E) (α : E) :
    Array (E × E) :=
  Array.ofFn (n := 2 * 2 ^ (m - 1)) fun i ↦
    qPair m words (cv m uC) (cv m vC) (cv m index.sigmaU) (cv m index.sigmaV) (cv m hC) α i.val

theorem quotientCoefficients_fst (index : Index) (words : List K) (uC vC : Array K) (hC : Array E) (α : E) :
    (quotientCoefficients index words uC vC hC α).1 =
      coefficients index.vars (cosetOffset index.vars) ((qParts index.vars index words uC vC hC α).map (·.1)) :=
  rfl

theorem quotientCoefficients_snd (index : Index) (words : List K) (uC vC : Array K) (hC : Array E) (α : E) :
    (quotientCoefficients index words uC vC hC α).2 =
      coefficients index.vars (cosetOffset index.vars) ((qParts index.vars index words uC vC hC α).map (·.2)) :=
  rfl

/-- The mapped `qParts` has `2^24` entries. -/
theorem qParts_size (index : Index) (words : List K) (uC vC : Array K) (hC : Array E) (α : E) (f : E × E → E) :
    ((qParts 24 index words uC vC hC α).map f).size = 2 ^ 24 := by
  rw [Array.size_map, Array.size_ofFn]; norm_num

/-- Entry `i` of the mapped `qParts` is `f` of `qPair` at `i`. -/
theorem qParts_getD (index : Index) (words : List K) (uC vC : Array K) (hC : Array E) (α : E) (f : E × E → E)
    {i : ℕ} (hi : i < 2 ^ 24) :
    ((qParts 24 index words uC vC hC α).map f).getD i 0 =
      f (qPair 24 words (cv 24 uC) (cv 24 vC) (cv 24 index.sigmaU) (cv 24 index.sigmaV) (cv 24 hC) α i) := by
  rw [Array.map_ofFn]
  exact getD_ofFn _ (lt_of_lt_of_eq hi (by norm_num)) 0

/-! ## The honest run -/

section Run

variable (st : Statement) (u v : Array K) (hu : u.size = 2 ^ 23) (hv : v.size = 2 ^ 23) (α : E)

/-- `q`'s coefficients. -/
noncomputable abbrev qC : Array E :=
  (quotientCoefficients deployedIndex st.words (coefficients 23 0 u) (coefficients 23 0 v) (hC u v α) α).1

/-- `D_u D_v`'s coefficients. -/
noncomputable abbrev ddC : Array E :=
  (quotientCoefficients deployedIndex st.words (coefficients 23 0 u) (coefficients 23 0 v) (hC u v α) α).2

include hu in
theorem cv_u {i : ℕ} (hi : i < 2 ^ 24) : (cv 24 (coefficients 23 0 u)).getD i 0 = (msg₁ u v).u.eval (xc i) := by
  rw [cv, values_pad_K _ (by rw [Base.Ntt.coefficients_size, hu]) (by norm_num) hi, msg₁_u]

include hv in
theorem cv_v {i : ℕ} (hi : i < 2 ^ 24) : (cv 24 (coefficients 23 0 v)).getD i 0 = (msg₁ u v).v.eval (xc i) := by
  rw [cv, values_pad_K _ (by rw [Base.Ntt.coefficients_size, hv]) (by norm_num) hi, msg₁_v]

/-- The coset values of `sigmaU` are those of the instance's `σ_u`. -/
theorem cv_sigmaU {i : ℕ} (hi : i < 2 ^ 24) : (cv 24 deployedIndex.sigmaU).getD i 0 = I0.sigmaU.eval (xc i) := by
  rw [cv, values_pad_K _ Membership.Claims.sigmaU_size (by norm_num) hi, I0_sigmaU]

/-- The coset values of `sigmaV` are those of the instance's `σ_v`. -/
theorem cv_sigmaV {i : ℕ} (hi : i < 2 ^ 24) : (cv 24 deployedIndex.sigmaV).getD i 0 = I0.sigmaV.eval (xc i) := by
  rw [cv, values_pad_K _ Membership.Claims.sigmaV_size (by norm_num) hi, I0_sigmaV]

theorem cv_h {i : ℕ} (hi : i < 2 ^ 24) : (cv 24 (hC u v α)).getD i 0 = (hPoly u v α).eval (ofK (xc i)) := by
  rw [cv, values_pad_E _ (hC_size u v α) (by norm_num) hi]

theorem zp_eq (i : ℕ) : (chain (xc i) 24).getD (24 - 1) 0 = (Membership.F1.vT' P0).eval (xc i) := by
  rw [vT'_eval_K]; exact Membership.Claims.chain_getD _ (by norm_num)

include hu hv in
/-- **`q`'s value at the coset point `i` is `Q(x_i)`.** -/
theorem qPair_fst (Q : E[X])
    (hQ : Membership.F1.mapE (Membership.F1.vT' P0) * Q =
      numer I0 (Membership.F0.stmtOf st) (msg₁ u v) (hPoly u v α) α) {i : ℕ} (hi : i < 2 ^ 24) :
    (qPair 24 st.words (cv 24 (coefficients 23 0 u)) (cv 24 (coefficients 23 0 v)) (cv 24 deployedIndex.sigmaU)
        (cv 24 deployedIndex.sigmaV) (cv 24 (hC u v α)) α i).1 = Q.eval (ofK (xc i)) := by
  have hu1 : (cv 24 (coefficients 23 0 u)).getD (i ^^^ 1) 0 = (msg₁ u v).u.eval (xc i + 1) := by
    rw [cv_u u v hu (xor_one_lt hi (by norm_num)), xc_xor_one]
  have hv1 : (cv 24 (coefficients 23 0 v)).getD (i ^^^ 1) 0 = (msg₁ u v).v.eval (xc i + 1) := by
    rw [cv_v u v hv (xor_one_lt hi (by norm_num)), xc_xor_one]
  have hrho : (chain (xc i) 24).getD (24 - 1) 0 * (pinPoints.foldl (fun acc p ↦ acc * (xc i + p)) 1)⁻¹ =
      (Membership.F1.cofPins P0).eval (xc i) := by
    rw [zp_eq]; exact rho_eval _ (xc_not_mem hi)
  have hz0 : (chain (xc i) 24).getD (24 - 1) 0 ≠ 0 := by
    rw [zp_eq, vT'_eval_K]; exact w23_coset_ne hi
  exact code_point I0 (Membership.F0.stmtOf st) (msg₁ u v) (hPoly u v α) Q α (xc i) _ _ _ _ _ _ _ _ _ _ _ _
    (cv_sigmaU hi) (cv_sigmaV hi) gamma1_eq' (cv_u u v hu hi) hu1 (cv_v u v hv hi) hv1 hrho
    (pinInterp_eval st (xc i)) (rows_eval (xc i)) (zp_eq i) hz0 (cv_h u v α hi) hQ

/-- **`D_u D_v`'s value at the coset point `i`.** -/
theorem qPair_snd {i : ℕ} (hi : i < 2 ^ 24) :
    (qPair 24 st.words (cv 24 (coefficients 23 0 u)) (cv 24 (coefficients 23 0 v)) (cv 24 deployedIndex.sigmaU)
        (cv 24 deployedIndex.sigmaV) (cv 24 (hC u v α)) α i).2 =
      (Membership.F1.DuPoly I0 α * Membership.F1.DvPoly I0 α).eval (ofK (xc i)) :=
  code_point2 I0 α (xc i) _ _ _ (cv_sigmaU hi) (cv_sigmaV hi) gamma1_eq'

theorem qC_eq : qC st u v α = coefficients 24 (cosetOffset 24)
    ((qParts 24 deployedIndex st.words (coefficients 23 0 u) (coefficients 23 0 v) (hC u v α) α).map (·.1)) := by
  rw [qC, quotientCoefficients_fst, deployedIndex_vars]

/-- `ddC` interpolates the second components of `qParts` on the coset. -/
theorem ddC_eq : ddC st u v α = coefficients 24 (cosetOffset 24)
    ((qParts 24 deployedIndex st.words (coefficients 23 0 u) (coefficients 23 0 v) (hC u v α) α).map (·.2)) := by
  rw [ddC, quotientCoefficients_snd, deployedIndex_vars]

include hu hv in
/-- **`q`'s coefficients hold `Q = N / Z'`.** -/
theorem nov_qC (Q : E[X]) (hQd : Q.natDegree < 2 ^ 24)
    (hQ : Membership.F1.mapE (Membership.F1.vT' P0) * Q =
      numer I0 (Membership.F0.stmtOf st) (msg₁ u v) (hPoly u v α) α) :
    nov 0 24 (fun j => (qC st u v α).getD j 0) = Q := by
  refine coset_ext24 (natDegree_nov_lt 24 _) hQd fun i hi => ?_
  rw [qC_eq]
  refine (nov_coefficients_E (m := 24) (by decide) (cosetOffset 24) _ (qParts_size _ _ _ _ _ _ _) hi).trans ?_
  rw [qParts_getD _ _ _ _ _ _ _ hi]
  exact qPair_fst st u v hu hv α Q hQ hi

/-- **`D_u D_v`'s coefficients hold `L + c_u c_v`.** -/
theorem nov_ddC : nov 0 24 (fun j => (ddC st u v α).getD j 0) = lowDD α + C (ofK sigmaTop) := by
  refine coset_ext24 (natDegree_nov_lt 24 _)
    ((natDegree_add_le_of_degree_le (Nat.le_pred_of_lt (natDegree_lowDD α))
      ((natDegree_C _).le.trans (Nat.zero_le _))).trans_lt (by norm_num)) fun i hi => ?_
  rw [ddC_eq]
  refine (nov_coefficients_E (m := 24) (by decide) (cosetOffset 24) _ (qParts_size _ _ _ _ _ _ _) hi).trans ?_
  rw [qParts_getD _ _ _ _ _ _ _ hi, qPair_snd st u v α hi, lowDD]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
  rw [digit24_coset hi]
  ring

end Run

end Membership.Completeness.Honest

/-! ## Axioms -/

/-- info: 'Membership.Completeness.Honest.nov_qC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Honest.nov_qC

/-- info: 'Membership.Completeness.Honest.nov_ddC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Honest.nov_ddC

/-- info: 'Membership.Completeness.Honest.numer_eval_T'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Honest.numer_eval_T'

end
