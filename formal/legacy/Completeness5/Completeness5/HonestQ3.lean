-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q; `docs/membership/V5Z.md` §2): the honest quotient as a polynomial, after
-- `E2ECompleteness/PcsHQuot.lean` (`Q0`, `Z_mul_Q0`, `natDegree_Q0`) for today's protocol.
import Completeness5.HonestQ2
import Kc3.Conic

/-!
# The honest numerator and quotient

On the deployed instance `P5`, for an index `I`, a first message `g` satisfying `P5` at the statement's pins, and
`h` the copy sum's quotient on `T'` (`HIface`'s identity):

* `numer_eval_T'`: the numerator `N = h D_u D_v + rest` (`rest` with `θ = Y³`) vanishes on `T'`: its copy part by
  `h`'s identity, its `Y³` part since `κ` vanishes on `R'` and on the rows' `C` positions but the pins', where the
  pins hold, and `z` on `R' + 1` and on `R'` where the gates hold (`Kc5/Identity.lean`);
* `natDegree_numer`: `deg N < 3 · 2^23`;
* `quot`, `mul_quot`, `natDegree_quot`: `N = Z' Q`, `deg Q < 2^24`;
* `coeff_DuDv_top`, `natDegree_low`: `D_u D_v = L + c_u c_v w₂₄` with `deg L < 2^24`, `c_u c_v` the half-wirings'
  top coefficients' product (`sigmaTop`).
-/

open Finset Polynomial
open LeanVM.Parameters LeanVM.Protocol
open PcsQuotient PcsQuotient.Domain QuotientSecurity
open E2ECompleteness.Pcs

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder Kc3Circuit.membershipBuild PcsQuotient.membership
  PcsQuotient5.membership5 PcsQuotient5.circuitV5c

namespace PcsQuotient5.C5.HonestQ

/-- **The numerator** `N = h D_u D_v + rest` (`θ = Y³`). -/
noncomputable def numer {P : V5zCore.Kc5.Params K} (I : Kc5.Index P) (st : V5zCore.Kc5.Params.Stmt K) (g : Kc5.WMsg K) (h : E[X]) (α : E) :
    E[X] :=
  h * (Kc5.DuPoly I α * Kc5.DvPoly I α) + Kc5.restPoly y3 I st g α

/-- **`N` vanishes on `T'`.** -/
theorem numer_eval_T' {P : V5zCore.Kc5.Params K} (I : Kc5.Index P) (st : V5zCore.Kc5.Params.Stmt K)
    (g : Kc5.WMsg K) (h : E[X]) (α : E)
    (hsat : P.Sat st (Kc5.cells P g))
    (hh : ∀ y ∈ P.T', h.eval (algebraMap K E y) *
        ((Kc5.DuPoly I α).eval (algebraMap K E y) * (Kc5.DvPoly I α).eval (algebraMap K E y)) =
      (Kc5.mapE (g.u * Kc5.SuPoly I) * Kc5.DvPoly I α +
        Kc5.mapE (g.v.comp (X + 1) * Kc5.SvPoly I) * Kc5.DuPoly I α).eval (algebraMap K E y))
    {y : K} (hy : y ∈ P.T') : (numer I st g h α).eval (algebraMap K E y) = 0 := by
  have hk : (Kc5.kapPoly P st g).eval y = 0 ∧ (Kc5.zPoly P g).eval y = 0 := by
    rcases Finset.mem_union.mp hy with hr | hr
    · refine ⟨Kc5.hk0_of P st g ⟨y, hr⟩, ?_⟩
      have e := Kc5.errOf_row P st g ⟨y, hr⟩
      rw [hsat.1 ⟨y, hr⟩, mul_zero] at e
      exact e
    · obtain ⟨r, hr', rfl⟩ := Finset.mem_image.mp hr
      refine ⟨?_, Kc5.hz_of P g ⟨r, hr'⟩⟩
      by_cases hp : ∃ k, P.wiring.pins k = ⟨r, hr'⟩
      · obtain ⟨k, hk⟩ := hp
        have e := Kc5.errOf_pin P st g k
        rw [hsat.2.2 k, CharTwo.add_self_eq_zero, mul_zero] at e
        have h1 : (P.wiring.pins k).1 = r := congrArg Subtype.val hk
        rw [← h1]
        exact e
      · exact Kc5.hk1_of P st g ⟨r, hr'⟩ fun k hk => hp ⟨k, hk⟩
  have hY : (Kc5.mapE (Kc5.kapPoly P st g) * Kc5.DvPoly I α + Kc5.mapE (Kc5.zPoly P g)).eval
      (algebraMap K E y) = 0 := by
    rw [Polynomial.eval_add, Polynomial.eval_mul, Kc5.mapE, Kc5.mapE, Kc5.mapE_eval, Kc5.mapE_eval, hk.1, hk.2,
      map_zero, zero_mul, add_zero]
  have hA := hh y hy
  unfold numer Kc5.restPoly
  rw [Polynomial.eval_add, Polynomial.eval_add,
    show ∀ (t : E) (B : E[X]), (C y3 * B).eval t = y3 * B.eval t from fun t B => by
      rw [Polynomial.eval_mul, Polynomial.eval_C], hY, mul_zero, add_zero,
    show ∀ t : E, (h * (Kc5.DuPoly I α * Kc5.DvPoly I α)).eval t =
      h.eval t * ((Kc5.DuPoly I α).eval t * (Kc5.DvPoly I α).eval t) from fun t => by
        rw [Polynomial.eval_mul, Polynomial.eval_mul], hA, CharTwo.add_self_eq_zero]

/-- `Z'` divides what vanishes on `T'`. -/
theorem vT'_dvd {P : V5zCore.Kc5.Params K} (p : E[X]) (hp : ∀ y ∈ P.T', p.eval (algebraMap K E y) = 0) :
    Kc5.mapE (Kc5.vT' P) ∣ p := by
  unfold Kc5.mapE Kc5.vT'
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_) (fun y hy => dvd_iff_isRoot.mpr (hp y hy))
  exact Polynomial.pairwise_coprime_X_sub_C (algebraMap K E).injective hab

/-! ## Degrees -/

theorem cdeg (a : E) (n : ℕ) : (C a).natDegree ≤ n := (natDegree_C a).le.trans (Nat.zero_le n)

theorem cdegK (a : K) (n : ℕ) : (C a).natDegree ≤ n := (natDegree_C a).le.trans (Nat.zero_le n)

theorem mapdeg {p : K[X]} {n : ℕ} (hp : p.natDegree ≤ n) : (Kc5.mapE p : E[X]).natDegree ≤ n :=
  natDegree_map_le.trans hp

theorem card_T'_P5 : P5.T'.card = 2 ^ 23 := by rw [T'_P5, card_halfT]

theorem natDegree_prod_X_sub_C (s : Finset K) (f : K → K) : (∏ y ∈ s, (X - C (f y))).natDegree ≤ s.card := by
  rw [natDegree_prod_of_monic s _ fun y _ => monic_X_sub_C (f y)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, le_refl]

theorem natDegree_cofPins : (Kc5.cofPins P5).natDegree ≤ 2 ^ 23 := by
  unfold Kc5.cofPins
  refine (natDegree_prod_X_sub_C _ id).trans ?_
  rw [← card_T'_P5]
  exact Finset.card_le_card Finset.sdiff_subset

theorem natDegree_vRows1 : (Kc5.vRows1 P5).natDegree ≤ 2 ^ 22 := by
  unfold Kc5.vRows1
  refine (natDegree_prod_X_sub_C _ (· + 1)).trans ?_
  exact (Kc5.ofCantor5_card_R' Kc5Circuit.cB 22 (by norm_num) Kc5Deployed.wiring5).le

theorem natDegree_pinPoly (st : V5zCore.Kc5.Params.Stmt K) : (Kc5.pinPoly P5 st).natDegree ≤ 10 := by
  have hd := Lagrange.degree_interpolate_lt (s := (univ : Finset (Fin V5zCore.Kc5.pinCount))) (v := Kc5.pinPos P5)
    st (pinPos_injective.injOn)
  rw [Finset.card_univ, Fintype.card_fin] at hd
  exact natDegree_le_iff_coeff_eq_zero.mpr fun N hN =>
    (degree_lt_iff_coeff_zero _ _).mp hd N (by simp only [V5zCore.Kc5.pinCount]; omega)

theorem natDegree_Du (I : Kc5.Index P5) (α : E) : (Kc5.DuPoly I α).natDegree ≤ 2 ^ 23 := by
  have hs : I.sigmaU.natDegree ≤ 2 ^ 23 - 1 := by have := I.hdu; rw [card_T'_P5] at this; omega
  unfold Kc5.DuPoly
  refine (natDegree_mul_le_of_le (natDegree_add_le_of_degree_le (cdeg α 1) natDegree_X_le)
    (natDegree_add_le_of_degree_le (cdeg α _) (mapdeg hs))).trans ?_
  omega

theorem natDegree_Dv (I : Kc5.Index P5) (α : E) : (Kc5.DvPoly I α).natDegree ≤ 2 ^ 23 := by
  have hs : I.sigmaV.natDegree ≤ 2 ^ 23 - 1 := by have := I.hdv; rw [card_T'_P5] at this; omega
  unfold Kc5.DvPoly
  refine (natDegree_mul_le_of_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (cdeg α 1) natDegree_X_le) (cdeg _ 1))
    (natDegree_add_le_of_degree_le (cdeg α _) (mapdeg hs))).trans ?_
  omega

/-- **`deg N < 3 · 2^23`.** -/
theorem natDegree_numer (I : Kc5.Index P5) (st : V5zCore.Kc5.Params.Stmt K) (g : Kc5.WMsg K) (h : E[X]) (α : E)
    (hu : g.u.natDegree < 2 ^ 23) (hv : g.v.natDegree < 2 ^ 23) (hh : h.natDegree < 2 ^ 23) :
    (numer I st g h α).natDegree ≤ 3 * 2 ^ 23 - 1 := by
  have hsu : I.sigmaU.natDegree ≤ 2 ^ 23 - 1 := by have := I.hdu; rw [card_T'_P5] at this; omega
  have hsv : I.sigmaV.natDegree ≤ 2 ^ 23 - 1 := by have := I.hdv; rw [card_T'_P5] at this; omega
  have hu' : g.u.natDegree ≤ 2 ^ 23 - 1 := by omega
  have hv' : g.v.natDegree ≤ 2 ^ 23 - 1 := by omega
  have hDu := natDegree_Du I α
  have hDv := natDegree_Dv I α
  have hSu : (Kc5.SuPoly I).natDegree ≤ 2 ^ 23 - 1 :=
    natDegree_add_le_of_degree_le (natDegree_X_le.trans (by norm_num)) hsu
  have hSv : (Kc5.SvPoly I).natDegree ≤ 2 ^ 23 - 1 :=
    natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_X_le.trans (by norm_num))
      (cdegK _ _)) hsv
  have h1 : (h * (Kc5.DuPoly I α * Kc5.DvPoly I α)).natDegree ≤ 3 * 2 ^ 23 - 1 :=
    (natDegree_mul_le_of_le (by omega : h.natDegree ≤ 2 ^ 23 - 1) (natDegree_mul_le_of_le hDu hDv)).trans
      (by norm_num)
  have h2 : (Kc5.mapE (g.u * Kc5.SuPoly I) * Kc5.DvPoly I α).natDegree ≤ 3 * 2 ^ 23 - 1 :=
    (natDegree_mul_le_of_le (mapdeg (natDegree_mul_le_of_le hu' hSu)) hDv).trans (by norm_num)
  have hX1 : ((X : K[X]) + 1).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le natDegree_X_le (natDegree_one.le.trans (Nat.zero_le 1))
  have hcomp : ∀ p : K[X], p.natDegree ≤ 2 ^ 23 - 1 → (p.comp (X + 1)).natDegree ≤ 2 ^ 23 - 1 := fun p hp =>
    natDegree_comp_le.trans ((Nat.mul_le_mul hp hX1).trans (by norm_num))
  have h3 : (Kc5.mapE (g.v.comp (X + 1) * Kc5.SvPoly I) * Kc5.DuPoly I α).natDegree ≤ 3 * 2 ^ 23 - 1 :=
    (natDegree_mul_le_of_le (mapdeg (natDegree_mul_le_of_le (hcomp _ hv') hSv)) hDu).trans (by norm_num)
  have hpin : (g.u + Kc5.pinPoly P5 st).natDegree ≤ 2 ^ 23 - 1 :=
    natDegree_add_le_of_degree_le hu' ((natDegree_pinPoly st).trans (by norm_num))
  have h4 : (Kc5.mapE (Kc5.kapPoly P5 st g) * Kc5.DvPoly I α).natDegree ≤ 3 * 2 ^ 23 - 1 := by
    rw [Kc5.kapPoly]
    exact (natDegree_mul_le_of_le (mapdeg (natDegree_mul_le_of_le natDegree_cofPins hpin)) hDv).trans
      (by norm_num)
  have hG : (Kc5.gPoly g).natDegree ≤ 2 * (2 ^ 23 - 1) := by
    rw [Kc5.gPoly]
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (hv'.trans (by norm_num)) ((hcomp _ hu').trans (by norm_num))) ((hcomp _ hv').trans (by norm_num)))
      ((natDegree_mul_le_of_le hu' (hcomp _ hv')).trans (by norm_num))
  have h5 : (Kc5.mapE (Kc5.zPoly P5 g) : E[X]).natDegree ≤ 3 * 2 ^ 23 - 1 := by
    rw [Kc5.zPoly]
    exact (mapdeg (natDegree_mul_le_of_le natDegree_vRows1 hG)).trans (by norm_num)
  rw [numer, Kc5.restPoly]
  exact natDegree_add_le_of_degree_le h1 (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le h2 h3)
    ((natDegree_mul_le_of_le (cdeg y3 0) (natDegree_add_le_of_degree_le h4 h5)).trans (by norm_num)))

/-! ## The quotient -/

/-- **The quotient** `Q = N / Z'`. -/
noncomputable def quot (I : Kc5.Index P5) (st : V5zCore.Kc5.Params.Stmt K) (g : Kc5.WMsg K) (h : E[X]) (α : E) :
    E[X] :=
  numer I st g h α /ₘ Kc5.mapE (Kc5.vT' P5)

theorem mul_quot (I : Kc5.Index P5) (st : V5zCore.Kc5.Params.Stmt K) (g : Kc5.WMsg K) (h : E[X]) (α : E)
    (hN : ∀ y ∈ P5.T', (numer I st g h α).eval (algebraMap K E y) = 0) :
    Kc5.mapE (Kc5.vT' P5) * quot I st g h α = numer I st g h α := by
  have h0 : numer I st g h α %ₘ Kc5.mapE (Kc5.vT' P5) = 0 :=
    (modByMonic_eq_zero_iff_dvd monic_vT'_P5).mpr (vT'_dvd _ hN)
  have := modByMonic_add_div (numer I st g h α) (Kc5.mapE (Kc5.vT' P5))
  rw [h0, zero_add] at this
  exact this

theorem natDegree_quot (I : Kc5.Index P5) (st : V5zCore.Kc5.Params.Stmt K) (g : Kc5.WMsg K) (h : E[X]) (α : E)
    (hd : (numer I st g h α).natDegree ≤ 3 * 2 ^ 23 - 1) : (quot I st g h α).natDegree < 2 ^ 24 := by
  rw [quot, natDegree_divByMonic _ monic_vT'_P5, natDegree_vT'_P5]
  omega

/-! ## `D_u D_v`'s top coefficient -/

theorem coeff_nov_top (k : ℕ) (f : ℕ → E) : (Novel.nov 0 k f).coeff (2 ^ k - 1) = f (2 ^ k - 1) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  unfold Novel.nov
  rw [finsetSum_coeff, Finset.sum_eq_single (2 ^ k - 1)]
  · have hd := Novel.natDegree_basisAt (F := E) k (2 ^ k - 1) (by omega)
    have hm := (Novel.basisAt_monic (F := E) k (2 ^ k - 1)).coeff_natDegree
    rw [hd] at hm
    rw [coeff_C_mul, hm, mul_one]
  · intro j hj hne
    have hj' : j < 2 ^ k - 1 := by have := Finset.mem_range.mp hj; omega
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [Novel.natDegree_basisAt k j (by omega)]; exact hj'),
      mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem coeff_sigma_top (a : Array K) : (Kc5.mapE (novK a) : E[X]).coeff (2 ^ 23 - 1) = ofK (a.getD (2 ^ 23 - 1) 0) := by
  rw [mapE_novK, coeff_nov_top 23]

theorem coeff_lin_one (a b : E) : ((C a + X + C b : E[X])).coeff 1 = 1 := by
  rw [coeff_add, coeff_add, coeff_C, coeff_C, coeff_X_one]; simp

/-- **`D_u D_v`'s coefficient `2^24` is `c_u c_v`.** -/
theorem coeff_DuDv_top (I : Kc5.Index P5) (hu : I.sigmaU = sigmaU5) (hv : I.sigmaV = sigmaV5) (α : E) :
    (Kc5.DuPoly I α * Kc5.DvPoly I α).coeff (2 ^ 24) = ofK sigmaTop := by
  have hsu : I.sigmaU.natDegree ≤ 2 ^ 23 - 1 := by have := I.hdu; rw [card_T'_P5] at this; omega
  have hsv : I.sigmaV.natDegree ≤ 2 ^ 23 - 1 := by have := I.hdv; rw [card_T'_P5] at this; omega
  have e : Kc5.DuPoly I α * Kc5.DvPoly I α =
      ((C α + X + C 0) * (C α + X + C (algebraMap K E (P5.γ + 1)))) *
        ((C α + Kc5.mapE I.sigmaU) * (C α + Kc5.mapE I.sigmaV)) := by
    unfold Kc5.DuPoly Kc5.DvPoly; rw [C_0, add_zero]; ring
  have hA : ((C α + X + C 0) * (C α + X + C (algebraMap K E (P5.γ + 1)))).natDegree ≤ 1 + 1 :=
    natDegree_mul_le_of_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (cdeg α 1)
      natDegree_X_le) (cdeg _ 1)) (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (cdeg α 1)
      natDegree_X_le) (cdeg _ 1))
  have hB : ((C α + Kc5.mapE I.sigmaU) * (C α + Kc5.mapE I.sigmaV)).natDegree ≤ (2 ^ 23 - 1) + (2 ^ 23 - 1) :=
    natDegree_mul_le_of_le (natDegree_add_le_of_degree_le (cdeg α _) (mapdeg hsu))
      (natDegree_add_le_of_degree_le (cdeg α _) (mapdeg hsv))
  rw [e, show (2 ^ 24 : ℕ) = (1 + 1) + ((2 ^ 23 - 1) + (2 ^ 23 - 1)) by norm_num,
    coeff_mul_add_eq_of_natDegree_le hA hB,
    coeff_mul_add_eq_of_natDegree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (cdeg α 1)
      natDegree_X_le) (cdeg _ 1)) (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (cdeg α 1)
      natDegree_X_le) (cdeg _ 1)),
    coeff_mul_add_eq_of_natDegree_le (natDegree_add_le_of_degree_le (cdeg α _) (mapdeg hsu))
      (natDegree_add_le_of_degree_le (cdeg α _) (mapdeg hsv)),
    coeff_lin_one, coeff_lin_one, coeff_add, coeff_add, coeff_C, ite_eq_right (show ¬ (2 ^ 23 - 1 = 0) by norm_num),
    zero_add, hu, hv, sigmaU5, sigmaV5, coeff_sigma_top, coeff_sigma_top, sigmaTop, Compose.Reduce.ofK_mul]
  ring

theorem natDegree_DuDv (I : Kc5.Index P5) (α : E) : (Kc5.DuPoly I α * Kc5.DvPoly I α).natDegree ≤ 2 ^ 24 :=
  (natDegree_mul_le_of_le (natDegree_Du I α) (natDegree_Dv I α)).trans (by norm_num)

/-- `L = D_u D_v − c_u c_v w₂₄`. -/
noncomputable def low (I : Kc5.Index P5) (α : E) : E[X] :=
  Kc5.DuPoly I α * Kc5.DvPoly I α - C (ofK sigmaTop) * digitPoly 24

/-- **`deg L < 2^24`.** -/
theorem natDegree_low (I : Kc5.Index P5) (hu : I.sigmaU = sigmaU5) (hv : I.sigmaV = sigmaV5) (α : E) :
    (low I α).natDegree < 2 ^ 24 := by
  have hc : ∀ m, 2 ^ 24 ≤ m → (low I α).coeff m = 0 := by
    intro m hm
    unfold low
    rw [coeff_sub, coeff_C_mul]
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · have h1 := (Novel.digit_monic (F := E) 24).coeff_natDegree
      rw [Novel.digit_natDegree] at h1
      rw [coeff_DuDv_top I hu hv α, h1, mul_one, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_DuDv I α).trans_lt hlt),
        coeff_eq_zero_of_natDegree_lt (by rw [Novel.digit_natDegree]; exact hlt), mul_zero, sub_zero]
  by_cases h0 : low I α = 0
  · rw [h0, natDegree_zero]; norm_num
  · exact (natDegree_lt_iff_degree_lt h0).mpr ((degree_lt_iff_coeff_zero _ _).mpr hc)

/-! ## Axioms -/

/-- info: 'PcsQuotient5.C5.HonestQ.numer_eval_T'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms numer_eval_T'

/-- info: 'PcsQuotient5.C5.HonestQ.natDegree_numer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms natDegree_numer

/-- info: 'PcsQuotient5.C5.HonestQ.natDegree_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms natDegree_low

end PcsQuotient5.C5.HonestQ
