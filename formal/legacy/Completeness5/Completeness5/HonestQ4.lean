-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q): the prover's coefficient arrays of `q` and `D_u D_v` on the coset
-- (`quotientRaw`, `formal/Statement5/PcsQuotient5/Prover.lean`) are the honest quotient's and `L`'s, after
-- `E2ECompleteness/PcsHQuot.lean` (`q0Hat_nov`, `eHat_nov`) for today's protocol.
import Completeness5.HonestQ3

/-!
# The prover's quotient on the coset

`quotientRaw` computes, at each point `x` of the coset `β₂₄ + span(β₀ … β₂₃)`, the numerator `N(x)` divided by
`Z'(x)` and `D_u D_v(x)`, then interpolates (`coefficients 24 β₂₄`). With `HonestQ1`/`HonestQ2`'s readings of the
arrays and scalars:

* `code_point`: the code's value at `x` is `Q(x)`, whenever `Z' Q = N` and `Z'(x) ≠ 0` (pure algebra);
* **`nov_qRaw`**: `q`'s coefficients (before the correction) are the honest quotient `Q = N / Z'`'s;
* **`nov_ddRaw`**: `D_u D_v`'s coefficients, its top coefficient `c_u c_v` taken back from coefficient `0`, are
  `L = D_u D_v − c_u c_v w₂₄`'s (on the coset `w₂₄ = 1`);
* `ddArr_eq`: `ddArr` (the statement and the cells do not enter it) is the honest run's second array.
-/

open Finset Polynomial
open LeanVM.Parameters LeanVM.Protocol
open PcsQuotient PcsQuotient.Domain QuotientSecurity
open E2ECompleteness.Pcs

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder Kc3Circuit.membershipBuild PcsQuotient.membership
  PcsQuotient5.membership5 PcsQuotient5.circuitV5c

namespace PcsQuotient5.C5.HonestQ

theorem ofK_inv' (a : K) : (ofK a⁻¹ : E) = (ofK a)⁻¹ := map_inv₀ (algebraMap K E) a

/-- **The code's value at a coset point is `Q(x)`**: `quotientRaw`'s first part, with its atoms read. -/
theorem code_point {P : V5zCore.Kc5.Params K} (I : Kc5.Index P) (st : V5zCore.Kc5.Params.Stmt K) (g : Kc5.WMsg K)
    (H Q : E[X]) (α : E) (x u u1 v v1 s1 s2 gam zp fold pinI zr1 : K) (hX : E)
    (hs1 : s1 = I.sigmaU.eval x) (hs2 : s2 = I.sigmaV.eval x) (hgam : gam = P.γ + 1)
    (hu : u = g.u.eval x) (hu1 : u1 = g.u.eval (x + 1)) (hv : v = g.v.eval x) (hv1 : v1 = g.v.eval (x + 1))
    (hrho : zp * fold⁻¹ = (Kc5.cofPins P).eval x) (hpin : pinI = (Kc5.pinPoly P st).eval x)
    (hzr : zr1 = (Kc5.vRows1 P).eval x) (hzp : zp = (Kc5.vT' P).eval x) (hz0 : zp ≠ 0)
    (hh : hX = H.eval (ofK x)) (hQ : Kc5.mapE (Kc5.vT' P) * Q = numer I st g H α) :
    (hX * (pairD α x s1 * pairD α (x + gam) s2) + pairD α (x + gam) s2 * ofK (u * (x + s1)) +
        pairD α x s1 * ofK (v1 * (x + gam + s2)) +
        y3 * (pairD α (x + gam) s2 * ofK (zp * fold⁻¹ * (u + pinI)) + ofK (zr1 * (v + u1 + v1 + u * v1)))) *
      ofK zp⁻¹ = Q.eval (ofK x) := by
  rw [hrho]
  have hZ : (Kc5.mapE (Kc5.vT' P)).eval (ofK x) = ofK zp := by rw [hzp]; exact Kc5.mapE_eval (K := K) (E := E) _ _
  have hz0' : (ofK zp : E) ≠ 0 := fun h0 => hz0 (Kc5Deployed.ofK_injective (h0.trans Compose.Reduce.ofK_zero.symm))
  have hN : (numer I st g H α).eval (ofK x) = ofK zp * Q.eval (ofK x) := by
    rw [← hQ, Polynomial.eval_mul, hZ]
  rw [ofK_inv', eq_comm, eq_mul_inv_iff_mul_eq₀ hz0', mul_comm (Q.eval (ofK x)), ← hN]
  subst hs1 hs2 hgam hu hu1 hv hv1 hpin hzr hh
  unfold numer Kc5.restPoly Kc5.DuPoly Kc5.DvPoly Kc5.SuPoly Kc5.SvPoly Kc5.kapPoly Kc5.zPoly Kc5.gPoly pairD
  simp only [ofK_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Kc5.mapE_eval, Polynomial.eval_comp, Polynomial.eval_one, map_add, map_mul]
  ring

/-- `D_u D_v` at a coset point. -/
theorem code_point2 {P : V5zCore.Kc5.Params K} (I : Kc5.Index P) (α : E) (x s1 s2 gam : K)
    (hs1 : s1 = I.sigmaU.eval x) (hs2 : s2 = I.sigmaV.eval x) (hgam : gam = P.γ + 1) :
    pairD α x s1 * pairD α (x + gam) s2 = (Kc5.DuPoly I α * Kc5.DvPoly I α).eval (ofK x) := by
  subst hs1 hs2 hgam
  unfold Kc5.DuPoly Kc5.DvPoly pairD
  simp only [ofK_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Kc5.mapE_eval, map_add]
  ring

/-! ## `q` -/

theorem wmsg_u' (a b : K[X]) : (Kc5.WMsg.mk a b).u = a := rfl

theorem wmsg_v' (a b : K[X]) : (Kc5.WMsg.mk a b).v = b := rfl

theorem gOf_u (w : Secret) (coins : V5zCore.Coins5) : (gOf w coins).u = novK (honestUV w coins).1 := by
  rw [gOf, wmsg_u']

theorem gOf_v (w : Secret) (coins : V5zCore.Coins5) : (gOf w coins).v = novK (honestUV w coins).2 := by
  rw [gOf, wmsg_v']

/-- **`q`'s coefficients before the correction hold `Q = N / Z'`.** -/
theorem nov_qRaw (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5) (α : E) (I : Kc5.Index P5)
    (hIu : I.sigmaU = sigmaU5) (hIv : I.sigmaV = sigmaV5) (hR : RowsNext5) (Q : E[X]) (hQd : Q.natDegree < 2 ^ 24)
    (hH : (honestH w coins α).size = 2 ^ 23)
    (hQ : Kc5.mapE (Kc5.vT' P5) * Q =
      numer I (Kc5Deployed.stmtOf stmt) (gOf w coins) (novE (honestH w coins α)) α) :
    Novel.nov 0 24 (fun j => (honestRaw stmt w coins α).1.getD j 0) = Q := by
  refine coset_ext24 (Novel.natDegree_nov_lt 24 _) hQd fun i hi => ?_
  have hsz := honestUV_size w coins
  have hn : (2 * 2 ^ (24 - 1) : ℕ) = 2 ^ 24 := by norm_num
  unfold honestRaw
  simp only [quotientRaw, hc5_cellVars, Array.map_ofFn]
  rw [H.nov_coefficients (m := 24) (by norm_num) _ _ (by simp [hc5_cellVars]) hi,
    H.getD_ofFn _ (by rw [hc5_cellVars]; norm_num; omega)]
  simp only [Function.comp_apply]
  refine code_point I (Kc5Deployed.stmtOf stmt) (gOf w coins) (novE (honestH w coins α)) Q α _ _ _ _ _ _ _ _ _ _ _
    _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hQ
  · exact (values_pad_eval _ sigmaCoeffs_size.1 hn hi).trans (by rw [hIu]; rfl)
  · exact (values_pad_eval _ sigmaCoeffs_size.2 hn hi).trans (by rw [hIv]; rfl)
  · exact congrArg (· + 1) gamma_P5
  · rw [gOf_u]; exact values_pad_eval _ hsz.1 hn hi
  · rw [gOf_u, add_assoc, ← point_xor_one]; exact values_pad_eval _ hsz.1 hn (xor_one_lt hi)
  · rw [gOf_v]; exact values_pad_eval _ hsz.2 hn hi
  · rw [gOf_v, add_assoc, ← point_xor_one]; exact values_pad_eval _ hsz.2 hn (xor_one_lt hi)
  · rw [show (24 - 1 : ℕ) = 23 from rfl, chain_eval]; exact rho_eval _ (not_mem_T'_coset hi)
  · exact pinInterp_eval stmt _
  · exact rows_eval hR _
  · rw [show (24 - 1 : ℕ) = 23 from rfl, chain_eval]
  · rw [show (24 - 1 : ℕ) = 23 from rfl, chain_eval, vT'_eval]; exact w23_coset_ne hi
  · exact values_pad_evalE _ hH hn hi

/-! ## `D_u D_v` -/

theorem getD_modify0 (a : Array E) (f : E → E) (ha : 0 < a.size) (j : ℕ) :
    (a.modify 0 f).getD j 0 = if j = 0 then f (a.getD 0 0) else a.getD j 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases hj : j = 0
  · subst hj
    rw [ite_eq_left rfl, ite_eq_left rfl, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ha]
    rfl
  · rw [ite_eq_right (Ne.symm hj), ite_eq_right hj, Array.getD_eq_getD_getElem?]

theorem nov_add_const (k : ℕ) (a : Array E) (c : E) :
    Novel.nov 0 k (fun j => if j = 0 then a.getD 0 0 + c else a.getD j 0) =
      Novel.nov 0 k (fun j => a.getD j 0) + C c := by
  have e : (fun j => if j = 0 then a.getD 0 0 + c else a.getD j 0) =
      fun j => a.getD j 0 + (if j = 0 then c else 0) := by
    funext j
    by_cases hj : j = 0
    · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hj, ite_eq_right hj, add_zero]
  rw [e, Novel.nov_add, Novel.nov_single k _ fun j hj _ => ite_eq_right (by omega), ite_eq_left rfl]

/-- **`D_u D_v`'s coefficients, `c_u c_v` taken back, hold `L`.** -/
theorem nov_ddRaw (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5) (α : E) (I : Kc5.Index P5)
    (hIu : I.sigmaU = sigmaU5) (hIv : I.sigmaV = sigmaV5) :
    Novel.nov 0 24 (fun j => (honestRaw stmt w coins α).2.getD j 0) = low I α := by
  -- the raw coefficients hold `L + c_u c_v`
  have hraw : ∀ (F : Fin (2 * 2 ^ (hc5.cellVars - 1)) → E),
      (∀ i : Fin (2 * 2 ^ (hc5.cellVars - 1)), F i = (Kc5.DuPoly I α * Kc5.DvPoly I α).eval (ofK (cosetOffset 24 + point i))) →
      Novel.nov 0 24 (fun j => (coefficients 24 (cosetOffset 24) (Array.ofFn F)).getD j 0) =
        low I α + C (ofK sigmaTop) := by
    intro F hF
    refine coset_ext24 (Novel.natDegree_nov_lt 24 _)
      ((natDegree_add_le_of_degree_le (Nat.le_pred_of_lt (natDegree_low I hIu hIv α)) (cdeg _ _)).trans_lt
        (by norm_num))
      fun i hi => ?_
    rw [H.nov_coefficients (m := 24) (by norm_num) _ _ (by simp [hc5_cellVars]) hi,
      H.getD_ofFn _ (by rw [hc5_cellVars]; norm_num; omega), hF]
    simp only [low, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    rw [digit24_coset hi]
    ring
  have hsize : ∀ F : Fin (2 * 2 ^ (hc5.cellVars - 1)) → E,
      0 < (coefficients 24 (cosetOffset 24) (Array.ofFn F)).size :=
    fun F => by rw [Bridge.Ntt.coefficients_size, Array.size_ofFn, hc5_cellVars]; norm_num
  have hn : (2 * 2 ^ (24 - 1) : ℕ) = 2 ^ 24 := by norm_num
  unfold honestRaw
  simp only [quotientRaw, hc5_cellVars, Array.map_ofFn, Function.comp_def]
  rw [Novel.nov_congr 0 24 fun j _ => getD_modify0 _ _ (hsize _) j, nov_add_const, hraw]
  · rw [add_assoc, ← C_add, show (ofK (hc5.sigmaCoeffs.1.getD (2 ^ (24 - 1) - 1) 0 *
      hc5.sigmaCoeffs.2.getD (2 ^ (24 - 1) - 1) 0) : E) = ofK sigmaTop from rfl, CharTwo.add_self_eq_zero, C_0,
      add_zero]
  · intro i
    have h24 : 2 * 2 ^ (hc5.cellVars - 1) = 2 ^ 24 := by rw [hc5_cellVars]; norm_num
    have hi : (i : ℕ) < 2 ^ 24 := by have := i.isLt; omega
    exact code_point2 I α _ _ _ _ ((values_pad_eval _ sigmaCoeffs_size.1 hn hi).trans (by rw [hIu]; rfl))
      ((values_pad_eval _ sigmaCoeffs_size.2 hn hi).trans (by rw [hIv]; rfl)) (congrArg (· + 1) gamma_P5)

/-- **`ddArr` is the honest run's `D_u D_v` array.** -/
theorem ddArr_eq (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5) (α : E) :
    ddArr stmt α = (honestRaw stmt w coins α).2 := by
  simp only [ddArr, honestRaw, quotientRaw, Array.map_ofFn, Function.comp_def]

/-! ## Axioms -/

/-- info: 'PcsQuotient5.C5.HonestQ.nov_qRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nov_qRaw

/-- info: 'PcsQuotient5.C5.HonestQ.nov_ddRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nov_ddRaw

/-- info: 'PcsQuotient5.C5.HonestQ.ddArr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ddArr_eq

end PcsQuotient5.C5.HonestQ
