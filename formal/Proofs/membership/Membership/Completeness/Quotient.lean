-- Ported from b928045d:formal/legacy/Completeness5/Completeness5/HonestQ5.lean (`tableData_eq`, `tdA_poly`, `mulX_poly`,
-- `consistent_gen`, `honestIface_of`): leanVM module style, on `Spec.Membership.tableData` and the messages of
-- `Membership.Completeness.Iface`.
module

public import Membership.Completeness.Quotient.Den

/-!
# The honest second message is consistent

`tableData` on `q`'s and `D_u D_v`'s coset coefficients (`2^24` each; `D_u D_v`'s top coefficient `c_u c_v` folded into
coefficient `0`), `h`'s and `c_u c_v`: off a vanishing denominator `D_{n'} + c_u c_v`, `b = q_{n'} / (D_{n'} + c_u c_v)`,
`q' = q + b D`, `q'_{2n'} = b c_u c_v`; the low half and the high half each with `q'_{2n'}` added at `0`, the high
half's coefficient `0` zero; `A₀` the low half, `A₁ = div_x(high) + q'_{2n'}` (added to every coefficient),
`B₀ = mul_x(h)`, `B₁ = b` (`tableData_eq`). As polynomials, with `q = Q = N / Z'` and `D = L + c_u c_v`
(`Quotient.Q`), `A₀ + Z' X A₁ = Q + b D_u D_v` (`alg_A`: `X · div_x(g) = g − g₀`, `X Σ_j X_j = w₂₃`,
`w₂₃² = w₂₄ + w₂₃`) and `B₀ = X h` (`h`'s top coefficient zero, `Quotient.H`), so the identity is
`X (Z' Q − N)` up to doubled terms (`consistent_gen`).

**`consistentHonest`**: `Membership.Completeness.ConsistentHonest`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Polynomial QuotientSecurity

attribute [local irreducible] Spec.Membership.membership

namespace Membership.Completeness

namespace Honest

open LeanVM.Parameters Spec.Membership
open Membership.Completeness.Novel
open Membership.Claims (cubeIdx params)

/-! ## `tableData`'s arrays -/

section Table

variable (qC ddC hC : Array E) (top : K)

/-- `b = q_{n'} / (D_{n'} + c_u c_v)`. -/
noncomputable def tdB : E := qC.getD (2 ^ 23) 0 * (ddC.getD (2 ^ 23) 0 + ofK top)⁻¹

/-- `q' = q + b D`. -/
noncomputable def tdQ : Array E :=
  Array.ofFn (n := 2 * 2 ^ 23) fun j ↦ qC.getD j.val 0 + tdB qC ddC top * ddC.getD j.val 0

/-- The low half, `q'_{2n'} = b c_u c_v` added at `0`. -/
noncomputable def tdLow : Array E :=
  Array.ofFn (n := 2 ^ 23) fun j ↦
    (tdQ qC ddC top).getD j.val 0 + (if j.val = 0 then tdB qC ddC top * ofK top else 0)

/-- The high half, `q'_{2n'}` added at `0`. -/
noncomputable def tdHigh : Array E :=
  Array.ofFn (n := 2 ^ 23) fun j ↦
    (tdQ qC ddC top).getD (2 ^ 23 + j.val) 0 + (if j.val = 0 then tdB qC ddC top * ofK top else 0)

/-- `A₁ = div_x(high) + q'_{2n'}`. -/
noncomputable def tdA1 : Array E := (divX (tdHigh qC ddC top)).map (· + tdB qC ddC top * ofK top)

/-- An array's three limbs. -/
def limbsOf (a : Array E) : Array (Array K) := #[a.map (limbOf · 0), a.map (limbOf · 1), a.map (limbOf · 2)]

/-- **`T`'s data**. -/
noncomputable def tdData : TData :=
  ⟨#[limbsOf (tdLow qC ddC top), limbsOf (tdA1 qC ddC top), limbsOf (mulX hC)],
    #[(tdB qC ddC top).c0, (tdB qC ddC top).c1, (tdB qC ddC top).c2]⟩

theorem tdB_mul (hden : ddC.getD (2 ^ 23) 0 + ofK top ≠ 0) :
    tdB qC ddC top * (ddC.getD (2 ^ 23) 0 + ofK top) = qC.getD (2 ^ 23) 0 := by
  unfold tdB; exact inv_mul_cancel_right₀ hden _

theorem tdQ_getD {j : ℕ} (hj : j < 2 ^ 24) :
    (tdQ qC ddC top).getD j 0 = qC.getD j 0 + tdB qC ddC top * ddC.getD j 0 := by
  unfold tdQ; exact getD_ofFn _ (lt_of_lt_of_eq hj (by norm_num)) 0

theorem tdHigh_zero (hden : ddC.getD (2 ^ 23) 0 + ofK top ≠ 0) : (tdHigh qC ddC top).getD 0 0 = 0 := by
  have e : (tdHigh qC ddC top).getD 0 0 = (tdQ qC ddC top).getD (2 ^ 23) 0 + tdB qC ddC top * ofK top := by
    unfold tdHigh; rw [getD_ofFn _ (by norm_num)]; simp
  rw [e, tdQ_getD qC ddC top (by norm_num), add_assoc, ← mul_add, tdB_mul qC ddC top hden,
    CharTwo.add_self_eq_zero]

/-- **`tableData` is `tdData`** off a vanishing denominator. -/
theorem tableData_eq (hden : ddC.getD (2 ^ 23) 0 + ofK top ≠ 0) :
    tableData (2 ^ 23) qC ddC hC top = some (tdData qC ddC hC top) := by
  have h0 := tdHigh_zero qC ddC top hden
  unfold tableData
  dsimp only
  split
  · next h => exact absurd h hden
  · split
    · next h => exact absurd h0 h
    · rfl

theorem tdHigh_size : (tdHigh qC ddC top).size = 2 ^ 23 := by unfold tdHigh; rw [Array.size_ofFn]

end Table

/-! ## The messages' entries -/

theorem getD_map_add (x : Array E) (c : E) {j : ℕ} (hj : j < x.size) :
    (x.map (· + c)).getD j 0 = x.getD j 0 + c := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]
  rfl

theorem getD_map_limb (a : Array E) (j l : ℕ) : (a.map (limbOf · l)).getD j 0 = limbOf (a.getD j 0) l := by
  by_cases hj : j < a.size
  · simp [Array.getD_eq_getD_getElem?, hj]
  · rw [getD_ge (a.map (limbOf · l)) 0 (by rw [Array.size_map]; omega), getD_ge a 0 (by omega)]
    unfold limbOf; split_ifs <;> rfl

theorem ofLimbs_limbOf (x : E) : E.ofLimbs (limbOf x 0) (limbOf x 1) (limbOf x 2) = x := rfl

theorem tCoeff_0 (A B C : Array E) (b1 : Array K) (j : ℕ) :
    tCoeff ⟨#[limbsOf A, limbsOf B, limbsOf C], b1⟩ 0 j = A.getD j 0 := by
  show E.ofLimbs ((A.map (limbOf · 0)).getD j 0) ((A.map (limbOf · 1)).getD j 0) ((A.map (limbOf · 2)).getD j 0) = _
  rw [getD_map_limb, getD_map_limb, getD_map_limb, ofLimbs_limbOf]

theorem tCoeff_1 (A B C : Array E) (b1 : Array K) (j : ℕ) :
    tCoeff ⟨#[limbsOf A, limbsOf B, limbsOf C], b1⟩ 1 j = B.getD j 0 := by
  show E.ofLimbs ((B.map (limbOf · 0)).getD j 0) ((B.map (limbOf · 1)).getD j 0) ((B.map (limbOf · 2)).getD j 0) = _
  rw [getD_map_limb, getD_map_limb, getD_map_limb, ofLimbs_limbOf]

theorem tCoeff_2 (A B C : Array E) (b1 : Array K) (j : ℕ) :
    tCoeff ⟨#[limbsOf A, limbsOf B, limbsOf C], b1⟩ 2 j = C.getD j 0 := by
  show E.ofLimbs ((C.map (limbOf · 0)).getD j 0) ((C.map (limbOf · 1)).getD j 0) ((C.map (limbOf · 2)).getD j 0) = _
  rw [getD_map_limb, getD_map_limb, getD_map_limb, ofLimbs_limbOf]

theorem tB_mk (cols : Array (Array (Array K))) (b : E) : tB ⟨cols, #[b.c0, b.c1, b.c2]⟩ = b := rfl

theorem msg₂_A₀ (qC ddC hC : Array E) (top : K) :
    (msg₂ (tdData qC ddC hC top)).A₀ = nov 0 23 (fun j => (tdLow qC ddC top).getD j 0) := by
  show tablePoly (fun b : Fin 23 → Bool ↦ tCoeff (tdData qC ddC hC top) 0 (cubeIdx b)) = _
  rw [show (fun b : Fin 23 → Bool ↦ tCoeff (tdData qC ddC hC top) 0 (cubeIdx b)) =
    fun b ↦ (tdLow qC ddC top).getD (cubeIdx b) 0 from funext fun b ↦ tCoeff_0 _ _ _ _ _]
  exact tablePoly_getD _

theorem msg₂_A₁ (qC ddC hC : Array E) (top : K) :
    (msg₂ (tdData qC ddC hC top)).A₁ = nov 0 23 (fun j => (tdA1 qC ddC top).getD j 0) := by
  show tablePoly (fun b : Fin 23 → Bool ↦ tCoeff (tdData qC ddC hC top) 1 (cubeIdx b)) = _
  rw [show (fun b : Fin 23 → Bool ↦ tCoeff (tdData qC ddC hC top) 1 (cubeIdx b)) =
    fun b ↦ (tdA1 qC ddC top).getD (cubeIdx b) 0 from funext fun b ↦ tCoeff_1 _ _ _ _ _]
  exact tablePoly_getD _

theorem msg₂_B₀ (qC ddC hC : Array E) (top : K) :
    (msg₂ (tdData qC ddC hC top)).B₀ = nov 0 23 (fun j => (mulX hC).getD j 0) := by
  show tablePoly (fun b : Fin 23 → Bool ↦ tCoeff (tdData qC ddC hC top) 2 (cubeIdx b)) = _
  rw [show (fun b : Fin 23 → Bool ↦ tCoeff (tdData qC ddC hC top) 2 (cubeIdx b)) =
    fun b ↦ (mulX hC).getD (cubeIdx b) 0 from funext fun b ↦ tCoeff_2 _ _ _ _ _]
  exact tablePoly_getD _

theorem msg₂_B₁ (qC ddC hC : Array E) (top : K) : (msg₂ (tdData qC ddC hC top)).B₁ = C (tdB qC ddC top) := rfl

/-! ## As polynomials -/

section Poly

variable (qC ddC : Array E) (top : K)

theorem nov_tdLow : nov 0 23 (fun j => (tdLow qC ddC top).getD j 0) =
    nov 0 23 (fun j => (tdQ qC ddC top).getD j 0) + C (tdB qC ddC top * ofK top) := by
  rw [← nov_add_const]
  exact nov_congr 0 23 fun j hj => by unfold tdLow; exact getD_ofFn _ hj 0

theorem nov_tdHigh : nov 0 23 (fun j => (tdHigh qC ddC top).getD j 0) =
    nov 0 23 (fun j => (tdQ qC ddC top).getD (2 ^ 23 + j) 0) + C (tdB qC ddC top * ofK top) := by
  rw [← nov_add_const]
  exact nov_congr 0 23 fun j hj => by unfold tdHigh; exact getD_ofFn _ hj 0

theorem nov_tdA1 : nov 0 23 (fun j => (tdA1 qC ddC top).getD j 0) =
    nov 0 23 (fun j => (divX (tdHigh qC ddC top)).getD j 0) + nov 0 23 (fun _ => tdB qC ddC top * ofK top) := by
  have hs := (divX_inv (tdHigh qC ddC top)).size
  rw [tdHigh_size] at hs
  rw [← nov_add]
  exact nov_congr 0 23 fun j hj => by unfold tdA1; exact getD_map_add _ _ (by omega)

theorem nov_tdQ : nov 0 24 (fun j => (tdQ qC ddC top).getD j 0) =
    nov 0 24 (fun j => qC.getD j 0) + C (tdB qC ddC top) * nov 0 24 (fun j => ddC.getD j 0) := by
  rw [← nov_smul, ← nov_add]
  exact nov_congr 0 24 fun j hj => tdQ_getD qC ddC top hj

end Poly

/-- **The algebra of `A₀ + w₂₃ X A₁`** (generic). -/
theorem alg_A {R : Type} [CommRing R] (lo qlo hi qhi D Kc A1 x w w24 q24 Q L DD cb ct qT : R) (h2 : (2 : R) = 0)
    (hlo : lo = qlo + qT) (hhi : hi = qhi + qT) (hXD : x * D = hi) (hconst : x * Kc = qT * w)
    (hA1 : A1 = D + Kc) (hsplit : q24 = qlo + w * qhi) (hq24 : q24 = Q + cb * (L + ct))
    (hL : L = DD - ct * w24) (hsq : w * w = w24 + w) (hqT : qT = cb * ct) :
    lo + w * x * A1 = Q + cb * DD := by
  linear_combination hlo + w * x * hA1 + w * hXD + w * hhi + w * hconst + qT * hsq - hsplit + hq24 + cb * hL +
    (1 + w24) * hqT + (cb * ct + w * qT) * h2

/-- **The identity from the pieces** (generic): `A₀ + Z' X A₁ = Q + b D_u D_v`, `B₀ = X h`, `B₁ = b`,
`Z' Q = h D_u D_v + rest`. -/
theorem consistent_gen {K' E' : Type} [Field K'] [DecidableEq K'] [Field E'] [Algebra K' E'] [CharP E' 2]
    {P : Membership.F1.Params K'} (I : Membership.F1.Index P) (st : Membership.F1.Params.Stmt K')
    (g : Membership.F1.WMsg K') (α Y3 : E') (R : Membership.F1.TMsg E') (Q h : E'[X]) (b : E')
    (hB1 : R.B₁ = C b)
    (hA : R.A₀ + Membership.F1.mapE (Membership.F1.vT' P) * X * R.A₁ =
      Q + C b * (Membership.F1.DuPoly I α * Membership.F1.DvPoly I α))
    (hB : R.B₀ = X * h)
    (hQ : Membership.F1.mapE (Membership.F1.vT' P) * Q =
      h * (Membership.F1.DuPoly I α * Membership.F1.DvPoly I α) + Membership.F1.restPoly Y3 I st g α) :
    Membership.F1.Consistent5 Y3 I st g R α := by
  unfold Membership.F1.Consistent5 Membership.F1.identity5 Membership.F1.qPoly Membership.F1.xhPoly
    Membership.F1.zeta
  rw [hA, hB, hB1]
  linear_combination X * hQ + CharTwo.add_self_eq_zero (X * (C b * Membership.F1.mapE (Membership.F1.vT' P) *
    (Membership.F1.DuPoly I α * Membership.F1.DvPoly I α)) +
      X * (h * (Membership.F1.DuPoly I α * Membership.F1.DvPoly I α)) + X * Membership.F1.restPoly Y3 I st g α)

end Honest

open Honest LeanVM.Parameters Spec.Membership Membership.Completeness.Novel

/-- **The honest second message is consistent** (`ConsistentHonest`): given `wiringCheck`, for columns whose cells
satisfy the deployed instance at a statement's pins, off `alphaBad` `T`'s data exists and its second message
satisfies F1's identity. -/
theorem consistentHonest : ConsistentHonest := by
  intro hW st u v hu hv hsat α hα
  have hsat' : P0.Sat (Membership.F0.stmtOf st) (Membership.F1.cells P0 (msg₁ u v)) := hsat
  have hden := den_ne_zero hW st u v hα
  have htd : tData st u v α = some (tdData (qC st u v α) (ddC st u v α) (hC u v α) sigmaTop) :=
    tableData_eq _ _ _ _ hden
  refine ⟨_, htd, ?_⟩
  -- `Q = N / Z'`, of degree below `2^24`.
  have hN := fun y (hy : y ∈ P0.T') => numer_eval_T' I0 (Membership.F0.stmtOf st) (msg₁ u v) (hPoly u v α) α
    hsat' (h_identity u v hu hv hα) hy
  have hdeg := natDegree_numer_le I0 (Membership.F0.stmtOf st) (msg₁ u v)
    (by rw [Membership.Claims.card_T']; exact natDegree_msg₁_u u v)
    (by rw [Membership.Claims.card_T']; exact natDegree_msg₁_v u v) (hPoly u v α)
    (by rw [Membership.Claims.card_T']; exact natDegree_nov_lt 23 _) α
  rw [Membership.Claims.card_T'] at hdeg
  have hQ := mul_quot (Membership.F0.stmtOf st) (msg₁ u v) (hPoly u v α) α hN
  have hq := nov_qC st u v hu hv α _ (natDegree_quot _ _ _ _ hdeg) hQ
  have hdd := nov_ddC st u v α
  -- `T`'s columns as polynomials.
  have hhigh := X_mul_nov_divX 23 (tdHigh (qC st u v α) (ddC st u v α) sigmaTop) (tdHigh_size _ _ _)
  rw [tdHigh_zero _ _ _ hden, C_0, sub_zero] at hhigh
  have hA : (msg₂ (tdData (qC st u v α) (ddC st u v α) (hC u v α) sigmaTop)).A₀ +
      Membership.F1.mapE (Membership.F1.vT' P0) * X *
        (msg₂ (tdData (qC st u v α) (ddC st u v α) (hC u v α) sigmaTop)).A₁ =
      quot (Membership.F0.stmtOf st) (msg₁ u v) (hPoly u v α) α +
        C (tdB (qC st u v α) (ddC st u v α) sigmaTop) * (Membership.F1.DuPoly I0 α * Membership.F1.DvPoly I0 α) := by
    have h24 : nov 0 24 (fun j => (tdQ (qC st u v α) (ddC st u v α) sigmaTop).getD j 0) =
        quot (Membership.F0.stmtOf st) (msg₁ u v) (hPoly u v α) α +
          C (tdB (qC st u v α) (ddC st u v α) sigmaTop) * (lowDD α + C (ofK sigmaTop)) := by
      rw [nov_tdQ, hq, hdd]
    rw [msg₂_A₀, msg₂_A₁, mapE_vT']
    exact alg_A _ _ _ _ _ _ _ _ _ _ _ _ (lowDD α) _ _ _ _ CharTwo.two_eq_zero
      (nov_tdLow _ _ _) (nov_tdHigh _ _ _) hhigh (X_mul_nov_const 23 _) (nov_tdA1 _ _ _)
      (nov_split 23 _) h24 rfl (digit_sq 23) C_mul
  have hB : (msg₂ (tdData (qC st u v α) (ddC st u v α) (hC u v α) sigmaTop)).B₀ = X * hPoly u v α := by
    rw [msg₂_B₀]
    exact nov_mulX 23 (hC u v α) (hC_size u v α) (hC_top st u v hu hv hsat' hα)
  exact consistent_gen I0 (Membership.F0.stmtOf st) (msg₁ u v) α y3 _ _ (hPoly u v α)
    (tdB (qC st u v α) (ddC st u v α) sigmaTop) (msg₂_B₁ _ _ _ _) hA hB hQ

end Membership.Completeness

/-- info: 'Membership.Completeness.consistentHonest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.consistentHonest

end
