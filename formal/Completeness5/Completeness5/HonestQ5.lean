-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q; `docs/membership/V5.md` §2, `V5Z.md` §2): the `b` correction and `T`'s
-- data (`tableData`, `formal/Statement5/PcsQuotient5/Prover.lean`) as polynomials, and `HonestIface`.
import Completeness5.HonestQ4

/-!
# The `b` correction, `T`'s data, and the honest second message's consistency

`tableData` on `q`'s and `D_u D_v`'s coefficients (`2^24` each, the latter's top coefficient `c_u c_v` taken back),
`h`'s and `c_u c_v`: off a vanishing denominator `D_{n'} + c_u c_v`, `b = q_{n'} / (D_{n'} + c_u c_v)`,
`q' = q + b D` (`2n'` coefficients) and `q'_{2n'} = b c_u c_v`; the high half (with `q'_{2n'}` added at `0`) has
coefficient `0` zero, `A₁ = div_x(high) + q'_{2n'}`, `A₀` the low half, `B₀ = mul_x(h)`, `B₁ = b`. As polynomials
(`tableData_spec`):

  `A₀ + w₂₃ X A₁ = q + b (D + c_u c_v w₂₄)`,  `B₀ = X h` (when `h`'s top coefficient is zero),

as `X · nov(div_x g) = nov(g) − g₀`, `X · Σ_j X_j = w₂₃` and `w₂₃² + w₂₃ = w₂₄` (characteristic two).

**`honestIface_of`**: with `CellsIface` (the cells satisfy `P5`), `HIface` (`h` on `T'`) and `RowsNext5` (the rows'
polynomial `τ`, `ScalarIface`'s second part), `HonestIface` holds: `q = Q = N / Z'` (`HonestQ4`), `D = L`, so
`A₀ + Z' X A₁ = Q + b D_u D_v`, `B₀ + Z' X B₁ = X h + Z' X b`, and the identity is `X (Z' Q − N) = 0` up to doubled
terms.
-/

open Finset Polynomial
open LeanVM.Parameters LeanVM.Protocol
open PcsQuotient PcsQuotient.Domain QuotientSecurity
open E2ECompleteness.Pcs

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder Kc3Circuit.membershipBuild PcsQuotient.membership

namespace PcsQuotient5.C5.HonestQ

/-! ## `tableData`'s arrays -/

section Table

variable (qC ddC hC : Array E) (top : K)

/-- `b = q_{n'} / (D_{n'} + c_u c_v)`. -/
noncomputable def tdB : E := qC.getD (2 ^ 23) 0 * (ddC.getD (2 ^ 23) 0 + ofK top)⁻¹

/-- `q' = q + b D`. -/
noncomputable def tdQ : Array E :=
  Array.ofFn (n := 2 * 2 ^ 23) fun j ↦ qC.getD j.val 0 + tdB qC ddC top * ddC.getD j.val 0

/-- The high half, `q'_{2n'} = b c_u c_v` added at `0`. -/
noncomputable def tdHigh : Array E :=
  Array.ofFn (n := 2 ^ 23) fun j ↦
    (tdQ qC ddC top).getD (2 ^ 23 + j.val) 0 + (if j.val = 0 then tdB qC ddC top * ofK top else 0)

/-- `A₀ ++ A₁`. -/
noncomputable def tdA : Array E :=
  (tdQ qC ddC top).extract 0 (2 ^ 23) ++ (divX (tdHigh qC ddC top)).map (· + tdB qC ddC top * ofK top)

theorem tdHigh_zero (hden : ddC.getD (2 ^ 23) 0 + ofK top ≠ 0) : (tdHigh qC ddC top).getD 0 0 = 0 := by
  unfold tdHigh
  rw [H.getD_ofFn _ (by norm_num), ite_eq_left rfl]
  show (tdQ qC ddC top).getD (2 ^ 23) 0 + tdB qC ddC top * ofK top = 0
  unfold tdQ
  rw [H.getD_ofFn _ (by norm_num)]
  show qC.getD (2 ^ 23) 0 + tdB qC ddC top * ddC.getD (2 ^ 23) 0 + tdB qC ddC top * ofK top = 0
  rw [tdB, add_assoc, ← mul_add, inv_mul_cancel_right₀ hden, CharTwo.add_self_eq_zero]

theorem tmsg_mk {T : Type} (a b c d : T) : (⟨a, b, c, d⟩ : T × T × T × T) = (a, b, c, d) := rfl

/-- **`tableData` is `tdOf`** of these arrays off a vanishing denominator. -/
theorem tableData_eq (hden : ddC.getD (2 ^ 23) 0 + ofK top ≠ 0) :
    tableData (2 ^ 23) qC ddC hC top = some (tdOf (tdA qC ddC top) (mulX hC) (tdB qC ddC top)) := by
  have h0 := tdHigh_zero qC ddC top hden
  unfold tableData
  dsimp only
  rw [ite_eq_right hden]
  split
  · next h => exact absurd h0 h
  · rfl

theorem tdHigh_size : (tdHigh qC ddC top).size = 2 ^ 23 := by unfold tdHigh; rw [Array.size_ofFn]

theorem tdQ_size : (tdQ qC ddC top).size = 2 ^ 24 := by unfold tdQ; rw [Array.size_ofFn]; norm_num

theorem tdA_size : (tdA qC ddC top).size = 2 ^ 24 := by
  unfold tdA
  rw [Array.size_append, Array.size_extract, Array.size_map, tdQ_size,
    (Novel.divX_inv (tdHigh qC ddC top) (by rw [tdHigh_size]; norm_num)).size, tdHigh_size]
  norm_num

end Table

/-! ## As polynomials -/

theorem getD_extract' (x : Array E) (s e j : ℕ) (h : j < e - s) : (x.extract s e).getD j 0 = x.getD (s + j) 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_extract, Array.getD_eq_getD_getElem?]
  split_ifs with h1
  · rfl
  · rw [Array.getElem?_eq_none (by omega)]

theorem getD_append' (x y : Array E) (j : ℕ) :
    (x ++ y).getD j 0 = if j < x.size then x.getD j 0 else y.getD (j - x.size) 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.getD_eq_getD_getElem?,
    Array.getD_eq_getD_getElem?]
  by_cases h : j < x.size
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

theorem getD_map_add (x : Array E) (c : E) {j : ℕ} (hj : j < x.size) :
    (x.map (· + c)).getD j 0 = x.getD j 0 + c := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]
  rfl

theorem nov_const (k : ℕ) (c : E) : Novel.nov 0 k (fun _ => c) = C c * Novel.nov 0 k (fun _ => 1) := by
  simp only [Novel.nov, C_1, one_mul, Finset.mul_sum]

theorem X_mul_nov_one' {F : Type} [Field F] [CharP F 2] (k : ℕ) (hk : k ≤ 62) :
    X * Novel.nov (F := F) 0 k (fun _ => 1) = digitPoly k := by
  have h := Novel.mul_nov (F := F) k hk 0 (fun _ => 1)
  rw [show digitPoly (F := F) 0 = X from rfl, zero_add] at h
  rw [h, Novel.nov_congr 0 k (g := fun _ => 0) fun j _ => by
      unfold Novel.M; split_ifs
      · rfl
      · exact CharTwo.add_self_eq_zero 1,
    H.nov_zero_fun, zero_add, C_1, one_mul]

-- X_mul_nov_one moved

theorem two_mul_eq (a : E[X]) : 2 * a = 0 := by rw [CharTwo.two_eq_zero, zero_mul]

/-- **`T`'s data as polynomials**: `A₀ + w₂₃ X A₁ = q + b (D + c_u c_v w₂₄)`. -/
theorem tdA_poly (qC ddC : Array E) (top : K) (hden : ddC.getD (2 ^ 23) 0 + ofK top ≠ 0) :
    novE ((tdA qC ddC top).extract 0 (2 ^ 23)) + digitPoly 23 * X * novE ((tdA qC ddC top).extract (2 ^ 23) (2 ^ 24)) =
      Novel.nov 0 24 (fun j => qC.getD j 0) +
        C (tdB qC ddC top) * (Novel.nov 0 24 (fun j => ddC.getD j 0) + C (ofK top) * digitPoly 24) := by
  set b := tdB qC ddC top with hb
  have hq : ∀ j < 2 ^ 24, (tdQ qC ddC top).getD j 0 = qC.getD j 0 + b * ddC.getD j 0 := fun j hj => by
    unfold tdQ; rw [H.getD_ofFn _ (by norm_num; omega)]
  have hdiv := Novel.divX_inv (tdHigh qC ddC top) (by rw [tdHigh_size]; norm_num)
  have hqsz : ((tdQ qC ddC top).extract 0 (2 ^ 23)).size = 2 ^ 23 := by
    rw [Array.size_extract, tdQ_size]; norm_num
  -- `A₀` is `q'`'s low half
  have hA0 : novE ((tdA qC ddC top).extract 0 (2 ^ 23)) = Novel.nov 0 23 (fun j => (tdQ qC ddC top).getD j 0) := by
    unfold novE
    refine Novel.nov_congr 0 23 fun j hj => ?_
    rw [getD_extract' _ _ _ _ (by omega), zero_add, tdA, getD_append', hqsz, ite_eq_left hj,
      getD_extract' _ _ _ _ (by omega), zero_add]
  -- `A₁ = div_x(high) + q'_{2n'}`
  have hA1 : novE ((tdA qC ddC top).extract (2 ^ 23) (2 ^ 24)) =
      Novel.nov 0 23 (fun j => (divX (tdHigh qC ddC top)).getD j 0) + C (b * ofK top) * Novel.nov 0 23 (fun _ => 1) := by
    unfold novE
    rw [← nov_const, ← Novel.nov_add]
    refine Novel.nov_congr 0 23 fun j hj => ?_
    rw [getD_extract' _ _ _ _ (by omega), tdA, getD_append', hqsz, ite_eq_right (by omega),
      show 2 ^ 23 + j - 2 ^ 23 = j by omega, getD_map_add _ _ (by rw [hdiv.size, tdHigh_size]; exact hj)]
  -- the high half
  have hHigh : Novel.nov 0 23 (fun j => (tdHigh qC ddC top).getD j 0) =
      Novel.nov 0 23 (fun j => (tdQ qC ddC top).getD (2 ^ 23 + j) 0) + C (b * ofK top) := by
    have hs : Novel.nov 0 23 (fun j => if j = 0 then b * ofK top else 0) = C (b * ofK top) := by
      rw [Novel.nov_single 23 _ (fun j hj _ => ite_eq_right (by omega))]
      exact congrArg C (ite_eq_left rfl)
    rw [← hs, ← Novel.nov_add]
    exact Novel.nov_congr 0 23 fun j hj => by unfold tdHigh; rw [H.getD_ofFn _ hj]
  have hXD := Novel.X_mul_nov_divX (F := E) 23 (by norm_num) (tdHigh qC ddC top) (tdHigh_size qC ddC top)
  rw [tdHigh_zero qC ddC top hden, C_0, sub_zero, hHigh] at hXD
  -- `q'` over `24` digits
  have hQ' : Novel.nov 0 24 (fun j => (tdQ qC ddC top).getD j 0) =
      Novel.nov 0 24 (fun j => qC.getD j 0) + C b * Novel.nov 0 24 (fun j => ddC.getD j 0) := by
    rw [Novel.nov_congr 0 24 hq, Novel.nov_add]
    simp only [Novel.nov, C_mul, Finset.mul_sum, mul_assoc]
  have hsplit := Novel.nov_split (F := E) 23 (fun j => (tdQ qC ddC top).getD j 0)
  rw [show (23 + 1 : ℕ) = 24 from rfl] at hsplit
  have hsq := Novel.digit_sq (F := E) 23
  have h1 := X_mul_nov_one
  have hC : C (b * ofK top) = C b * C (ofK top) := C_mul
  have h2 := two_mul_eq (C (b * ofK top) * digitPoly 23)
  rw [hA0, hA1]
  linear_combination digitPoly 23 * hXD + (digitPoly 23 * C (b * ofK top)) * h1 - hsplit + hQ' +
    C (b * ofK top) * hsq + digitPoly 24 * hC + h2

/-- **`B₀ = X h`** when `h`'s top coefficient is zero. -/
theorem mulX_poly (hC : Array E) (hsz : hC.size = 2 ^ 23) (htop : hC.getD (2 ^ 23 - 1) 0 = 0) :
    novE (mulX hC) = X * novE hC := by
  have h := Novel.mul_nov (F := E) 23 (by norm_num) 0 (fun j => hC.getD j 0)
  rw [show digitPoly (F := E) 0 = X from rfl, htop, C_0, zero_mul, add_zero] at h
  unfold novE
  rw [h]
  exact Novel.nov_congr 0 23 fun j hj => Novel.mulX_getD hC (by rw [hsz]; exact hj)

/-! ## `HonestIface` -/

theorem tmsg_A₀ (a b c d : E[X]) : (Kc5.TMsg.mk a b c d).A₀ = a := rfl
theorem tmsg_A₁ (a b c d : E[X]) : (Kc5.TMsg.mk a b c d).A₁ = b := rfl
theorem tmsg_B₀ (a b c d : E[X]) : (Kc5.TMsg.mk a b c d).B₀ = c := rfl
theorem tmsg_B₁ (a b c d : E[X]) : (Kc5.TMsg.mk a b c d).B₁ = d := rfl

theorem mulX_size (hC : Array E) : (mulX hC).size = hC.size := by unfold mulX; rw [Array.size_ofFn]

end PcsQuotient5.C5.HonestQ

namespace PcsQuotient5.C5

open HonestQ

/-- **The honest second message is consistent** (`HonestIface`), from the cells' (`CellsIface`) and `h`'s
(`HIface`) interfaces and the rows' polynomial (`RowsNext5`, `ScalarIface`'s second part). -/
theorem honestIface_of (hC : CellsIface) (_hI : IndexIface) (hH : HIface) (hR : RowsNext5) : HonestIface := by
  intro stmt w hw coins α hα
  have hα' : α ∉ labelsE ∧ ¬ bden5 stmt α = 0 := by
    simp only [badAlpha, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hα
    exact hα
  obtain ⟨hsz, htop, hHid⟩ := hH stmt w hw coins α hα'.1
  have hden : (honestRaw stmt w coins α).2.getD (2 ^ 23) 0 + ofK sigmaTop ≠ 0 := by
    rw [← ddArr_eq stmt w coins α]; exact hα'.2
  refine ⟨tdA (honestRaw stmt w coins α).1 (honestRaw stmt w coins α).2 sigmaTop, mulX (honestH w coins α),
    tdB (honestRaw stmt w coins α).1 (honestRaw stmt w coins α).2 sigmaTop,
    tableData_eq _ _ _ _ hden, tdA_size _ _ _, by rw [mulX_size, hsz], fun I hIu hIv => ?_⟩
  set st := Kc5Deployed.stmtOf stmt
  set g := gOf w coins
  set Hp := novE (honestH w coins α)
  have hN := fun y (hy : y ∈ P5.T') => numer_eval_T' I st g Hp α (hC stmt w hw coins) (hHid I hIu hIv) hy
  have hdeg := natDegree_numer I st g Hp α (by rw [gOf_u]; exact Novel.natDegree_nov_lt 23 _)
    (by rw [gOf_v]; exact Novel.natDegree_nov_lt 23 _) (Novel.natDegree_nov_lt 23 _)
  have hQ := mul_quot I st g Hp α hN
  have hq := nov_qRaw stmt w coins α I hIu hIv hR _ (natDegree_quot I st g Hp α hdeg) hsz hQ
  have hdd := nov_ddRaw stmt w coins α I hIu hIv
  have hA := tdA_poly (honestRaw stmt w coins α).1 (honestRaw stmt w coins α).2 sigmaTop hden
  rw [hq, hdd, low, sub_add_cancel] at hA
  have hB := mulX_poly (honestH w coins α) hsz htop
  rw [numer] at hQ
  unfold Kc5.Consistent5 Kc5.identity5 Kc5.qPoly Kc5.xhPoly Kc5.zeta
  rw [msgOf, tmsg_A₀, tmsg_A₁, tmsg_B₀, tmsg_B₁, mapE_vT'_P5]
  rw [mapE_vT'_P5] at hQ
  rw [← mul_assoc (digitPoly 23 * X), hA, hB]
  linear_combination X * hQ + two_mul_eq (X * (C (tdB (honestRaw stmt w coins α).1 (honestRaw stmt w coins α).2
    sigmaTop) * digitPoly 23 * (Kc5.DuPoly I α * Kc5.DvPoly I α)) + X * (Hp * (Kc5.DuPoly I α * Kc5.DvPoly I α)) +
      X * Kc5.restPoly y3 I st g α)

/-! ## Axioms -/

/-- info: 'PcsQuotient5.C5.honestIface_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms honestIface_of

end PcsQuotient5.C5
