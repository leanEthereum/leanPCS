-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q; `docs/membership/V5.md` §2, `V5Z.md` §2): the `b` correction and `T`'s
-- data (`tableData`, `formal/Statement5/PcsQuotient5/Prover.lean`) as polynomials, and `HonestIface`.
import Completeness5.HonestQ4

/-!
# The `b` correction, `T`'s data, and the honest second message's consistency

`tableData` on `q`'s and `D_u D_v`'s coefficients (`2^24` each, the latter's top coefficient `c_u c_v` taken back),
`h`'s and `c_u c_v`: off a vanishing denominator `D_{n'} + c_u c_v`, `b = q_{n'} / (D_{n'} + c_u c_v)`,
`q' = q + b D` (`2n'` coefficients) and `q'_{2n'} = b c_u c_v`; the high half (with `q'_{2n'}` added at `0`) has
coefficient `0` zero, `A₁ = div_x(high) + q'_{2n'}`, `A₀` the low half, `B₀ = mul_x(h)`, `B₁ = b`
(`tableData_eq`). As polynomials (`tdA_poly`, `mulX_poly`):

  `A₀ + w₂₃ X A₁ = q + b (D + c_u c_v w₂₄)`,  `B₀ = X h` (when `h`'s top coefficient is zero),

as `X · nov(div_x g) = nov(g) − g₀`, `X · Σ_j X_j = w₂₃`, `w₂₃² + w₂₃ = w₂₄` (characteristic two).

Kernel note: at `E` the kernel unfolds a concrete `2^23`-term sum (`nov 0 23`) whenever it compares two of them that
are not syntactically equal (an instance path, a β-redex); the lemmas meeting such terms keep the number of digits a
variable (`X_mul_divX_gen`, `mulX_gen`, `nov_split_E`) or are generic (`alg_tdA`, `consistent_gen`).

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
  PcsQuotient5.membership5 PcsQuotient5.circuitV5c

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
  rw [H.getD_ofFn _ (by norm_num)]
  simp only [add_zero, ↓reduceIte]
  unfold tdQ
  rw [H.getD_ofFn _ (by norm_num), tdB, add_assoc, ← mul_add, inv_mul_cancel_right₀ hden, CharTwo.add_self_eq_zero]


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

/-- `X Σ_j c X_j = c w_k` (generic, then read at `E`). -/
theorem X_mul_nov_const {F : Type} [Field F] [CharP F 2] (k : ℕ) (hk : k ≤ 62) (c : F) :
    X * Novel.nov (F := F) 0 k (fun _ => c) = C c * digitPoly k := by
  have h := Novel.mul_nov (F := F) k hk 0 (fun _ => c)
  rw [show digitPoly (F := F) 0 = X from rfl, zero_add] at h
  rw [h, Novel.nov_congr 0 k (g := fun _ => 0) fun j _ => by
      unfold Novel.M; split_ifs
      · rfl
      · exact CharTwo.add_self_eq_zero c,
    H.nov_zero_fun, zero_add]

theorem X_mul_nov_const23 (c : E) : X * Novel.nov (F := E) 0 23 (fun _ => c) = C c * digitPoly 23 :=
  X_mul_nov_const 23 (by norm_num) c

theorem nov_smulE (k : ℕ) (b : E) (f : ℕ → E) : Novel.nov 0 k (fun j => b * f j) = C b * Novel.nov 0 k f := by
  simp only [Novel.nov, C_mul, Finset.mul_sum, mul_assoc]

theorem digit_sq23 : digitPoly (F := E) 23 * digitPoly 23 = digitPoly 24 + digitPoly 23 := Novel.digit_sq 23

/-- The halves, the number of digits a variable (so that the kernel never unfolds a concrete `2^k`-term sum). -/
theorem nov_split_E (k : ℕ) (a : Array E) :
    Novel.nov 0 (k + 1) (fun j => a.getD j 0) = Novel.nov 0 k (fun j => a.getD j 0) +
      digitPoly k * Novel.nov 0 k (fun j => a.getD (2 ^ k + j) 0) :=
  Novel.nov_split k _

theorem C_mul_E (a b : E) : (C (a * b) : E[X]) = C a * C b := C_mul

theorem add_self_E (a : E[X]) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- The algebra of `A₀ + w₂₃ X A₁`, over any field's polynomials (characteristic two given as `h2`; generic, so
that the ring operations are `F[X]`'s). -/
theorem alg_tdA {F : Type} [Field F] (lo hi D N1 w w24 qT Nq Nd cb ct x q24 : F[X])
    (hXD : x * D = hi + qT) (h1 : x * N1 = qT * w) (hsplit : q24 = lo + w * hi) (hQ' : q24 = Nq + cb * Nd)
    (hsq : w * w = w24 + w) (hC : qT = cb * ct) (h2 : qT * w + qT * w = 0) :
    lo + w * x * (D + N1) = Nq + cb * (Nd + ct * w24) := by
  linear_combination w * hXD + w * h1 - hsplit + hQ' + qT * hsq + w24 * hC + h2

section Poly

variable (qC ddC : Array E) (top : K)

theorem tdQ_getD {j : ℕ} (hj : j < 2 ^ 24) :
    (tdQ qC ddC top).getD j 0 = qC.getD j 0 + tdB qC ddC top * ddC.getD j 0 := by
  unfold tdQ; rw [H.getD_ofFn _ (by norm_num; omega)]

theorem tdQ_extract_size : ((tdQ qC ddC top).extract 0 (2 ^ 23)).size = 2 ^ 23 := by
  rw [Array.size_extract, tdQ_size]; norm_num

/-- `A₀` is `q'`'s low half. -/
theorem tdA_low : novE ((tdA qC ddC top).extract 0 (2 ^ 23)) = Novel.nov 0 23 (fun j => (tdQ qC ddC top).getD j 0) := by
  unfold novE
  refine Novel.nov_congr 0 23 fun j hj => ?_
  rw [getD_extract' _ _ _ _ (by omega), zero_add, tdA, getD_append', tdQ_extract_size, ite_eq_left hj,
    getD_extract' _ _ _ _ (by omega), zero_add]

/-- `A₁ = div_x(high) + q'_{2n'}`. -/
theorem tdA_high : novE ((tdA qC ddC top).extract (2 ^ 23) (2 ^ 24)) =
    Novel.nov 0 23 (fun j => (divX (tdHigh qC ddC top)).getD j 0) +
      Novel.nov 0 23 (fun _ => tdB qC ddC top * ofK top) := by
  have hdiv := Novel.divX_inv (tdHigh qC ddC top) (by rw [tdHigh_size]; norm_num)
  unfold novE
  rw [← Novel.nov_add]
  refine Novel.nov_congr 0 23 fun j hj => ?_
  rw [getD_extract' _ _ _ _ (by omega), tdA, getD_append', tdQ_extract_size, ite_eq_right (by omega),
    show 2 ^ 23 + j - 2 ^ 23 = j by omega, getD_map_add _ _ (by rw [hdiv.size, tdHigh_size]; exact hj)]

/-- The high half: `q'`'s plus `q'_{2n'}` at `0`. -/
theorem tdHigh_nov : Novel.nov 0 23 (fun j => (tdHigh qC ddC top).getD j 0) =
    Novel.nov 0 23 (fun j => (tdQ qC ddC top).getD (2 ^ 23 + j) 0) + C (tdB qC ddC top * ofK top) := by
  have hs : Novel.nov 0 23 (fun j => if j = 0 then tdB qC ddC top * ofK top else 0) = C (tdB qC ddC top * ofK top) := by
    rw [Novel.nov_single 23 _ (fun j hj _ => ite_eq_right (by omega))]
    exact congrArg C (ite_eq_left rfl)
  rw [← hs, ← Novel.nov_add]
  exact Novel.nov_congr 0 23 fun j hj => by unfold tdHigh; rw [H.getD_ofFn _ hj]

/-- `X · div_x(g) = g` when `g₀ = 0` (the number of digits a variable, as in `E2ECompleteness/PcsHSlots.lean`). -/
theorem X_mul_divX_gen (k : ℕ) (hk : k ≤ 62) (g : Array E) (hg : g.size = 2 ^ k) (h0 : g.getD 0 0 = 0) :
    X * Novel.nov 0 k (fun i => (divX g).getD i 0) = Novel.nov 0 k (fun i => g.getD i 0) := by
  have hX := Novel.X_mul_nov_divX k hk g hg
  rw [h0, C_0, sub_zero] at hX
  exact hX

/-- `X · div_x(high) = high`. -/
theorem X_mul_divX (hden : ddC.getD (2 ^ 23) 0 + ofK top ≠ 0) :
    X * Novel.nov 0 23 (fun j => (divX (tdHigh qC ddC top)).getD j 0) =
      Novel.nov 0 23 (fun j => (tdQ qC ddC top).getD (2 ^ 23 + j) 0) + C (tdB qC ddC top * ofK top) := by
  rw [X_mul_divX_gen 23 (by norm_num) _ (tdHigh_size qC ddC top) (tdHigh_zero qC ddC top hden), tdHigh_nov]

/-- `q'` over `24` digits. -/
theorem tdQ_nov : Novel.nov 0 24 (fun j => (tdQ qC ddC top).getD j 0) =
    Novel.nov 0 24 (fun j => qC.getD j 0) + C (tdB qC ddC top) * Novel.nov 0 24 (fun j => ddC.getD j 0) := by
  rw [Novel.nov_congr 0 24 fun j hj => tdQ_getD qC ddC top hj, Novel.nov_add, nov_smulE]

end Poly

theorem tdA_poly_a (qC ddC : Array E) (top : K) :
    novE ((tdA qC ddC top).extract 0 (2 ^ 23)) + digitPoly 23 * X * novE ((tdA qC ddC top).extract (2 ^ 23) (2 ^ 24)) =
      Novel.nov 0 23 (fun j => (tdQ qC ddC top).getD j 0) + digitPoly 23 * X *
        (Novel.nov 0 23 (fun j => (divX (tdHigh qC ddC top)).getD j 0) +
          Novel.nov 0 23 (fun _ => tdB qC ddC top * ofK top)) := by
  rw [tdA_low, tdA_high]

theorem tdA_poly_b (qC ddC : Array E) (top : K) (hden : ddC.getD (2 ^ 23) 0 + ofK top ≠ 0) :
    Novel.nov 0 23 (fun j => (tdQ qC ddC top).getD j 0) + digitPoly 23 * X *
        (Novel.nov 0 23 (fun j => (divX (tdHigh qC ddC top)).getD j 0) +
          Novel.nov 0 23 (fun _ => tdB qC ddC top * ofK top)) =
      Novel.nov 0 24 (fun j => qC.getD j 0) +
        C (tdB qC ddC top) * (Novel.nov 0 24 (fun j => ddC.getD j 0) + C (ofK top) * digitPoly 24) :=
  alg_tdA _ _ _ _ _ _ _ _ _ _ _ _ _ (X_mul_divX qC ddC top hden) (X_mul_nov_const23 (tdB qC ddC top * ofK top))
    (nov_split_E 23 (tdQ qC ddC top)) (tdQ_nov qC ddC top) digit_sq23
    (C_mul_E (tdB qC ddC top) (ofK top)) (add_self_E (C (tdB qC ddC top * ofK top) * digitPoly 23))

/-- **`T`'s data as polynomials**: `A₀ + w₂₃ X A₁ = q + b (D + c_u c_v w₂₄)`. -/
theorem tdA_poly (qC ddC : Array E) (top : K) (hden : ddC.getD (2 ^ 23) 0 + ofK top ≠ 0) :
    novE ((tdA qC ddC top).extract 0 (2 ^ 23)) + digitPoly 23 * X * novE ((tdA qC ddC top).extract (2 ^ 23) (2 ^ 24)) =
      Novel.nov 0 24 (fun j => qC.getD j 0) +
        C (tdB qC ddC top) * (Novel.nov 0 24 (fun j => ddC.getD j 0) + C (ofK top) * digitPoly 24) :=
  (tdA_poly_a qC ddC top).trans (tdA_poly_b qC ddC top hden)

/-- `mul_x(h) = X h` when `h`'s top coefficient is zero (`E2ECompleteness/PcsHSlots.lean`'s `slot_b0`). -/
theorem mulX_gen (k : ℕ) (hk : k ≤ 62) (hC : Array E) (hs : hC.size = 2 ^ k) (htop : hC.getD (2 ^ k - 1) 0 = 0) :
    Novel.nov 0 k (fun j => (mulX hC).getD j 0) = X * Novel.nov 0 k (fun j => hC.getD j 0) := by
  have h := Novel.mul_nov k hk 0 (fun j => hC.getD j 0)
  rw [show (digitPoly 0 : E[X]) = X from rfl, htop, C_0, zero_mul, add_zero] at h
  rw [h]
  exact Novel.nov_congr 0 k fun j hj => Novel.mulX_getD hC (by omega)

/-- **`B₀ = X h`** when `h`'s top coefficient is zero. -/
theorem mulX_poly (hC : Array E) (hsz : hC.size = 2 ^ 23) (htop : hC.getD (2 ^ 23 - 1) 0 = 0) :
    novE (mulX hC) = X * novE hC := by
  have h := mulX_gen 23 (by norm_num) hC hsz htop
  rw [show novE (mulX hC) = Novel.nov 0 23 (fun j => (mulX hC).getD j 0) from rfl,
    show novE hC = Novel.nov 0 23 (fun j => hC.getD j 0) from rfl]
  exact h

/-! ## `HonestIface` -/


theorem tmsg_A₀ (a b c d : E[X]) : (Kc5.TMsg.mk a b c d).A₀ = a := rfl
theorem tmsg_A₁ (a b c d : E[X]) : (Kc5.TMsg.mk a b c d).A₁ = b := rfl
theorem tmsg_B₀ (a b c d : E[X]) : (Kc5.TMsg.mk a b c d).B₀ = c := rfl
theorem tmsg_B₁ (a b c d : E[X]) : (Kc5.TMsg.mk a b c d).B₁ = d := rfl

theorem mulX_size (hC : Array E) : (mulX hC).size = hC.size := by unfold mulX; rw [Array.size_ofFn]


/-- **The identity from the pieces** (generic): `A₀ + Z' X A₁ = Q + b D_u D_v`, `B₀ = X h`, `B₁ = b`,
`Z' Q = h D_u D_v + rest`. -/
theorem consistent_gen {K' E' : Type} [Field K'] [DecidableEq K'] [Field E'] [Algebra K' E'] [CharP E' 2]
    {P : V5zCore.Kc5.Params K'} (I : Kc5.Index P) (st : V5zCore.Kc5.Params.Stmt K') (g : Kc5.WMsg K') (α Y3 : E')
    (R : Kc5.TMsg E') (Q h : E'[X]) (b : E') (hB1 : R.B₁ = C b)
    (hA : R.A₀ + Kc5.mapE (Kc5.vT' P) * X * R.A₁ = Q + C b * (Kc5.DuPoly I α * Kc5.DvPoly I α))
    (hB : R.B₀ = X * h)
    (hQ : Kc5.mapE (Kc5.vT' P) * Q = h * (Kc5.DuPoly I α * Kc5.DvPoly I α) + Kc5.restPoly Y3 I st g α) :
    Kc5.Consistent5 Y3 I st g R α := by
  unfold Kc5.Consistent5 Kc5.identity5 Kc5.qPoly Kc5.xhPoly Kc5.zeta
  rw [hA, hB, hB1]
  linear_combination X * hQ + CharTwo.add_self_eq_zero (X * (C b * Kc5.mapE (Kc5.vT' P) *
    (Kc5.DuPoly I α * Kc5.DvPoly I α)) + X * (h * (Kc5.DuPoly I α * Kc5.DvPoly I α)) +
      X * Kc5.restPoly Y3 I st g α)

theorem msgOf_A₀ (a b0 : Array E) (b : E) : (msgOf a b0 b).A₀ = novE (a.extract 0 (2 ^ 23)) := by
  rw [msgOf, tmsg_A₀]
theorem msgOf_A₁ (a b0 : Array E) (b : E) : (msgOf a b0 b).A₁ = novE (a.extract (2 ^ 23) (2 ^ 24)) := by
  rw [msgOf, tmsg_A₁]
theorem msgOf_B₀ (a b0 : Array E) (b : E) : (msgOf a b0 b).B₀ = novE b0 := by
  rw [msgOf, tmsg_B₀]
theorem msgOf_B₁ (a b0 : Array E) (b : E) : (msgOf a b0 b).B₁ = C b := by
  rw [msgOf, tmsg_B₁]

/-- **The identity from the pieces**, on `T`'s data. -/
theorem consistent_of (I : Kc5.Index P5) (st : V5zCore.Kc5.Params.Stmt K) (g : Kc5.WMsg K) (α : E)
    (a b0 : Array E) (b : E) (Q h : E[X])
    (hA : novE (a.extract 0 (2 ^ 23)) + digitPoly 23 * X * novE (a.extract (2 ^ 23) (2 ^ 24)) =
      Q + C b * (Kc5.DuPoly I α * Kc5.DvPoly I α))
    (hB : novE b0 = X * h)
    (hQ : Kc5.mapE (Kc5.vT' P5) * Q = h * (Kc5.DuPoly I α * Kc5.DvPoly I α) + Kc5.restPoly y3 I st g α) :
    Kc5.Consistent5 y3 I st g (msgOf a b0 b) α := by
  rw [← msgOf_A₀ a b0 b, ← msgOf_A₁ a b0 b, ← mapE_vT'_P5] at hA
  rw [← msgOf_B₀ a b0 b] at hB
  exact consistent_gen I st g α y3 (msgOf a b0 b) Q h b (msgOf_B₁ a b0 b) hA hB hQ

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
  have hN := fun y (hy : y ∈ P5.T') => numer_eval_T' I (Kc5Deployed.stmtOf stmt) (gOf w coins)
    (novE (honestH w coins α)) α (hC stmt w hw coins) (hHid I hIu hIv) hy
  have hdeg := natDegree_numer I (Kc5Deployed.stmtOf stmt) (gOf w coins) (novE (honestH w coins α)) α
    (by rw [gOf_u]; exact Novel.natDegree_nov_lt 23 _) (by rw [gOf_v]; exact Novel.natDegree_nov_lt 23 _)
    (Novel.natDegree_nov_lt 23 _)
  have hQ := mul_quot I (Kc5Deployed.stmtOf stmt) (gOf w coins) (novE (honestH w coins α)) α hN
  have hq := nov_qRaw stmt w coins α I hIu hIv hR _
    (natDegree_quot I (Kc5Deployed.stmtOf stmt) (gOf w coins) (novE (honestH w coins α)) α hdeg) hsz hQ
  have hdd := nov_ddRaw stmt w coins α I hIu hIv
  have hA := tdA_poly (honestRaw stmt w coins α).1 (honestRaw stmt w coins α).2 sigmaTop hden
  rw [hq, hdd, low, sub_add_cancel] at hA
  have hB := mulX_poly (honestH w coins α) hsz htop
  rw [numer] at hQ
  exact consistent_of I (Kc5Deployed.stmtOf stmt) (gOf w coins) α _ _ _ _ _ hA hB hQ

/-! ## Axioms -/

/-- info: 'PcsQuotient5.C5.honestIface_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms honestIface_of

end PcsQuotient5.C5
