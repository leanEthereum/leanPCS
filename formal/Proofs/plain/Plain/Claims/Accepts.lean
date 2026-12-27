-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from
-- `Proofs/membership/Membership/Claims/Accepts.lean` (membership v5g's claims at `2^22` rows), for v5p's plain claims
-- at `2^23` rows and any circuit.
module

public import Plain.Claims.Read
public import Membership.Claims.Accepts
public import Base.Facts

/-!
# The plain claims hold of tables only if F1's verifier accepts their polynomials

**`accepts_of_claims`**: if `Spec.Plain.plainClaimsAt 23` returns claims and plain `W` (`25` variables), the committed
index words of a padded wiring `σ` (`25`) and plain `T` (`28`) satisfy them (`Holds`), then
`Membership.F1.Accepts Y³ I` holds of `readW W`, `readT T` at the challenges and the stream's values, for the index
`I = index wiring σ hσ` (`Read`), any F1 wiring whose successors are `σ`'s and whose pin `k` is row `k`.
**`claimsAt_lengths`**: the three points have `25`, `25`, `28` coordinates.

`plainClaimsAt` at `2^23` rows is `claimsBody` behind its degeneracy check (`claimsAt_eq`, by `rfl`): the claims'
points are the data's points with coordinates inserted (`Cut`), at the coordinates `w_k(s) / (1 + w_k(s))`. Plain
`W` is read at the data point itself; plain `T` at membership's copy point without its `a = 0` coordinate.
-/

@[expose] public section

open Finset Polynomial

namespace Plain.Claims

open Spec.Field Spec.Membership QuotientSecurity LeanPcs.Field
open Plain (R' rowE idx)
open Membership.Claims (Holds holds_iff_mle take_ofFn_insert drop_ofFn_insert ofFn_insertNth ofFn_snoc' one_add_div_self
  one_add_div_add mle_cons one_add_e0 one_add_e1 scale_eq copy_final pinnedAt map_tablePoly sq_iterate_succ_add_one
  chain_getD mle_add mle_smul digitsEval_cons pinPoints_length)
open Base.Ntt (one_add_ey_ne_zero one_add_ey_sq_ne_zero)
open Membership.F1 (Wiring pinCount)

/-! ## `plainClaimsAt` at `2^23` rows -/

/-- The verifier's `w_k(s)`, `k ≤ 24`. -/
def wk (s : E) (k : ℕ) : E := (chain s 25).getD k 0

/-- The degeneracy check's factors. -/
def dens (α s t nU nV : E) : List E :=
  let z := wk s 24
  let zeta := z * s
  let dd := (α + s) * (α + nU) * ((α + s + gammaE) * (α + nV))
  (List.range 24).map (fun k ↦ 1 + wk s k) ++ [1 + zeta, zeta + dd] ++ pinPoints.map (fun p ↦ s + ofK p) ++
    [1 + t + s]

/-- **`plainClaimsAt`'s claims** at `2^23` rows, after its degeneracy check (its text, `h = 24`, `xb = 21`). -/
def claimsBody (words : List K) (α s t r x c sum nU nV : E) : Claims :=
  let z := wk s 24
  let zeta := z * s
  let du := (α + s) * (α + nU)
  let dv := (α + s + gammaE) * (α + nV)
  let dd := du * dv
  let p := (List.range 24).map fun k ↦ wk s k * (1 + wk s k)⁻¹
  let nRest := (List.range' 1 (24 - 1)).foldl (fun acc k ↦ acc * (1 + wk s k)⁻¹) 1
  let nAll := nRest * (1 + wk s 0)⁻¹
  let conicInverse := (1 + t + s)⁻¹
  let c0 := (t + s) * conicInverse
  let t2 := t * t
  let witnessValue := nRest * conicInverse * ((1 + t2) * x + t2 * c + (t + t2) * sum)
  let witnessPoint := [c0] ++ p.drop 1 ++ [t]
  let wiringValue := nAll * ((1 + r) * nU + r * nV)
  let gate := sum + c + x * c
  let rest := x * (s + nU) * dv + c * (s + gammaE + nV) * du +
    y3 * (z * pinnedAt words s x * dv + rowsNextAt s * gate)
  let ((e0, e1), scale) := limbCoordinates
  let copyInverse := (zeta + dd)⁻¹
  let copyValue := scale * nAll * (1 + zeta)⁻¹ * s * rest * copyInverse
  let copyPoint := p.take 21 ++ [e0, e1] ++ p.drop 21 ++ [zeta * (1 + zeta)⁻¹, dd * copyInverse]
  ⟨⟨witnessPoint, witnessValue⟩, ⟨p ++ [r], wiringValue⟩, ⟨copyPoint, copyValue⟩⟩

/-- **`plainClaimsAt` at `2^23` rows**: `claimsBody` unless a factor of the degeneracy check vanishes. -/
theorem claimsAt_eq (words : List K) (α s t r x c sum nU nV : E) :
    Spec.Plain.plainClaimsAt Spec.Plain.plainLogRows words α s t r x c sum nU nV =
      if (dens α s t nU nV).foldl (· * ·) 1 * s * wk s 24 = 0 then none
      else some (claimsBody words α s t r x c sum nU nV) := rfl

/-! ## Non-degeneracy -/

/-- What the degeneracy check rules out. -/
structure NonDeg (α s t nU nV : E) : Prop where
  one_add : ∀ k < 24, 1 + QuotientSecurity.sq^[k] s ≠ 0
  zeta : 1 + QuotientSecurity.sq^[24] s * s ≠ 0
  copy : QuotientSecurity.sq^[24] s * s + (α + s) * (α + nU) * ((α + s + gammaE) * (α + nV)) ≠ 0
  pins : ∀ k < 8, s + ofK (pinPoints.getD k 0) ≠ 0
  conic : 1 + t + s ≠ 0

/-- `wk s k` is `sq^[k] s` for `k < 25`. -/
theorem wk_eq (s : E) {k : ℕ} (hk : k < 25) : wk s k = QuotientSecurity.sq^[k] s := chain_getD s hk

/-- The challenges are nondegenerate if the product of the denominators, `s` and `w₂₄(s)` is nonzero. -/
theorem nonDeg_of {α s t nU nV : E} (h : (dens α s t nU nV).foldl (· * ·) 1 * s * wk s 24 ≠ 0) :
    NonDeg α s t nU nV := by
  rw [← List.prod_eq_foldl] at h
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hmem : ∀ e ∈ dens α s t nU nV, e ≠ 0 := fun e he h0 => h1 (List.prod_eq_zero (h0 ▸ he))
  refine ⟨fun k hk => ?_, ?_, ?_, fun k hk => ?_, ?_⟩
  · have := hmem (1 + wk s k) (by
      unfold dens; dsimp only
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))))
    rwa [wk_eq s (by omega)] at this
  · have := hmem (1 + wk s 24 * s) (by simp [dens])
    rwa [wk_eq s (by norm_num)] at this
  · have := hmem (wk s 24 * s + (α + s) * (α + nU) * ((α + s + gammaE) * (α + nV))) (by simp [dens])
    rwa [wk_eq s (by norm_num)] at this
  · refine hmem _ ?_
    have hm : pinPoints.getD k 0 ∈ pinPoints := by
      rw [List.getD_eq_getElem _ _ (by rw [pinPoints_length]; exact hk)]
      exact List.getElem_mem _
    unfold dens; dsimp only
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩))
  · exact hmem _ (by simp [dens])

/-! ## The points as data points with coordinates inserted -/

/-- The coordinates `p_k = w_k(s) / (1 + w_k(s))`, `k < 24`. -/
def coordFn (s : E) (k : Fin 24) : E := QuotientSecurity.sq^[(k : ℕ)] s / (1 + QuotientSecurity.sq^[(k : ℕ)] s)

theorem coords_eq (s : E) :
    ((List.range 24).map fun k ↦ wk s k * (1 + wk s k)⁻¹) = List.ofFn (coordFn s) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, coordFn]
    rw [wk_eq s (by simp at h1; omega), div_eq_mul_inv]

/-- The witness claim's point: `(c₀, p₁ … p₂₃, t)`, plain `W`'s data point itself. -/
def witnessData (s t : E) : Fin 25 → E :=
  Fin.snoc (Fin.cons ((t + s) * (1 + t + s)⁻¹) (fun k : Fin 23 ↦ coordFn s k.succ) : Fin 24 → E) t

/-- The witness claim's point is `witnessData s t`. -/
theorem witnessPoint_eq (s t : E) :
    [(t + s) * (1 + t + s)⁻¹] ++ ((List.range 24).map fun k ↦ wk s k * (1 + wk s k)⁻¹).drop 1 ++ [t] =
      List.ofFn (witnessData s t) := by
  rw [witnessData, ofFn_snoc', List.ofFn_succ, coords_eq, List.ofFn_succ (f := coordFn s)]
  simp

/-- The copy claim's point: membership's without its `a = 0` coordinate. -/
def copyFn (s e0 e1 z k : E) : Fin 28 → E :=
  Fin.snoc (Fin.snoc (Fin.insertNth (21 : Fin 26) e0 (Fin.insertNth (21 : Fin 25) e1 (coordFn s) : Fin 25 → E) :
    Fin 26 → E) z : Fin 27 → E) k

/-- The copy claim's point, as a list, is `copyFn s e0 e1 z k`. -/
theorem copyPoint_eq (s e0 e1 z k : E) :
    ((List.range 24).map fun k ↦ wk s k * (1 + wk s k)⁻¹).take 21 ++ [e0, e1] ++
        ((List.range 24).map fun k ↦ wk s k * (1 + wk s k)⁻¹).drop 21 ++ [z, k] =
      List.ofFn (copyFn s e0 e1 z k) := by
  rw [coords_eq, copyFn, ofFn_snoc', ofFn_snoc', ofFn_insertNth, ofFn_insertNth]
  simp only [show ((21 : Fin 26) : ℕ) = 21 from rfl, show ((21 : Fin 25) : ℕ) = 21 from rfl]
  rw [take_ofFn_insert _ _ (by simp), drop_ofFn_insert _ _ (by simp)]
  simp

/-- The wiring claim's point is `coordFn s` with `r` appended. -/
theorem wiringPoint_eq (s r : E) :
    ((List.range 24).map fun k ↦ wk s k * (1 + wk s k)⁻¹) ++ [r] = List.ofFn (Fin.snoc (coordFn s) r : Fin 25 → E) := by
  rw [ofFn_snoc', coords_eq]

/-- **The claims' points have their commitments' numbers of variables**: `25` (`W`), `25` (the index), `28`
(`T`). -/
theorem claimsAt_lengths {words : List K} {α s t r x c sum nU nV : E} {cl : Claims}
    (h : Spec.Plain.plainClaimsAt Spec.Plain.plainLogRows words α s t r x c sum nU nV = some cl) :
    cl.witness.point.length = 25 ∧ cl.wiring.point.length = 25 ∧ cl.copy.point.length = 28 := by
  rw [claimsAt_eq] at h
  split_ifs at h
  obtain rfl := (Option.some.inj h).symm
  refine ⟨?_, ?_, ?_⟩
  · show (_ ++ [t]).length = 25
    rw [witnessPoint_eq, List.length_ofFn]
  · show (_ ++ [r]).length = 25
    rw [wiringPoint_eq, List.length_ofFn]
  · show (_ ++ [_, _]).length = 28
    rw [copyPoint_eq, List.length_ofFn]

/-! ## The algebra of the claims -/

/-- `∏_{k < 24} (1 + w_k(s))`. -/
noncomputable def normProd (s : E) : E := ∏ k : Fin 24, (1 + QuotientSecurity.sq^[(k : ℕ)] s)

/-- `∏_{1 ≤ k < 24} (1 + w_k(s))`. -/
noncomputable def normProd' (s : E) : E := ∏ k : Fin 23, (1 + QuotientSecurity.sq^[(k : ℕ) + 1] s)

/-- The product of `(1 + w_k(s))⁻¹` over `1 ≤ k < 24` is `(normProd' s)⁻¹`. -/
theorem nRest_eq (s : E) :
    (List.range' 1 (24 - 1)).foldl (fun acc k ↦ acc * (1 + wk s k)⁻¹) 1 = (normProd' s)⁻¹ := by
  rw [Base.foldl_range'_mul, one_mul, normProd', ← prod_inv_distrib,
    Fin.prod_univ_eq_prod_range (fun k => (1 + QuotientSecurity.sq^[k + 1] s)⁻¹) 23]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [wk_eq s (by simp at hk; omega), add_comm 1 k]

/-- The product of `(1 + w_k(s))⁻¹` over all `k < 24` is `(normProd s)⁻¹`. -/
theorem nAll_eq (s : E) :
    (List.range' 1 (24 - 1)).foldl (fun acc k ↦ acc * (1 + wk s k)⁻¹) 1 * (1 + wk s 0)⁻¹ = (normProd s)⁻¹ := by
  rw [nRest_eq, wk_eq s (by norm_num), normProd, Fin.prod_univ_succ, mul_inv, mul_comm]
  rfl

/-- `normProd s` is nonzero when no `1 + w_k(s)` vanishes for `k < 24`. -/
theorem normProd_ne_zero {s : E} (h : ∀ k < 24, 1 + QuotientSecurity.sq^[k] s ≠ 0) : normProd s ≠ 0 :=
  prod_ne_zero_iff.mpr fun k _ => h k k.isLt

/-- `normProd' s` is nonzero when no `1 + w_k(s)` vanishes for `k < 24`. -/
theorem normProd'_ne_zero {s : E} (h : ∀ k < 24, 1 + QuotientSecurity.sq^[k] s ≠ 0) : normProd' s ≠ 0 :=
  prod_ne_zero_iff.mpr fun k _ => h (k + 1) (by omega)

/-! ## The witness claim -/

variable (wiring : Wiring R') (sigma : Array ℕ)

section Witness

variable (W : Vector K (2 ^ 25)) (s t : E)

/-- Plain `W`'s novel-basis sums on the digits `w₁ … w₂₃`: `ũ`'s (`y = false`) or `ṽ`'s, its coefficients with
bit `0` equal to `x`. -/
def half (x y : Bool) : E :=
  digitsEval (fun b : Fin 23 → Bool ↦ ofK (wData W (Fin.snoc (Fin.cons x b) y)))
    (fun k : Fin 23 ↦ QuotientSecurity.sq^[(k : ℕ) + 1] s)

/-- `W`'s data extension at `witnessData s t` is the halves of `W` combined, over `normProd' s`. -/
theorem witness_data_mle (h : ∀ k < 24, 1 + QuotientSecurity.sq^[k] s ≠ 0) :
    mle (fun b ↦ ofK (wData W b)) (witnessData s t) =
      ((1 + t) *
          ((1 + (t + s) * (1 + t + s)⁻¹) * half W s false false + (t + s) * (1 + t + s)⁻¹ * half W s true false) +
        t * ((1 + (t + s) * (1 + t + s)⁻¹) * half W s false true +
          (t + s) * (1 + t + s)⁻¹ * half W s true true)) / normProd' s := by
  have hd : ∀ c : (Fin 23 → Bool) → E, mle c (fun k : Fin 23 ↦ coordFn s k.succ) =
      digitsEval c (fun k : Fin 23 ↦ QuotientSecurity.sq^[(k : ℕ) + 1] s) / normProd' s := fun c =>
    mle_eq_digitsEval_div c (fun k : Fin 23 ↦ QuotientSecurity.sq^[(k : ℕ) + 1] s) (fun k => h _ (by omega))
  unfold witnessData
  rw [mle_snoc, mle_cons, mle_cons, hd, hd, hd, hd]
  unfold half
  ring

theorem u_eval : (Membership.F1.mapE (E := E) (readW wiring W).1.u).eval s =
    half W s false false + s * half W s true false := by
  show (Polynomial.map (algebraMap K E) (tablePoly (uTab W))).eval s = _
  rw [map_tablePoly, tablePoly_eval, digitsEval_cons]
  rfl

theorem v_eval : (Membership.F1.mapE (E := E) (readW wiring W).1.v).eval s =
    half W s false true + s * half W s true true := by
  show (Polynomial.map (algebraMap K E) (tablePoly (vTab W))).eval s = _
  rw [map_tablePoly, tablePoly_eval, digitsEval_cons]
  rfl

theorem digits_succ_add_one :
    (fun k : Fin 23 ↦ QuotientSecurity.sq^[(k : ℕ) + 1] (s + 1)) = fun k : Fin 23 ↦
        QuotientSecurity.sq^[(k : ℕ) + 1] s :=
  funext fun k => sq_iterate_succ_add_one k s

theorem u_eval_one : (Membership.F1.mapE (E := E) (readW wiring W).1.u).eval (s + 1) =
    half W s false false + (s + 1) * half W s true false := by
  show (Polynomial.map (algebraMap K E) (tablePoly (uTab W))).eval (s + 1) = _
  rw [map_tablePoly, tablePoly_eval, digitsEval_cons]
  show digitsEval _ (fun k : Fin 23 ↦ QuotientSecurity.sq^[(k : ℕ) + 1] (s + 1)) +
    (s + 1) * digitsEval _ (fun k : Fin 23 ↦ QuotientSecurity.sq^[(k : ℕ) + 1] (s + 1)) = _
  rw [digits_succ_add_one]
  rfl

theorem v_eval_one : (Membership.F1.mapE (E := E) (readW wiring W).1.v).eval (s + 1) =
    half W s false true + (s + 1) * half W s true true := by
  show (Polynomial.map (algebraMap K E) (tablePoly (vTab W))).eval (s + 1) = _
  rw [map_tablePoly, tablePoly_eval, digitsEval_cons]
  show digitsEval _ (fun k : Fin 23 ↦ QuotientSecurity.sq^[(k : ℕ) + 1] (s + 1)) +
    (s + 1) * digitsEval _ (fun k : Fin 23 ↦ QuotientSecurity.sq^[(k : ℕ) + 1] (s + 1)) = _
  rw [digits_succ_add_one]
  rfl

/-- **F1's witness reading of the true values** is the data's extension at the conic point. -/
theorem wRead_trueVals (c0 : E) :
    Membership.F1.wRead c0 t s (Membership.F1.trueVals (readW wiring W).1 s) =
      (1 + t) * ((1 + c0) * half W s false false + c0 * half W s true false) +
        t * ((1 + c0) * half W s false true + c0 * half W s true true) := by
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  unfold Membership.F1.wRead
  rw [Fin.sum_univ_four]
  simp only [Membership.F1.rankOne, Membership.F1.partials, Membership.F1.trueVals,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [u_eval_one, v_eval_one, u_eval, v_eval]
  set Au := half W s false false
  set Bu := half W s true false
  set Av := half W s false true
  set Bv := half W s true true
  linear_combination ((1 + t) * (1 + c0) * (s * Bu + s * Au + s ^ 2 * Bu) + (1 + t) * c0 * (Au + s * Bu) +
    t * (1 + c0) * (s * Bv + s * Av + s ^ 2 * Bv) + t * c0 * (Av + s * Bv)) * two

end Witness

/-! ## The copy claim -/

/-- The slot coordinates `e₀, e₁` weigh the slots `1, Y², Y, Y³` times the scale `ε`. -/
theorem slots_mle (T : Vector K (2 ^ 28)) (g3 g4 : Bool) (u : Fin 24 → E) :
    (1 + limbCoordinates.1.1) * ((1 + limbCoordinates.1.2) * mle (fun b ↦ ofK (tWord T false false g3 g4 b)) u +
          limbCoordinates.1.2 * mle (fun b ↦ ofK (tWord T false true g3 g4 b)) u) +
        limbCoordinates.1.1 * ((1 + limbCoordinates.1.2) * mle (fun b ↦ ofK (tWord T true false g3 g4 b)) u +
          limbCoordinates.1.2 * mle (fun b ↦ ofK (tWord T true true g3 g4 b)) u) =
      limbCoordinates.2 * mle (tCol T g3 g4) u := by
  have hcol : mle (tCol T g3 g4) u = mle (fun b ↦ ofK (tWord T false false g3 g4 b)) u +
      ey * ey * mle (fun b ↦ ofK (tWord T true false g3 g4 b)) u +
      ey * mle (fun b ↦ ofK (tWord T false true g3 g4 b)) u +
      ey * ey * ey * mle (fun b ↦ ofK (tWord T true true g3 g4 b)) u := by
    unfold tCol
    rw [mle_add, mle_add, mle_add, mle_smul, mle_smul, mle_smul]
  rw [hcol, one_add_e0, one_add_e1, scale_eq]
  have hY := one_add_ey_ne_zero
  have hY2 := one_add_ey_sq_ne_zero
  show (1 + ey * ey)⁻¹ * ((1 + ey)⁻¹ * _ + ey * (1 + ey)⁻¹ * _) +
    ey * ey * (1 + ey * ey)⁻¹ * ((1 + ey)⁻¹ * _ + ey * (1 + ey)⁻¹ * _) = _
  field_simp
  ring

theorem readT_A₀ (T : Vector K (2 ^ 28)) : (readT wiring T).1.A₀ = tablePoly (tCol T false false) := rfl
theorem readT_A₁ (T : Vector K (2 ^ 28)) : (readT wiring T).1.A₁ = tablePoly (tCol T true false) := rfl
theorem readT_B₀ (T : Vector K (2 ^ 28)) : (readT wiring T).1.B₀ = tablePoly (tCol T false true) := rfl
theorem readT_B₁ (T : Vector K (2 ^ 28)) : (readT wiring T).1.B₁ = tablePoly (tCol T true true) := rfl

section Claims

variable {stmt : Statement} {α s t r x c sum nU nV : E}

/-- The multilinear extension at `s`'s coordinates is the table's polynomial at `s` over `normProd s`, off a
degenerate `s`. -/
theorem mle_coordFn (ND : NonDeg α s t nU nV) (c : (Fin 24 → Bool) → E) :
    mle c (coordFn s) = (tablePoly c).eval s / normProd s :=
  mle_eq_tablePoly_eval c s (fun k => ND.one_add k k.isLt)

/-- **The witness claim gives F1's conic check**: where it holds of `W`, off a degenerate `s`, the conic's read of
`W`'s message's true values at `s` is that of the values `x, c, sum`. -/
theorem conic_of_witness (W : Vector K (2 ^ 25)) (ND : NonDeg α s t nU nV)
    (hW : Holds W (claimsBody stmt.words α s t r x c sum nU nV).witness) :
    Membership.F1.wRead (Membership.F1.conicC0 t s) t s (Membership.F1.trueVals (readW wiring W).1 s) =
      Membership.F1.wRead (Membership.F1.conicC0 t s) t s (Membership.F1.expand ![x, c, sum]) := by
  have hN1 := normProd'_ne_zero ND.one_add
  have h1 := (holds_iff_mle W _ _ (witnessPoint_eq s t)).mp hW
  rw [witness_mle, witness_data_mle W s t ND.one_add] at h1
  have hv : (claimsBody stmt.words α s t r x c sum nU nV).witness.value =
      (normProd' s)⁻¹ * (1 + t + s)⁻¹ * ((1 + t * t) * x + t * t * c + (t + t * t) * sum) := by
    rw [← nRest_eq]; rfl
  rw [hv, div_eq_iff hN1] at h1
  apply mul_left_cancel₀ ND.conic
  rw [wRead_trueVals, Membership.F1.wRead_conic t s ND.conic]
  unfold Membership.F1.conicC0
  have hK : ∀ K0 : E, (1 + t + s) * ((normProd' s)⁻¹ * (1 + t + s)⁻¹ * K0 * normProd' s) = K0 := by
    intro K0
    have e1 := mul_inv_cancel₀ hN1
    have e2 := mul_inv_cancel₀ ND.conic
    linear_combination (K0 * normProd' s * (normProd' s)⁻¹) * e2 + K0 * e1
  rw [h1, hK]
  simp only [Membership.F1.expand, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **The wiring claim gives F1's wiring check**: where it holds of the index words, off a degenerate `s`,
`nU, nV` are `σ_u(s), σ_v(s)` up to their combination by `r`. -/
theorem sigma_of_wiring
    (hσ : ∀ i, idx (wiring.σ i) = sigma.getD (idx i) 0)
    (ND : NonDeg α s t nU nV) (hI : Holds (iw sigma)
      (claimsBody stmt.words α s t r x c sum nU nV).wiring) :
    (1 + r) * (Membership.F1.mapE (index wiring sigma hσ).sigmaU).eval s +
        r * (Membership.F1.mapE (index wiring sigma hσ).sigmaV).eval s = (1 + r) * nU + r * nV := by
  have hN0 := normProd_ne_zero ND.one_add
  have hc := mle_coordFn ND
  have h2 := (holds_iff_mle (iw sigma) _ _ (wiringPoint_eq s r)).mp hI
  rw [wiring_mle, hc, hc] at h2
  have hv : (claimsBody stmt.words α s t r x c sum nU nV).wiring.value =
      (normProd s)⁻¹ * ((1 + r) * nU + r * nV) := by
    rw [← nAll_eq]; rfl
  rw [hv] at h2
  have hsu : (Membership.F1.mapE (E := E) (index wiring sigma hσ).sigmaU).eval s =
      (tablePoly fun b ↦ ofK (suTab sigma b)).eval s := by
    show (Polynomial.map (algebraMap K E) (tablePoly (suTab sigma))).eval s = _
    rw [map_tablePoly]; rfl
  have hsv : (Membership.F1.mapE (E := E) (index wiring sigma hσ).sigmaV).eval s =
      (tablePoly fun b ↦ ofK (svTab sigma b)).eval s := by
    show (Polynomial.map (algebraMap K E) (tablePoly (svTab sigma))).eval s = _
    rw [map_tablePoly]; rfl
  rw [hsu, hsv]
  apply mul_left_cancel₀ (inv_ne_zero hN0)
  linear_combination h2

/-- **The copy claim gives F1's copy check**: where it holds of `T`, off a degenerate `s`, `T`'s message passes the
copy check at `α, s` and the values `x, c, sum, nU, nV`. -/
theorem copyCheck_of_copy
    (hpins : ∀ k : Fin pinCount, wiring.pins k = rowE ⟨k.val, lt_of_lt_of_le k.isLt (by decide)⟩)
    (T : Vector K (2 ^ 28)) (ND : NonDeg α s t nU nV)
    (hT : Holds T (claimsBody stmt.words α s t r x c sum nU nV).copy) :
    Membership.F1.copyCheck y3 (params wiring) (fun k ↦ anchorValues stmt.words k.val) (readT wiring T).1 α s
      ![x, c, sum] nU nV := by
  have hN0 := normProd_ne_zero ND.one_add
  have hc := mle_coordFn ND
  have h3 := (holds_iff_mle T _ _ (copyPoint_eq s limbCoordinates.1.1 limbCoordinates.1.2
    (wk s 24 * s * (1 + wk s 24 * s)⁻¹)
    ((α + s) * (α + nU) * ((α + s + gammaE) * (α + nV)) *
      (wk s 24 * s + (α + s) * (α + nU) * ((α + s + gammaE) * (α + nV)))⁻¹))).mp hT
  unfold copyFn at h3
  rw [copy_mle] at h3
  dsimp only at h3
  rw [slots_mle, slots_mle, slots_mle, slots_mle, hc, hc, hc, hc] at h3
  have hv : (claimsBody stmt.words α s t r x c sum nU nV).copy.value =
      limbCoordinates.2 * (normProd s)⁻¹ * (1 + wk s 24 * s)⁻¹ * s *
        (x * (s + nU) * ((α + s + gammaE) * (α + nV)) + c * (s + gammaE + nV) * ((α + s) * (α + nU)) +
          y3 * (wk s 24 * pinnedAt stmt.words s x * ((α + s + gammaE) * (α + nV)) +
            rowsNextAt s * (sum + c + x * c))) *
        (wk s 24 * s + (α + s) * (α + nU) * ((α + s + gammaE) * (α + nV)))⁻¹ := by
    rw [← nAll_eq]; rfl
  rw [hv, wk_eq s (by norm_num)] at h3
  have hz := ND.zeta
  have hcp := ND.copy
  rw [one_add_div_self hz, one_add_div_add hcp] at h3
  have hε : limbCoordinates.2 ≠ 0 := by
    rw [scale_eq]; exact inv_ne_zero (mul_ne_zero one_add_ey_ne_zero one_add_ey_sq_ne_zero)
  set z := QuotientSecurity.sq^[24] s
  set dd := (α + s) * (α + nU) * ((α + s + gammaE) * (α + nV))
  set R := x * (s + nU) * ((α + s + gammaE) * (α + nV)) + c * (s + gammaE + nV) * ((α + s) * (α + nU)) +
    y3 * (z * pinnedAt stmt.words s x * ((α + s + gammaE) * (α + nV)) + rowsNextAt s * (sum + c + x * c))
  have key : z * s * ((tablePoly (tCol T false false)).eval s + z * s * (tablePoly (tCol T true false)).eval s) +
      dd * ((tablePoly (tCol T false true)).eval s + z * s * (tablePoly (tCol T true true)).eval s) = s * R := by
    have hf : (z * s + dd)⁻¹ * (1 + z * s)⁻¹ * limbCoordinates.2 * (normProd s)⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hcp) (inv_ne_zero hz)) hε) (inv_ne_zero hN0)
    apply mul_left_cancel₀ hf
    linear_combination h3
  unfold Membership.F1.copyCheck
  dsimp only
  have hg : algebraMap K E ((params wiring).γ + 1) = gammaE := by rw [← gamma1_eq]; rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [kap_eq hpins stmt.words s x ND.pins, vRows1_eval, hg]
  simp only [Membership.F1.qPoly, Membership.F1.xhPoly, Membership.F1.zeta, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, vT'_eval, readT_A₀, readT_A₁, readT_B₀, readT_B₁]
  exact copy_final _ _ _ _ _ _ _ _ key

end Claims

/-- **The plain claims hold of tables only if F1's verifier accepts their polynomials**: if `plainClaimsAt` returns
claims and plain `W`, the committed index words of `σ` and plain `T` satisfy them, `Membership.F1.Accepts Y³` holds of
`readW W`, `readT T` at the challenges and the stream's values, for the index `index wiring σ hσ`. -/
theorem accepts_of_claims
    (hσ : ∀ i, idx (wiring.σ i) = sigma.getD (idx i) 0)
    (hpins : ∀ k : Fin pinCount, wiring.pins k = rowE ⟨k.val, lt_of_lt_of_le k.isLt (by decide)⟩)
    {stmt : Statement} {α s t r x c sum nU nV : E} {cl : Claims}
    (h : Spec.Plain.plainClaimsAt Spec.Plain.plainLogRows stmt.words α s t r x c sum nU nV = some cl)
    (W : Vector K (2 ^ 25)) (T : Vector K (2 ^ 28))
    (hW : Holds W cl.witness) (hI : Holds (iw sigma) cl.wiring) (hT : Holds T cl.copy) :
    Membership.F1.Accepts y3 (index wiring sigma hσ) (fun k ↦ anchorValues stmt.words k.val) (readW wiring W).1
      (readT wiring T).1 α s ![x, c, sum] nU nV t r := by
  rw [claimsAt_eq] at h
  split_ifs at h with hdeg
  obtain rfl := (Option.some.inj h).symm
  have ND := nonDeg_of hdeg
  exact ⟨⟨ND.conic, conic_of_witness wiring W ND hW⟩, sigma_of_wiring wiring sigma hσ ND hI,
    copyCheck_of_copy wiring hpins T ND hT⟩

end Plain.Claims

end
