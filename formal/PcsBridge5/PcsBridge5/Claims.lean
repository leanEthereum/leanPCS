-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-M), after this repository's `formal/EndToEnd/PcsBridge/Kc3Claims.lean` (`claimsAt_spec`) and
-- `Kc3Accepts.lean` (`witness_mle'`, `copy_mle`) for v5z's claims and layouts.
import PcsBridge5.Read

/-!
# v5z's three claims on the tables, as polynomial values

At a challenge `s` that is not degenerate (`degenerate5 23 α s t nU nV = false`, `NonDeg`), with `w_k = S^k(s)`:

* the scales: `normRest5 s 23 = (claimScale 1 22 s)⁻¹`, `normAll5 s 23 = (claimScale 0 23 s)⁻¹`; the coordinates
  `coords5 s 23` are `claimPoint 0 23 s`;
* **`colEval_witness`**: `W`'s claim at `embedPoint (c₀, p₁ … p₂₂, c₂₃)` is `wRead c₀ c₂₃ s (trueVals (readW5 W) s)`
  over `claimScale 1 22 s`;
* **`colEval_wiring`**: the index's claim at `(p, r)` is `(1 + r) σ_u(s) + r σ_v(s)` over `claimScale 0 23 s`;
* **`colEval_copy`**: `T`'s claim at `MaskKer.point (p, ε₀, ε₁, ζ', κ)` is
  `((1 + κ)((1 + ζ') A₀(s) + ζ' A₁(s)) + κ((1 + ζ') B₀(s) + ζ' B₁(s)))` over `(1 + Y)(1 + Y²) claimScale 0 23 s`.
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 20000

open Finset Polynomial

namespace PcsBridge5

open LeanVM.Parameters LeanVM.Protocol QuotientSecurity PcsQuotient.Domain PcsQuotient5
open PcsQuotient (ey)

/-! ## The digits -/

theorem wAt5_eq {s : E} {k : ℕ} (hk : k ≤ 23) : wAt5 s 23 k = sq^[k] s := by
  unfold wAt5
  rw [PcsBridge.Kc3.digitsOf_eq, PcsBridge.Kc3.getD_map_range _ (by omega)]

/-- **A challenge that is not degenerate**: what `degenerate5 = false` gives. -/
structure NonDeg (α s t nU nV : E) : Prop where
  one_add : ∀ k < 23, 1 + sq^[k] s ≠ 0
  zeta : 1 + sq^[23] s * s ≠ 0
  copy : sq^[23] s * s + (α + s) * (α + nU) * ((α + s + gamma5 23) * (α + nV)) ≠ 0
  pins : ∀ k < 11, s + ofK (pinPoints5.getD k 0) ≠ 0
  conic : 1 + t + s ≠ 0
  s0 : s ≠ 0
  z0 : sq^[23] s ≠ 0

theorem nonDeg_of {α s t nU nV : E} (h : degenerate5 23 α s t nU nV = false) : NonDeg α s t nU nV := by
  unfold degenerate5 at h
  simp only [Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨hl, hs⟩, hz⟩ := h
  have hz' : sq^[23] s ≠ 0 := by rwa [wAt5_eq le_rfl] at hz
  refine ⟨fun k hk => ?_, ?_, ?_, fun k hk => ?_, ?_, hs, hz'⟩
  · have hm : 1 + wAt5 s 23 k ∈ List.map (fun k => 1 + wAt5 s 23 k) (List.range 23) :=
      List.mem_map_of_mem (List.mem_range.mpr hk)
    have := hl (1 + wAt5 s 23 k) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))
    rwa [wAt5_eq (by omega)] at this
  · have := hl (1 + wAt5 s 23 23 * s) (by simp)
    rwa [wAt5_eq le_rfl] at this
  · have := hl (wAt5 s 23 23 * s + (α + s) * (α + nU) * ((α + s + gamma5 23) * (α + nV))) (by simp)
    rwa [wAt5_eq le_rfl] at this
  · have hmem : pinPoints5.getD k 0 ∈ pinPoints5 := by
      rw [List.getD_eq_getElem _ _ (by simp [pinPoints5, PcsQuotient.publicRows, PcsQuotient.publicWords]; omega)]
      exact List.getElem_mem _
    exact hl _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hmem)))
  · exact hl _ (List.mem_append_right _ (by simp))

/-! ## The scales and the coordinates -/

theorem normRest5_eq (s : E) : normRest5 s 23 = (claimScale 1 22 s)⁻¹ := by
  have h1 : ∀ k ∈ range 21, (1 + wAt5 s 23 (2 + k))⁻¹ = (1 + sq^[k + 1 + 1] s)⁻¹ := fun k hk => by
    rw [wAt5_eq (by simp at hk; omega), show 2 + k = k + 1 + 1 by omega]
  unfold normRest5 claimScale
  rw [show 23 - 2 = 21 from rfl, Compose.Reduce.foldl_range'_mul, prod_congr rfl h1, wAt5_eq (by norm_num),
    Fin.prod_univ_eq_prod_range (fun k => 1 + sq^[k + 1] s) 22, prod_range_succ' (fun k => 1 + sq^[k + 1] s) 21,
    mul_inv, prod_inv_distrib, mul_comm]

theorem normAll5_eq (s : E) : normAll5 s 23 = (claimScale 0 23 s)⁻¹ := by
  unfold normAll5
  rw [normRest5_eq, wAt5_eq (by norm_num), claimScale, claimScale,
    Fin.prod_univ_eq_prod_range (fun k => 1 + sq^[k + 1] s) 22,
    Fin.prod_univ_eq_prod_range (fun k => 1 + sq^[k + 0] s) 23, prod_range_succ' (fun k => 1 + sq^[k + 0] s),
    mul_inv]

theorem coords5_getD (s : E) : (fun k : Fin 23 => (coords5 s 23).getD k 0) = claimPoint 0 23 s := by
  funext k
  unfold coords5 claimPoint
  rw [PcsBridge.Kc3.getD_map_range _ k.isLt, wAt5_eq (by omega), add_zero, div_eq_mul_inv]

theorem length_coords5 (s : E) : (coords5 s 23).length = 23 := by simp [coords5]

/-! ## The points as functions -/

theorem getD_cons_fun (x : E) (l : List E) {m : ℕ} :
    (fun k : Fin (m + 1) => (x :: l).getD k 0) = Fin.cons x (fun k : Fin m => l.getD k 0) := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k <;> simp

/-- `l.take i ++ [a, b] ++ l.drop i` is `a` inserted at `i` into `b` inserted at `i`. -/
theorem take_two_drop (l : List E) (i : ℕ) (hi : i ≤ l.length) (a b : E) :
    l.take i ++ [a, b] ++ l.drop i =
      (l.take i ++ b :: l.drop i).take i ++ a :: (l.take i ++ b :: l.drop i).drop i := by
  have ht : (l.take i).length = i := by rw [List.length_take]; omega
  simp [ht]

/-- **`W`'s claim point** (`MaskHA.embedPoint`, `24` data coordinates): `1` at `19`, `0` at `20`. -/
theorem embedPoint_fun (L : List E) (hL : L.length = 24) :
    (fun k : Fin 26 => (MaskHA.embedPoint L).getD k 0) =
      Fin.insertNth (19 : Fin 26) 1 (Fin.insertNth (19 : Fin 25) 0 (fun k : Fin 24 => L.getD k 0)) := by
  have e : MaskHA.embedPoint L = L.take 19 ++ [1, 0] ++ L.drop 19 := by
    simp only [MaskHA.embedPoint, MaskHA.inLane, hL, PcsQuotient.laneFold]
  have hL' : (L.take 19 ++ (0 : E) :: L.drop 19).length = 25 := by simp [hL]
  rw [e, take_two_drop L 19 (by omega), getD_insert _ hL' 19 (by norm_num) 1]
  rw [getD_insert L hL 19 (by norm_num) 0]
  rfl

/-- The witness claim's data point: `(c₀, p₁ … p₂₂, c₂₃)`. -/
theorem witnessPoint_fun (c0 c23 s : E) :
    (fun k : Fin 24 => ([c0] ++ ((coords5 s 23).drop 1).take 22 ++ [c23]).getD k 0) =
      Fin.snoc (Fin.cons c0 (claimPoint 1 22 s) : Fin 23 → E) c23 := by
  rw [show [c0] ++ ((coords5 s 23).drop 1).take 22 ++ [c23] = (c0 :: ((coords5 s 23).drop 1).take 22) ++ [c23]
    from rfl, getD_snoc _ (by simp [length_coords5]) c23, getD_cons_fun c0 _ (m := 22)]
  congr 2
  funext k
  have hk := k.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getElem?_drop,
    ← List.getD_eq_getElem?_getD]
  have := congrFun (coords5_getD s) ⟨1 + k, by omega⟩
  simp only at this
  rw [this]
  simp only [claimPoint, add_zero]
  rw [show 1 + (k : ℕ) = k + 1 by omega]

/-- The copy claim's point (`MaskKer.point 24`): `ε₀, ε₁, 0` at `20, 21, 22`, then the digit and the kind. -/
theorem copyPoint_fun (p : List E) (hp : p.length = 23) (e0 e1 d κ : E) :
    (fun k : Fin 28 => (MaskKer.point 24 p e0 e1 d κ).getD k 0) =
      Fin.snoc (Fin.snoc (Fin.insertNth (20 : Fin 26) e0 (Fin.insertNth (20 : Fin 25) e1
        (Fin.insertNth (20 : Fin 24) 0 (fun k : Fin 23 => p.getD k 0)))) d) κ := by
  set M := p.take 20 ++ [e0, e1, 0] ++ p.drop 20 with hM
  have e : MaskKer.point 24 p e0 e1 d κ = (M ++ [d]) ++ [κ] := by
    simp only [MaskKer.point, MaskKer.kernelBits, hM, List.append_assoc]; rfl
  have hMl : M.length = 26 := by simp [hM, hp]
  rw [e, getD_snoc _ (by simp [hMl]) κ, getD_snoc _ hMl d]
  congr 2
  have h1 : (p.take 20 ++ (0 : E) :: p.drop 20).length = 24 := by simp [hp]
  have h2 : ((p.take 20 ++ (0 : E) :: p.drop 20).take 20 ++ e1 :: (p.take 20 ++ (0 : E) :: p.drop 20).drop 20).length
      = 25 := by simp [hp]
  have eM : M = ((p.take 20 ++ (0 : E) :: p.drop 20).take 20 ++ e1 :: (p.take 20 ++ (0 : E) :: p.drop 20).drop 20).take 20
      ++ e0 :: ((p.take 20 ++ (0 : E) :: p.drop 20).take 20 ++ e1 :: (p.take 20 ++ (0 : E) :: p.drop 20).drop 20).drop 20 := by
    have ht : (p.take 20).length = 20 := by simp [hp]
    simp [hM, ht]
  rw [eM, getD_insert _ h2 20 (by norm_num) e0, getD_insert _ h1 20 (by norm_num) e1,
    getD_insert p hp 20 (by norm_num) 0]
  rfl

/-! ## Polynomials over `K` read in `E` -/

theorem sq_one_E : QuotientSecurity.sq (1 : E) = 0 := by
  simp only [QuotientSecurity.sq, mul_one]; exact CharTwo.add_self_eq_zero 1

theorem sq_iterate_succ_add_one (k : ℕ) (s : E) : sq^[k + 1] (s + 1) = sq^[k + 1] s := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, sq_add, sq_one_E, add_zero]

theorem eval_mapE_tablePoly {m : ℕ} (c : (Fin m → Bool) → K) (t : E) :
    (Kc5.mapE (tablePoly c) : E[X]).eval t = digitsEval (fun b => ofK (c b)) (fun k => sq^[(k : ℕ)] t) := by
  rw [Kc5.mapE, Compose.map_tablePoly, tablePoly_eval]

/-- A table's polynomial at `s`, its first coordinate `0`'s half (the digits from `w₁` on). -/
noncomputable def half0 (c : (Fin 23 → Bool) → K) (s : E) : E :=
  digitsEval (fun b => ofK (c (Fin.cons false b))) (fun k : Fin 22 => sq^[(k : ℕ) + 1] s)

/-- Its first coordinate `1`'s half. -/
noncomputable def half1 (c : (Fin 23 → Bool) → K) (s : E) : E :=
  digitsEval (fun b => ofK (c (Fin.cons true b))) (fun k : Fin 22 => sq^[(k : ℕ) + 1] s)

theorem eval_split (c : (Fin 23 → Bool) → K) (s : E) :
    (Kc5.mapE (tablePoly c) : E[X]).eval s = half0 c s + s * half1 c s := by
  rw [eval_mapE_tablePoly, PcsBridge.Kc3.digitsEval_cons]
  rfl

theorem eval_split_one (c : (Fin 23 → Bool) → K) (s : E) :
    (Kc5.mapE (tablePoly c) : E[X]).eval (s + 1) = half0 c s + (s + 1) * half1 c s := by
  rw [eval_mapE_tablePoly, PcsBridge.Kc3.digitsEval_cons]
  simp only [Fin.val_succ, sq_iterate_succ_add_one, Fin.val_zero, Function.iterate_zero, id_eq]
  rfl

/-- A claim at `claimPoint 1 22 s`. -/
theorem mle_claimPoint_one (c : (Fin 22 → Bool) → E) (s : E) (hs : ∀ k < 23, 1 + sq^[k] s ≠ 0) :
    mle c (claimPoint 1 22 s) = digitsEval c (fun k : Fin 22 => sq^[(k : ℕ) + 1] s) / claimScale 1 22 s :=
  mle_eq_digitsEval_div c (fun k : Fin 22 => sq^[(k : ℕ) + 1] s) (fun k => hs _ (by omega))

/-! ## The witness claim -/

/-- `W`'s values at `s`, `s + 1` by the halves. -/
theorem trueVals_readW5 (q : Column 26) (s : E) :
    Kc5.trueVals (readW5 q).1 s = ![half0 (uTab q) s + s * half1 (uTab q) s,
      half0 (uTab q) s + (s + 1) * half1 (uTab q) s, half0 (vTab q) s + s * half1 (vTab q) s,
      half0 (vTab q) s + (s + 1) * half1 (vTab q) s] := by
  unfold Kc5.trueVals
  rw [readW5_u, readW5_v, eval_split, eval_split_one, eval_split, eval_split_one]

/-- The witness claim's reading, by the halves. -/
theorem wRead_split (c0 c23 s Au Bu Av Bv cs : E) :
    (1 + c23) * ((1 + c0) * (Au / cs) + c0 * (Bu / cs)) + c23 * ((1 + c0) * (Av / cs) + c0 * (Bv / cs)) =
      Kc5.wRead c0 c23 s ![Au + s * Bu, Au + (s + 1) * Bu, Av + s * Bv, Av + (s + 1) * Bv] / cs := by
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  have hu1 : Au + s * Bu + (Au + (s + 1) * Bu) = Bu := by linear_combination (Au + s * Bu) * two
  have hv1 : Av + s * Bv + (Av + (s + 1) * Bv) = Bv := by linear_combination (Av + s * Bv) * two
  have hu0 : Au + s * Bu + s * Bu = Au := by linear_combination (s * Bu) * two
  have hv0 : Av + s * Bv + s * Bv = Av := by linear_combination (s * Bv) * two
  unfold Kc5.wRead Kc5.rankOne Kc5.partials
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hu1, hv1, hu0, hv0]
  ring

/-- **`W`'s claim** at `embedPoint (c₀, p₁ … p₂₂, c₂₃)`: `wRead` of `W`'s true values over `claimScale 1 22 s`. -/
theorem colEval_witness (q : Column 26) (c0 c23 s : E) (hs : ∀ k < 23, 1 + sq^[k] s ≠ 0) :
    WhirBridge.Pcs.colEval q (MaskHA.embedPoint ([c0] ++ ((coords5 s 23).drop 1).take 22 ++ [c23])) =
      Kc5.wRead c0 c23 s (Kc5.trueVals (readW5 q).1 s) / claimScale 1 22 s := by
  have hL : ([c0] ++ ((coords5 s 23).drop 1).take 22 ++ [c23]).length = 24 := by simp [length_coords5]
  have hE : (MaskHA.embedPoint ([c0] ++ ((coords5 s 23).drop 1).take 22 ++ [c23])).length = 26 := by
    simp only [MaskHA.embedPoint, MaskHA.inLane, hL, PcsQuotient.laneFold]
    simp [length_coords5]
  rw [colEval_eq _ _ hE, embedPoint_fun _ hL, witnessPoint_fun, mle_insertNth_one, mle_insertNth_zero, mle_snoc,
    mle_cons, mle_cons, mle_claimPoint_one _ s hs, mle_claimPoint_one _ s hs, mle_claimPoint_one _ s hs,
    mle_claimPoint_one _ s hs, trueVals_readW5, ← wRead_split]
  simp only [half0, half1, uTab, vTab, wData]

/-! ## The wiring claim -/

/-- **The index's claim** at `(p₀ … p₂₂, r)`: `(1 + r) σ_u(s) + r σ_v(s)` over `claimScale 0 23 s`. -/
theorem colEval_wiring (r s : E) (hs : ∀ k < 23, 1 + sq^[k] s ≠ 0) :
    WhirBridge.Pcs.colEval wiringCol5 (coords5 s 23 ++ [r]) =
      ((1 + r) * (Kc5.mapE (tablePoly suTab) : E[X]).eval s + r * (Kc5.mapE (tablePoly svTab) : E[X]).eval s) /
        claimScale 0 23 s := by
  have ht : ∀ k : Fin 23, 1 + sq^[(k : ℕ)] s ≠ 0 := fun k => hs k k.isLt
  rw [colEval_eq _ _ (by simp [length_coords5]), getD_snoc _ (length_coords5 s) r, coords5_getD, mle_snoc,
    mle_claimPoint_zero _ s ht, mle_claimPoint_zero _ s ht]
  simp only [suTab, svTab, Kc5.mapE, Compose.map_tablePoly]
  ring

/-! ## The copy claim -/

theorem one_add_e0 : 1 + limbCoordinates.1.1 = (1 + ey * ey)⁻¹ := by
  have h : (1 : E) + ey * ey ≠ 0 := by rw [← pow_two]; exact PcsBridge.Kc3.one_add_ey_sq_ne_zero
  simp only [limbCoordinates]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ h, mul_one, add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem one_add_e1 : 1 + limbCoordinates.1.2 = (1 + ey)⁻¹ := by
  have h : (1 : E) + ey ≠ 0 := PcsBridge.Kc3.one_add_ey_ne_zero
  simp only [limbCoordinates]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ h, mul_one, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **`T`'s claim** at `MaskKer.point (p, ε₀, ε₁, ζ', κ)`: the digits and kinds of the four slot-weighted polynomials
at `s`, scaled by `((1 + Y)(1 + Y²))⁻¹` over `claimScale 0 23 s`. -/
theorem colEval_copy (q : Column 28) (s ζ' κ : E) (hs : ∀ k < 23, 1 + sq^[k] s ≠ 0) :
    WhirBridge.Pcs.colEval q (MaskKer.point 24 (coords5 s 23) limbCoordinates.1.1 limbCoordinates.1.2 ζ' κ) =
      ((1 + κ) * ((1 + ζ') * (limbPoly5 q false false).eval s + ζ' * (limbPoly5 q true false).eval s) +
        κ * ((1 + ζ') * (limbPoly5 q false true).eval s + ζ' * (limbPoly5 q true true).eval s)) *
        limbCoordinates.2 / claimScale 0 23 s := by
  have ht : ∀ k : Fin 23, 1 + sq^[(k : ℕ)] s ≠ 0 := fun k => hs k k.isLt
  have hlen : (MaskKer.point 24 (coords5 s 23) limbCoordinates.1.1 limbCoordinates.1.2 ζ' κ).length = 28 := by
    simp [MaskKer.point, MaskKer.kernelBits, length_coords5]
  rw [colEval_eq _ _ hlen, copyPoint_fun _ (length_coords5 s), coords5_getD, mle_snoc, mle_snoc, mle_snoc]
  simp only [mle_insertNth, add_zero, zero_mul, mle_claimPoint_zero _ s ht, one_add_e0, one_add_e1]
  simp only [limbPoly5, tSub, Kc5.mapE, Compose.map_tablePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, limbCoordinates,
    div_eq_mul_inv, mul_inv]
  ring

end PcsBridge5
