-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q): the revealed values and the tables `W`, the index at the claims' points.
-- Uses leanerVM (https://github.com/Verified-zkEVM/leanerVM, branch `mumbai`, commit 6175f1a0, MIT OR Apache-2.0):
-- `mleK`, `multilinearEval_eq_sum`, `boolPoint`, `eqEval`.
import Completeness5.Iface
import E2ECompleteness.PcsHValues
import LeanVM.Prover.Mle
import LeanVM.Protocol.Whir.Complete.Tables

/-!
# The values, `W` and the index at the claims' points

The three interfaces of `Iface.lean` about the honest values and two of the tables (helpers in
`PcsQuotient5.C5.ReadW`):

* **`valsIface`** (`ValsIface`): `valuesAt5`'s values are `ũ(s), ũ(s + 1), ṽ(s), ṽ(s + 1)` and `σ_u(s), σ_v(s)`:
  `novK A` at `x` is its even half plus `x` its odd half at `w₁(x) … w₂₂(x)` (`novK_eval`), and
  `w_k(x + 1) = w_k(x)` for `k ≥ 1` in characteristic two (`halfE_shift`);
* **`readWIface`** (`ReadWIface`): at `embedPoint` the masks of `W` get weight zero (`tableEval_embed`), the
  last coordinate splits `ũ ++ ṽ` (`tableEval_append`), the first a column's even and odd words
  (`tableEval_cons`), and a column at the coordinates `p_k = w_k/(1 + w_k)` is `Π (1 + w_k)⁻¹` times its
  novel-basis evaluation (`colSum_novel`); `wRead5` reads `u₀ = X + s(X + C) = a`, `u₁ = X + C = b`;
* **`readIndexIface`** (`ReadIndexIface`): the index `σ_u ++ σ_v` at `coords5 s 23 ++ [r]` is
  `normAll5 · ((1 + r) σ_u(s) + r σ_v(s))`, the values as `honestVals` gives them.

The tables' sums are mumbai's `multilinearEval_eq_sum`; the deployed circuit is never evaluated (`hc5`'s
`cellVars = 24` read off `finish`'s fields).
-/

open Finset Polynomial
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir.Complete
open PcsQuotient PcsQuotient.Domain

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder

namespace PcsQuotient5.C5.ReadW

/-! ## Tables on the cube -/

theorem one_add_one_E : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1

/-- The equality kernel at a cube point, as a product. -/
theorem eqEval_boolPoint : ∀ (m j : ℕ) (P : List E), P.length = m →
    eqEval (boolPoint m j) P = ∏ k ∈ range m, (if j.testBit k then P.getD k 0 else 1 + P.getD k 0)
  | 0, j, P, h => by
    rw [List.length_eq_zero_iff.mp h]; simp
  | m + 1, j, c :: P, h => by
    rw [boolPoint_succ, eqEval_cons, eqEval_boolPoint m (j / 2) P (by simpa using h), prod_range_succ', mul_comm]
    congr 1
    · refine prod_congr rfl fun k _ ↦ ?_
      rw [Nat.testBit_succ]
      rfl
    · by_cases hb : j.testBit 0
      · simp [hb, one_add_one_E]
      · simp [hb]

/-- **`tableEval` as a sum** over the cube. -/
theorem tableEval_sum (A : Array K) (P : List E) (h : A.size = 2 ^ P.length) :
    tableEval A P = ∑ i ∈ range (2 ^ P.length), ofK (A.getD i 0) * eqEval (boolPoint P.length i) P := by
  rw [tableEval, LeanVM.Prover.mleK_eq, multilinearEval_eq_sum P.length _ _ (by simp [h]) rfl]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : i < 2 ^ P.length := mem_range.1 hi
  congr 1
  simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, hi', h]


/-- A column of a table at a point: `Σ_j A[first + step j] eq(j, P)`. -/
noncomputable def colSum (A : Array K) (first step : ℕ) (P : List E) : E :=
  ∑ j ∈ range (2 ^ P.length), ofK (A.getD (first + step * j) 0) * eqEval (boolPoint P.length j) P

theorem tableEval_eq_colSum (A : Array K) (P : List E) (h : A.size = 2 ^ P.length) :
    tableEval A P = colSum A 0 1 P := by
  rw [tableEval_sum A P h, colSum]
  simp

/-- **The first coordinate** splits a table into its even and odd words. -/
theorem tableEval_cons (A : Array K) (c : E) (P : List E) (h : A.size = 2 ^ (P.length + 1)) :
    tableEval A (c :: P) = (1 + c) * colSum A 0 2 P + c * colSum A 1 2 P := by
  rw [tableEval_sum A _ (by simpa using h), List.length_cons,
    show 2 ^ (P.length + 1) = 2 * 2 ^ P.length by ring, E2ECompleteness.Pcs.H.sum_range_two_mul, colSum, colSum,
    mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [boolPoint_two_mul, boolPoint_two_mul_add_one, eqEval_cons, eqEval_cons, add_zero, add_comm 1 (2 * j)]
  rw [show (1 : E) + 1 + c = c by rw [one_add_one_E, zero_add]]
  simp only [zero_add]
  ring

/-- **The last coordinate** splits a table into its halves. -/
theorem tableEval_append (U V : Array K) (P : List E) (c : E) (hU : U.size = 2 ^ P.length)
    (hV : V.size = 2 ^ P.length) :
    tableEval (U ++ V) (P ++ [c]) = (1 + c) * tableEval U P + c * tableEval V P := by
  rw [tableEval_sum _ _ (by simp [hU, hV, pow_succ]; ring), tableEval_sum U P hU, tableEval_sum V P hV]
  simp only [List.length_append, List.length_singleton]
  rw [show 2 ^ (P.length + 1) = 2 ^ P.length + 2 ^ P.length by ring, sum_range_add, mul_sum, mul_sum]
  have hb1 : eqEval (boolPoint 1 0) [c] = 1 + c := by
    rw [show boolPoint 1 0 = [(0 : E)] by simp [boolPoint], eqEval_cons]
    simp
  have hb2 : eqEval (boolPoint 1 1) [c] = c := by
    rw [show boolPoint 1 1 = [(1 : E)] by simp [boolPoint], eqEval_cons, one_add_one_E]
    simp
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    have hb : boolPoint (P.length + 1) i = boolPoint P.length i ++ boolPoint 1 0 := by
      simpa using boolPoint_add P.length 1 i 0 hi'
    have hg : (U ++ V).getD i 0 = U.getD i 0 := by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append_left (by omega : i < U.size)]
    rw [hb, eqEval_append _ _ _ _ (by simp [boolPoint]), hg, hb1]
    ring
  · refine sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    have hb : boolPoint (P.length + 1) (2 ^ P.length + i) = boolPoint P.length i ++ boolPoint 1 1 := by
      rw [show 2 ^ P.length + i = i + 2 ^ P.length * 1 by ring]
      exact boolPoint_add P.length 1 i 1 hi'
    have hg : (U ++ V).getD (2 ^ P.length + i) 0 = V.getD i 0 := by
      simp only [Array.getD_eq_getD_getElem?]
      rw [Array.getElem?_append_right (by omega), hU, Nat.add_sub_cancel_left]
    rw [hb, eqEval_append _ _ _ _ (by simp [boolPoint]), hg, hb2]
    ring

/-- A sum over `2^(n + k)` by the low `n` bits and the high `k`. -/
theorem sum_range_pow_add (F : ℕ → E) (n k : ℕ) :
    ∑ i ∈ range (2 ^ (n + k)), F i = ∑ z ∈ range (2 ^ k), ∑ y ∈ range (2 ^ n), F (y + 2 ^ n * z) := by
  rw [pow_add]
  generalize 2 ^ n = a
  generalize 2 ^ k = b
  induction b with
  | zero => simp
  | succ b ih =>
    rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]
    congr 1
    exact sum_congr rfl fun y _ ↦ by rw [add_comm]

theorem eqEval_two_10 (z : ℕ) (hz : z < 4) : eqEval (boolPoint 2 z) [1, 0] = if z = 1 then 1 else 0 := by
  rw [eqEval_boolPoint 2 z _ rfl]
  interval_cases z <;> simp [prod_range_succ, one_add_one_E] <;> decide

/-- **The masks are invisible** at `embedPoint`: `W` there reads its data. -/
theorem tableEval_embed (D : Array K) (mw : ℕ → K) (q : List E) (hD : D.size = 2 ^ 24) (hq : q.length = 24) :
    tableEval (MaskHA.embed D mw) (MaskHA.embedPoint q) = tableEval D q := by
  have hP : MaskHA.embedPoint q = q.take 19 ++ ([1, 0] ++ q.drop 19) := by
    simp [MaskHA.embedPoint, MaskHA.inLane, PcsQuotient.laneFold, hq]
  have hsz : (MaskHA.embed D mw).size = 2 ^ 26 := by simp [MaskHA.embed, hD]
  have hlen : (MaskHA.embedPoint q).length = 26 := by simp [hP, hq]
  have hdata : ∀ y z1, y < 2 ^ 19 → z1 < 2 ^ 5 →
      (MaskHA.embed D mw).getD (y + 2 ^ 19 * (1 + 2 ^ 2 * z1)) 0 = D.getD (y + 2 ^ 19 * z1) 0 := by
    intro y z1 hy hz
    rw [MaskHA.embed_getD D mw _ (by rw [hD]; omega)]
    have hl : Nat.log2 D.size + 2 = 26 := by rw [hD, Nat.log2_two_pow]
    rw [hl]
    have h1 : MaskHA.isData 26 (y + 2 ^ 19 * (1 + 2 ^ 2 * z1)) = true := by
      simp only [MaskHA.isData, MaskHA.inLane, PcsQuotient.laneFold]
      norm_num
      omega
    simp only [h1, ↓reduceIte]
    congr 1
    simp only [MaskHA.dataOf, MaskHA.inLane, PcsQuotient.laneFold]
    norm_num
    omega
  rw [tableEval_sum _ _ (by rw [hsz, hlen]), tableEval_sum D q (by rw [hD, hq]), hlen, hq]
  rw [show (26 : ℕ) = 19 + (2 + 5) from rfl, show (24 : ℕ) = 19 + 5 from rfl, sum_range_pow_add _ 19 (2 + 5),
    sum_range_pow_add _ 19 5, sum_range_pow_add _ 2 5]
  have hq' : q = q.take 19 ++ q.drop 19 := (List.take_append_drop 19 q).symm
  refine sum_congr rfl fun z1 hz1 ↦ ?_
  have hz1' := mem_range.1 hz1
  rw [sum_eq_single_of_mem 1 (by simp)]
  · refine sum_congr rfl fun y hy ↦ ?_
    have hy' := mem_range.1 hy
    rw [hdata y z1 hy' hz1', boolPoint_add 19 (2 + 5) y _ hy', boolPoint_add 2 5 1 z1 (by norm_num),
      boolPoint_add 19 5 y z1 hy', hP, eqEval_append _ _ _ _ (by simp [boolPoint, hq]),
      eqEval_append _ _ _ _ (by simp [boolPoint]), eqEval_two_10 1 (by norm_num)]
    conv_rhs => rw [hq', eqEval_append _ _ _ _ (by simp [boolPoint, hq])]
    simp only [↓reduceIte, one_mul]
  · intro z0 hz0 hne
    refine sum_eq_zero fun y hy ↦ ?_
    have hy' := mem_range.1 hy
    rw [boolPoint_add 19 (2 + 5) y _ hy', boolPoint_add 2 5 z0 z1 (mem_range.1 hz0), hP,
      eqEval_append _ _ _ _ (by simp [boolPoint, hq]), eqEval_append _ _ _ _ (by simp [boolPoint]),
      eqEval_two_10 z0 (mem_range.1 hz0)]
    simp [hne]

/-- **A column at the coordinates `d/(1 + d)`** is the novel-basis evaluation at the digits `d`, scaled. -/
theorem colSum_novel (A : Array K) (first step : ℕ) (P ds : List E) (hP : P.length = ds.length)
    (hPd : ∀ k < ds.length, P.getD k 0 = ds.getD k 0 * (1 + ds.getD k 0)⁻¹)
    (hd : ∀ k < ds.length, 1 + ds.getD k 0 ≠ 0) :
    colSum A first step P = (∏ k ∈ range ds.length, (1 + ds.getD k 0)⁻¹) * novelEval A first step ds := by
  rw [colSum, E2ECompleteness.Pcs.H.novelEval_eq_sum, mul_sum, hP]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [eqEval_boolPoint _ j P hP]
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have e : ∏ k ∈ range ds.length, (if j.testBit k then P.getD k 0 else 1 + P.getD k 0) =
      ∏ k ∈ range ds.length, ((1 + ds.getD k 0)⁻¹ * (if j.testBit k then ds.getD k 0 else 1)) := by
    refine prod_congr rfl fun k hk ↦ ?_
    have hk' := mem_range.1 hk
    rw [hPd k hk']
    have e1 := mul_inv_cancel₀ (hd k hk')
    split_ifs
    · ring
    · linear_combination (-1 : E) * e1 + (ds.getD k 0 * (1 + ds.getD k 0)⁻¹) * h2
  rw [e, prod_mul_distrib]
  ring

/-! ## The scales -/

theorem foldl_mul_range' (f : ℕ → E) : ∀ (n a : ℕ) (init : E),
    (List.range' a n).foldl (fun acc k ↦ acc * f k) init = init * ∏ i ∈ range n, f (a + i)
  | 0, a, init => by simp
  | n + 1, a, init => by
    rw [List.range'_succ, List.foldl_cons, foldl_mul_range' f n (a + 1), prod_range_succ']
    rw [show (∏ i ∈ range n, f (a + 1 + i)) = ∏ k ∈ range n, f (a + (k + 1)) from
      prod_congr rfl fun i _ ↦ by rw [add_assoc, add_comm 1 i], add_zero]
    ring

theorem normRest5_eq (s : E) :
    normRest5 s 23 = ∏ k ∈ range 22, (1 + wAt5 s 23 (k + 1))⁻¹ := by
  have h := foldl_mul_range' (fun k ↦ (1 + wAt5 s 23 k)⁻¹) 21 2 ((1 + wAt5 s 23 1)⁻¹)
  have e : ∏ i ∈ range 21, (fun k ↦ (1 + wAt5 s 23 k)⁻¹) (2 + i) = ∏ i ∈ range 21, (1 + wAt5 s 23 (i + 1 + 1))⁻¹ :=
    prod_congr rfl fun i _ ↦ by simp only [show 2 + i = i + 1 + 1 by ring]
  rw [e] at h
  rw [prod_range_succ' _ 21, zero_add, mul_comm]
  exact h

theorem normAll5_eq (s : E) :
    normAll5 s 23 = ∏ k ∈ range 23, (1 + wAt5 s 23 k)⁻¹ := by
  rw [normAll5, normRest5_eq, prod_range_succ' _ 22]


/-! ## The deployed sizes and digits -/

theorem hc5_cellVars : hc5.cellVars = 24 := by
  unfold HalfCircuit.cellVars HalfCircuit.logRows hc5 HalfCircuit.of membership finish
  rfl

theorem stage_size {M : Type} [Scalable M] (fw : Bool) (od : List K) (k : ℕ) (a : Array M) :
    (stage fw od k a).size = a.size := by
  simp [stage]

theorem coefficients_size {M : Type} [Scalable M] (m : ℕ) (o : K) (v : Array M) :
    (coefficients m o v).size = v.size := by
  unfold coefficients
  generalize List.range m = l
  induction l generalizing v with
  | nil => rfl
  | cons k l ih => rw [List.foldl_cons, ih, stage_size]

theorem uC_size (w : Secret) (coins : V5zCore.Coins5) : (honestUV w coins).1.size = 2 ^ 23 := by
  simp only [honestUV, columnCoeffs, coefficients_size, Array.size_ofFn, hc5_cellVars]

theorem vC_size (w : Secret) (coins : V5zCore.Coins5) : (honestUV w coins).2.size = 2 ^ 23 := by
  simp only [honestUV, columnCoeffs, coefficients_size, Array.size_ofFn, hc5_cellVars]

theorem su_size : hc5.sigmaCoeffs.1.size = 2 ^ 23 := by
  simp only [HalfCircuit.sigmaCoeffs, HalfCircuit.sigmaVals, coefficients_size, Array.size_ofFn, hc5_cellVars]
  norm_num

theorem sv_size : hc5.sigmaCoeffs.2.size = 2 ^ 23 := by
  simp only [HalfCircuit.sigmaCoeffs, HalfCircuit.sigmaVals, coefficients_size, Array.size_ofFn, hc5_cellVars]
  norm_num

theorem digits_length (s : E) : (digitsOf s 23).length = 24 := by
  rw [E2ECompleteness.Pcs.H.digitsOf_eq']
  simp

theorem digits_getD (s : E) (k : ℕ) (hk : k < 24) : (digitsOf s 23).getD k 0 = QuotientSecurity.sq^[k] s := by
  rw [E2ECompleteness.Pcs.H.digitsOf_eq', List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

theorem take_getD (L : List E) (k : ℕ) (hk : k < 23) : (L.take 23).getD k 0 = L.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
    ite_eq_left_of_eq_true _ _ (eq_true hk)]

theorem take_drop_getD (L : List E) (k : ℕ) (hk : k < 22) : ((L.take 23).drop 1).getD k 0 = L.getD (k + 1) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take,
    ite_eq_left_of_eq_true _ _ (eq_true (by omega)), add_comm]

theorem drop_take_getD (L : List E) (k : ℕ) (hk : k < 22) : ((L.drop 1).take 22).getD k 0 = L.getD (k + 1) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
    ite_eq_left_of_eq_true _ _ (eq_true hk), List.getElem?_drop, add_comm]

theorem coords5_getD (s : E) (k : ℕ) (hk : k < 23) :
    (coords5 s 23).getD k 0 = wAt5 s 23 k * (1 + wAt5 s 23 k)⁻¹ := by
  simp [coords5, List.getD_eq_getElem?_getD, hk]

theorem coords5_length (s : E) : (coords5 s 23).length = 23 := by simp [coords5]

/-! ## The index at the wiring claim's point -/

theorem valuesAt5_snd1 (c : HalfCircuit) (uC vC : Array K) (s : E) :
    (valuesAt5 c uC vC s).2.1 = novelEval c.sigmaCoeffs.1 0 1 ((digitsOf s (c.cellVars - 1)).take (c.cellVars - 1)) :=
  rfl

theorem valuesAt5_snd2 (c : HalfCircuit) (uC vC : Array K) (s : E) :
    (valuesAt5 c uC vC s).2.2 = novelEval c.sigmaCoeffs.2 0 1 ((digitsOf s (c.cellVars - 1)).take (c.cellVars - 1)) :=
  rfl

theorem wiringTable5_eq (c : HalfCircuit) : c.wiringTable5 = c.sigmaCoeffs.1 ++ c.sigmaCoeffs.2 := rfl

theorem vals_snd1 (w : Secret) (coins : V5zCore.Coins5) (s : E) :
    (honestVals w coins s).2.1 = novelEval hc5.sigmaCoeffs.1 0 1 ((digitsOf s 23).take 23) := by
  rw [honestVals, valuesAt5_snd1, hc5_cellVars]

theorem vals_snd2 (w : Secret) (coins : V5zCore.Coins5) (s : E) :
    (honestVals w coins s).2.2 = novelEval hc5.sigmaCoeffs.2 0 1 ((digitsOf s 23).take 23) := by
  rw [honestVals, valuesAt5_snd2, hc5_cellVars]

/-- A table of `2^23` words at the coordinates of `s`. -/
theorem tableEval_coords (A : Array K) (hA : A.size = 2 ^ 23) (s : E) (hok : CoordsOK s) :
    tableEval A (coords5 s 23) = normAll5 s 23 * novelEval A 0 1 ((digitsOf s 23).take 23) := by
  have hds : ((digitsOf s 23).take 23).length = 23 := by simp [digits_length]
  rw [tableEval_eq_colSum A _ (by rw [hA, coords5_length]),
    colSum_novel A 0 1 (coords5 s 23) ((digitsOf s 23).take 23) (by rw [coords5_length, hds])
      (fun k hk ↦ by
        rw [hds] at hk
        rw [coords5_getD s k hk, take_getD _ k hk]
        rfl)
      (fun k hk ↦ by
        rw [hds] at hk
        rw [take_getD _ k hk]
        exact hok k hk),
    normAll5_eq, hds]
  have e : ∏ k ∈ range 23, (1 + ((digitsOf s 23).take 23).getD k 0)⁻¹ = ∏ k ∈ range 23, (1 + wAt5 s 23 k)⁻¹ :=
    prod_congr rfl fun k hk ↦ by rw [take_getD _ k (mem_range.1 hk)]; rfl
  rw [e]

/-- **The index at the wiring claim's point.** -/
theorem _root_.PcsQuotient5.C5.readIndexIface : ReadIndexIface := by
  intro w coins s r hok
  rw [wiringTable5_eq, tableEval_append _ _ _ _ (by rw [su_size, coords5_length]) (by rw [sv_size, coords5_length]),
    tableEval_coords _ su_size s hok, tableEval_coords _ sv_size s hok, vals_snd1, vals_snd2]
  ring


/-! ## `W` at the witness claim's point -/

/-- A column's even (`first = 0`) or odd (`first = 1`) half at the digits `w₁(s) … w₂₂(s)`, as `valuesAt5` takes
it. -/
noncomputable def half5 (A : Array K) (first : ℕ) (s : E) : E := novelEval A first 2 (((digitsOf s 23).take 23).drop 1)

theorem valuesAt5_fst (c : HalfCircuit) (uC vC : Array K) (s : E) :
    (valuesAt5 c uC vC s).1 =
      ![novelEval uC 0 2 (((digitsOf s (c.cellVars - 1)).take (c.cellVars - 1)).drop 1) +
          s * novelEval uC 1 2 (((digitsOf s (c.cellVars - 1)).take (c.cellVars - 1)).drop 1),
        novelEval uC 0 2 (((digitsOf s (c.cellVars - 1)).take (c.cellVars - 1)).drop 1) +
          (s + 1) * novelEval uC 1 2 (((digitsOf s (c.cellVars - 1)).take (c.cellVars - 1)).drop 1),
        novelEval vC 0 2 (((digitsOf s (c.cellVars - 1)).take (c.cellVars - 1)).drop 1) +
          s * novelEval vC 1 2 (((digitsOf s (c.cellVars - 1)).take (c.cellVars - 1)).drop 1),
        novelEval vC 0 2 (((digitsOf s (c.cellVars - 1)).take (c.cellVars - 1)).drop 1) +
          (s + 1) * novelEval vC 1 2 (((digitsOf s (c.cellVars - 1)).take (c.cellVars - 1)).drop 1)] :=
  rfl

theorem vals_fst (w : Secret) (coins : V5zCore.Coins5) (s : E) :
    (honestVals w coins s).1 =
      ![half5 (honestUV w coins).1 0 s + s * half5 (honestUV w coins).1 1 s,
        half5 (honestUV w coins).1 0 s + (s + 1) * half5 (honestUV w coins).1 1 s,
        half5 (honestUV w coins).2 0 s + s * half5 (honestUV w coins).2 1 s,
        half5 (honestUV w coins).2 0 s + (s + 1) * half5 (honestUV w coins).2 1 s] := by
  rw [honestVals, valuesAt5_fst, hc5_cellVars]
  rfl

/-- **`W` at the witness claim's point.** -/
theorem _root_.PcsQuotient5.C5.readWIface : ReadWIface := by
  intro w coins s c0 c23 hok
  have hu := uC_size w coins
  have hv := vC_size w coins
  have hds : (((digitsOf s 23).take 23).drop 1).length = 22 := by simp [digits_length]
  have hmid : (((coords5 s 23).drop 1).take 22).length = 22 := by simp [coords5_length]
  have hcol : ∀ (A : Array K) (first : ℕ),
      colSum A first 2 (((coords5 s 23).drop 1).take 22) = normRest5 s 23 * half5 A first s := by
    intro A first
    rw [colSum_novel A first 2 _ (((digitsOf s 23).take 23).drop 1) (by rw [hmid, hds])
      (fun k hk ↦ by
        rw [hds] at hk
        rw [drop_take_getD _ k hk, coords5_getD s (k + 1) (by omega), take_drop_getD _ k hk]
        rfl)
      (fun k hk ↦ by
        rw [hds] at hk
        rw [take_drop_getD _ k hk]
        exact hok (k + 1) (by omega)),
      normRest5_eq, hds, half5]
    have e : ∏ k ∈ range 22, (1 + (((digitsOf s 23).take 23).drop 1).getD k 0)⁻¹ =
        ∏ k ∈ range 22, (1 + wAt5 s 23 (k + 1))⁻¹ :=
      prod_congr rfl fun k hk ↦ by rw [take_drop_getD _ k (mem_range.1 hk)]; rfl
    rw [e]
  unfold honestW witnessTable5
  rw [tableEval_embed _ _ _ (by rw [Array.size_append, hu, hv]; norm_num) (by simp [coords5_length]),
    show [c0] ++ ((coords5 s 23).drop 1).take 22 ++ [c23] = (c0 :: ((coords5 s 23).drop 1).take 22) ++ [c23]
      from rfl,
    tableEval_append _ _ _ _ (by rw [hu, List.length_cons, hmid]) (by rw [hv, List.length_cons, hmid]),
    tableEval_cons _ _ _ (by rw [hu, hmid]), tableEval_cons _ _ _ (by rw [hv, hmid]), hcol, hcol, hcol, hcol, vals_fst]
  rw [wRead5, Fin.sum_univ_four]
  simp only [rankOne5, partials5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  generalize normRest5 s 23 = N
  generalize half5 (honestUV w coins).1 0 s = a
  generalize half5 (honestUV w coins).1 1 s = b
  generalize half5 (honestUV w coins).2 0 s = a'
  generalize half5 (honestUV w coins).2 1 s = b'
  linear_combination (-(N * ((1 + c23) * (1 + c0) * (s * b + s * a + s * s * b) + (1 + c23) * c0 * (a + s * b) +
    c23 * (1 + c0) * (s * b' + s * a' + s * s * b') + c23 * c0 * (a' + s * b')))) * h2

/-! ## The revealed values -/

theorem digitPoly_mapE (k : ℕ) :
    (QuotientSecurity.digitPoly k : K[X]).map (algebraMap K E) = QuotientSecurity.digitPoly k := by
  induction k with
  | zero => simp [QuotientSecurity.digitPoly]
  | succ k ih => simp [QuotientSecurity.digitPoly, ih]

/-- The novel-basis polynomial at level `s₀`, mapped to `E`, at `x`. -/
theorem mapE_nov_eval (s0 m : ℕ) (f : ℕ → K) (x : E) :
    ((E2ECompleteness.Pcs.Novel.nov s0 m f).map (algebraMap K E)).eval x =
      ∑ i ∈ range (2 ^ m), algebraMap K E (f i) *
        ∏ k ∈ range m, (if i.testBit k then QuotientSecurity.sq^[s0 + k] x else 1) := by
  unfold E2ECompleteness.Pcs.Novel.nov E2ECompleteness.Pcs.Novel.basisAt
  rw [Polynomial.eval_map, eval₂_finsetSum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [eval₂_mul, eval₂_C, eval₂_finsetProd]
  refine congrArg₂ (· * ·) rfl (prod_congr rfl fun k _ ↦ ?_)
  split_ifs
  · rw [← Polynomial.eval_map, digitPoly_mapE, QuotientSecurity.digitPoly_eval]
  · exact eval₂_one _ _

/-- A column's half at the digits `w₁(x) … w₂₂(x)`. -/
noncomputable def halfE (A : Array K) (first : ℕ) (x : E) : E :=
  ∑ i ∈ range (2 ^ 22), algebraMap K E (A.getD (first + 2 * i) 0) *
    ∏ k ∈ range 22, (if i.testBit k then QuotientSecurity.sq^[k + 1] x else 1)

/-- One digit off the product: `x` for the index's low bit, `w_{k+1}(x)` for bit `k + 1`. -/
theorem prod_split (x : E) (j : ℕ) (b : Bool) :
    ∏ k ∈ range 23, (if (2 * j + (if b then 1 else 0)).testBit k then QuotientSecurity.sq^[k] x else 1) =
      (if b then x else 1) * ∏ k ∈ range 22, (if j.testBit k then QuotientSecurity.sq^[k + 1] x else 1) := by
  rw [← E2ECompleteness.Pcs.H.prod_testBit_two_mul_add x (fun k ↦ QuotientSecurity.sq^[k + 1] x) j b 22]
  refine prod_congr rfl fun k _ ↦ ?_
  rcases k with _ | k
  · simp
  · simp

/-- **The even/odd split**: `ũ(x) = ũ_even(w₁(x) …) + x ũ_odd(w₁(x) …)`. -/
theorem novK_eval (A : Array K) (x : E) : (Kc5.mapE (novK A)).eval x = halfE A 0 x + x * halfE A 1 x := by
  rw [show Kc5.mapE (novK A) = (E2ECompleteness.Pcs.Novel.nov 0 23 fun j ↦ A.getD j 0).map (algebraMap K E)
    from rfl, mapE_nov_eval, show 2 ^ 23 = 2 * 2 ^ 22 by norm_num, E2ECompleteness.Pcs.H.sum_range_two_mul,
    halfE, halfE, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have e0 := prod_split x j false
  have e1 := prod_split x j true
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at e0 e1
  simp only [zero_add]
  rw [e0, e1, add_comm 1 (2 * j)]
  ring

theorem sq_add_one (x : E) : QuotientSecurity.sq (x + 1) = QuotientSecurity.sq x := by
  unfold QuotientSecurity.sq
  linear_combination (x + 1) * (CharTwo.two_eq_zero : (2 : E) = 0)

/-- `w_k(x + 1) = w_k(x)` for `k ≥ 1`. -/
theorem halfE_shift (A : Array K) (first : ℕ) (x : E) : halfE A first (x + 1) = halfE A first x := by
  unfold halfE
  refine sum_congr rfl fun i _ ↦ congrArg₂ (· * ·) rfl (prod_congr rfl fun k _ ↦ ?_)
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, sq_add_one]

theorem half5_eq (A : Array K) (first : ℕ) (s : E) : half5 A first s = halfE A first s := by
  have hds : (((digitsOf s 23).take 23).drop 1).length = 22 := by simp [digits_length]
  rw [half5, E2ECompleteness.Pcs.H.novelEval_eq_sum, hds, halfE]
  refine sum_congr rfl fun i _ ↦ congrArg₂ (· * ·) rfl (prod_congr rfl fun k hk ↦ ?_)
  rw [take_drop_getD _ k (mem_range.1 hk), digits_getD s (k + 1) (by have := mem_range.1 hk; omega)]

theorem sigma_eval (A : Array K) (s : E) :
    novelEval A 0 1 ((digitsOf s 23).take 23) = (Kc5.mapE (novK A)).eval s := by
  have hds : ((digitsOf s 23).take 23).length = 23 := by simp [digits_length]
  rw [E2ECompleteness.Pcs.H.novelEval_eq_sum, show Kc5.mapE (novK A) =
    (E2ECompleteness.Pcs.Novel.nov 0 23 fun j ↦ A.getD j 0).map (algebraMap K E) from rfl, mapE_nov_eval, hds]
  refine sum_congr rfl fun i _ ↦ congrArg₂ (· * ·) (by rw [zero_add, one_mul]; rfl) (prod_congr rfl fun k hk ↦ ?_)
  rw [take_getD _ k (mem_range.1 hk), digits_getD s k (by have := mem_range.1 hk; omega), zero_add]

theorem col_vals (A : Array K) (s : E) :
    (Kc5.mapE (novK A)).eval s = half5 A 0 s + s * half5 A 1 s ∧
      (Kc5.mapE (novK A)).eval (s + 1) = half5 A 0 s + (s + 1) * half5 A 1 s := by
  rw [novK_eval, novK_eval, halfE_shift, halfE_shift, half5_eq, half5_eq]
  exact ⟨rfl, rfl⟩

theorem wmsg_u (a b : K[X]) : (Kc5.WMsg.mk a b).u = a := rfl

theorem wmsg_v (a b : K[X]) : (Kc5.WMsg.mk a b).v = b := rfl

/-- **The revealed values** are the first message's and the index's at `s`. -/
theorem _root_.PcsQuotient5.C5.valsIface : ValsIface := by
  intro w coins s
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [vals_fst, Kc5.trueVals, gOf, wmsg_u, wmsg_v,
      (col_vals (honestUV w coins).1 s).1, (col_vals (honestUV w coins).1 s).2,
      (col_vals (honestUV w coins).2 s).1, (col_vals (honestUV w coins).2 s).2]
  · show (honestVals w coins s).2.1 = (Kc5.mapE sigmaU5).eval s
    rw [vals_snd1, sigma_eval]
    rfl
  · show (honestVals w coins s).2.2 = (Kc5.mapE sigmaV5).eval s
    rw [vals_snd2, sigma_eval]
    rfl

end PcsQuotient5.C5.ReadW

/-- info: 'PcsQuotient5.C5.valsIface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.C5.valsIface

/-- info: 'PcsQuotient5.C5.readWIface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.C5.readWIface

/-- info: 'PcsQuotient5.C5.readIndexIface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.C5.readIndexIface
