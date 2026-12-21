-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q): the verifier's scalars (`formal/Statement5`'s `Reduction.lean`) are the
-- deployed instance's polynomials (`formal/Kc5`'s `Protocol.lean`), after `E2ECompleteness`'s `PcsHBasis.lean` and
-- `PcsHCoset.lean` (today's `rowPolyAt_beta`, `zPinsOf_ofK`, `pinTerm_ofK`) and `PcsBridge`'s `pinned_eq`.
import Completeness5.Iface
import Completeness5.ScalarsTau
import E2ECompleteness.PcsHValues
import E2ECompleteness.PcsHCoset

/-!
# The verifier's scalars are `P5`'s polynomials (`ScalarIface`)

On the deployed instance `P5` (`T' = span(β₀ … β₂₂)`, `R' = span(β₁ … β₂₂)`, the pins at `B(2k + 1)`, `γ = β₂₃`, the copy slot's shifted offset `γ + 1`):

* `digit_prod`: `w_k = Π_{i < 2^k} (X + B(i))` (`k ≤ 24`): monic of degree `2^k`, it vanishes on the span of
  `β₀ … β_{k−1}` (a Cantor basis); so `w₂₃(s) = Z'(s)` (**`wAt5_vT'`**);
* `rows_prod`: `Σ_{k ≤ 22} τ_k w_k = Π_{r < 2^22} (X + B(2r))`, `τ = rowsVanishing5 23` (its words and the system
  it solves by kernel evaluation, `ScalarsTau.lean`); so `rowsNextAt5 s 23 = Z_{R'}(s + 1)` (**`rowsNext_vRows1`**);
* **`pinned_cofPins`**: `Z'(s) · pinnedAt5 = (Z'/Z_{P'})(s) (x + v(s))`, `v` the pins' Lagrange interpolant;
* **`scalarIface`**: `ScalarIface`.
-/

set_option autoImplicit false

open Finset Polynomial
open LeanVM.Parameters PcsQuotient PcsQuotient.Domain QuotientSecurity

attribute [local irreducible] PcsQuotient.membershipBuilder Kc3Circuit.membershipBuild PcsQuotient.membership
  PcsQuotient5.membership5 PcsQuotient5.circuitV5c

namespace PcsQuotient5.C5.Scalars

open E2ECompleteness.Pcs.H (BE ofK_sum ofK_prod)

theorem oK_zero : (ofK (0 : K) : E) = 0 := map_zero (algebraMap K E)
theorem oK_one : (ofK (1 : K) : E) = 1 := map_one (algebraMap K E)
theorem oK_add (a b : K) : (ofK (a + b) : E) = ofK a + ofK b := map_add (algebraMap K E) a b
theorem oK_mul (a b : K) : (ofK (a * b) : E) = ofK a * ofK b := map_mul (algebraMap K E) a b
theorem oK_inv (a : K) : (ofK a⁻¹ : E) = (ofK a)⁻¹ := map_inv₀ (algebraMap K E) a
theorem oK_eq (a : K) : (ofK a : E) = algebraMap K E a := rfl

/-- Pin `k`'s point `B(2k + 1)`, in `E`. -/
local notation "pE" k:max => (ofK (point (2 * ((k : ℕ)) + 1)) : E)

/-! ## Digits and points -/

theorem wAt5_eq (s : E) {k : ℕ} (hk : k ≤ 23) : wAt5 s 23 k = sq^[k] s := by
  unfold wAt5
  rw [E2ECompleteness.Pcs.H.digitsOf_eq', PcsBridge.Kc3.getD_map_range _ (by omega)]

theorem sq_ofK_beta (k : ℕ) {t : ℕ} (ht : t < 28) :
    sq^[k] (ofK (betaAt t) : E) = if k ≤ t then ofK (betaAt (t - k)) else 0 :=
  BE.iterate k t ht

/-- `B(i)` as a sum of basis vectors, in `E`. -/
theorem ofK_point_sum {m i : ℕ} (hm : m ≤ 28) (hi : i < 2 ^ m) :
    (ofK (point i) : E) = ∑ t ∈ range m, if i.testBit t then ofK (betaAt t) else 0 := by
  rw [E2ECompleteness.Pcs.H.point_eq_sum hm hi, ofK_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

/-- `w_k` vanishes on `span(β₀ … β_{k−1})`. -/
theorem sq_point_eq_zero {k i : ℕ} (hk : k ≤ 28) (hi : i < 2 ^ k) : sq^[k] (ofK (point i) : E) = 0 := by
  rw [ofK_point_sum hk hi, sq_iterate_sum]
  refine Finset.sum_eq_zero fun t ht => ?_
  have ht' := mem_range.mp ht
  split_ifs
  · rw [sq_ofK_beta k (by omega), ite_eq_right (by omega)]
  · exact sq_iterate_zero k

theorem ofK_point_inj {i j : ℕ} (hi : i < 2 ^ 24) (hj : j < 2 ^ 24) (h : (ofK (point i) : E) = ofK (point j)) :
    i = j :=
  Kc5Circuit.point_injOn hi hj (Kc5Deployed.ofK_injective h)

/-- A monic polynomial of degree `|S|` vanishing on `S` is `Π_{x ∈ S} (X − x)`. -/
theorem eq_prod_of_vanish (p : E[X]) (S : Finset E) (hm : p.Monic) (hd : p.natDegree = S.card)
    (hv : ∀ x ∈ S, p.eval x = 0) : p = ∏ x ∈ S, (X - C x) := by
  have hqm : (∏ x ∈ S, (X - C x)).Monic := monic_prod_of_monic _ _ fun x _ => monic_X_sub_C x
  have hqd : (∏ x ∈ S, (X - C x)).natDegree = S.card := by
    rw [natDegree_prod_of_monic _ _ fun x _ => monic_X_sub_C x]
    simp
  refine eq_of_degree_sub_lt_of_eval_finset_eq S ?_ fun x hx => ?_
  · have hp : p.degree = (S.card : WithBot ℕ) := by rw [degree_eq_natDegree hm.ne_zero, hd]
    have hq : (∏ x ∈ S, (X - C x)).degree = (S.card : WithBot ℕ) := by rw [degree_eq_natDegree hqm.ne_zero, hqd]
    rw [← hp]
    exact degree_sub_lt_left (hp.trans hq.symm) hm.ne_zero (by rw [hm.leadingCoeff, hqm.leadingCoeff])
  · rw [hv x hx, Polynomial.eval_prod, prod_eq_zero hx (by simp)]

/-- **`w_k = Π_{i < 2^k} (X − B(i))`**, at a point. -/
theorem digit_prod {k : ℕ} (hk : k ≤ 24) (t : E) :
    ∏ i ∈ range (2 ^ k), (t - ofK (point i)) = sq^[k] t := by
  have hinj : Set.InjOn (fun i : ℕ => (ofK (point i) : E)) (range (2 ^ k) : Set ℕ) := fun i hi j hj h => by
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have h24 : 2 ^ k ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) hk
    exact ofK_point_inj (by omega) (by omega) h
  have hP := eq_prod_of_vanish (digitPoly k : E[X]) ((range (2 ^ k)).image fun i => (ofK (point i) : E))
    (E2ECompleteness.Pcs.Novel.digit_monic k)
    (by rw [E2ECompleteness.Pcs.Novel.digit_natDegree, card_image_of_injOn hinj, card_range])
    (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      rw [digitPoly_eval]
      exact sq_point_eq_zero (by omega) (mem_range.mp hi))
  have := congrArg (Polynomial.eval t) hP
  rw [digitPoly_eval, Polynomial.eval_prod, prod_image hinj] at this
  rw [this]
  exact Finset.prod_congr rfl fun i _ => by rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- `Z'(s) = w₂₃(s)`. -/
theorem wAt5_vT' (s : E) : wAt5 s 23 23 = (Kc5.mapE (Kc5.vT' P5)).eval s := by
  rw [wAt5_eq s le_rfl, ← digit_prod (k := 23) (by norm_num) s]
  unfold Kc5.vT' Kc5.mapE
  rw [Kc5Deployed.deployedParams5_T', Polynomial.map_prod, Polynomial.eval_prod]
  unfold Kc5Circuit.halfT
  rw [prod_image fun i hi j hj h => Kc5Circuit.point_injOn (by simp at hi; omega) (by simp at hj; omega) h]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Polynomial.map_sub, map_X, map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, oK_eq]

/-! ## The rows -/

/-- `τ_k` in `E`. -/
noncomputable def tauE (k : ℕ) : E := ofK ((rowsVanishing5 23).getD k 0)

theorem tauE_eq (k : ℕ) : tauE k = ofK (K.ofLane (Tau.rvWords.getD k 0)) := by
  rw [tauE, E2ECompleteness.Pcs.H.getD_of_words Tau.rowsVanishing5_lanes]

theorem tauE_22 : tauE 22 = 1 := by
  rw [tauE_eq]
  exact (congrArg ofK (show K.ofLane (Tau.rvWords.getD 22 0) = 1 from rfl)).trans oK_one

/-- `Z_{R'} = Σ_{k ≤ 22} τ_k w_k`. -/
noncomputable def zRows : E[X] := ∑ k ∈ range 23, C (tauE k) * digitPoly k

theorem zRows_eval (t : E) : zRows.eval t = ∑ k ∈ range 23, tauE k * sq^[k] t := by
  rw [zRows, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.eval_mul, Polynomial.eval_C, digitPoly_eval]

/-- `Σ_k τ_k w_k(β_t) = 0` for `1 ≤ t ≤ 22`. -/
theorem zRows_beta {t : ℕ} (ht1 : 1 ≤ t) (ht : t < 23) :
    ∑ k ∈ range 23, tauE k * sq^[k] (ofK (betaAt t) : E) = 0 := by
  have h := congrArg (ofK : K → E) (Tau.rv_system t ht ht1)
  rw [← E2ECompleteness.Pcs.H.sum_range_eq_list, ofK_sum, oK_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sq_ofK_beta k (by omega), tauE_eq, oK_mul, mul_comm]
  split_ifs
  · rw [E2ECompleteness.Pcs.H.betaAt_eq_betaF64 _ (by omega)]
  · simp

theorem zRows_vanish {r : ℕ} (hr : r < 2 ^ 22) : zRows.eval (ofK (point (2 * r))) = 0 := by
  rw [zRows_eval, ofK_point_sum (m := 23) (by norm_num) (by omega)]
  simp only [sq_iterate_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t ht => ?_
  have ht' := mem_range.mp ht
  by_cases hb : (2 * r).testBit t
  · have ht0 : t ≠ 0 := by
      rintro rfl
      simp [Nat.testBit_zero] at hb
    simp only [hb, ite_true]
    exact zRows_beta (by omega) ht'
  · simp [hb, sq_iterate_zero]

theorem natDegree_lower_le : (∑ k ∈ range 22, C (tauE k) * (digitPoly k : E[X])).natDegree ≤ 2 ^ 21 := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [E2ECompleteness.Pcs.Novel.digit_natDegree]
  exact Nat.pow_le_pow_right (by norm_num) (by simp at hk; omega)

theorem zRows_split : zRows = digitPoly 22 + ∑ k ∈ range 22, C (tauE k) * (digitPoly k : E[X]) := by
  rw [zRows, sum_range_succ, tauE_22, C_1, one_mul, add_comm]

theorem lower_degree_lt :
    (∑ k ∈ range 22, C (tauE k) * (digitPoly k : E[X])).degree < (digitPoly 22 : E[X]).degree := by
  rw [degree_eq_natDegree (E2ECompleteness.Pcs.Novel.digit_monic 22).ne_zero,
    E2ECompleteness.Pcs.Novel.digit_natDegree]
  refine lt_of_le_of_lt degree_le_natDegree ?_
  exact_mod_cast lt_of_le_of_lt natDegree_lower_le (by norm_num)

/-- **`Z_{R'} = Π_{r < 2^22} (X − B(2r))`**, at a point. -/
theorem rows_prod (t : E) : ∏ r ∈ range (2 ^ 22), (t - ofK (point (2 * r))) = zRows.eval t := by
  have hinj : Set.InjOn (fun r : ℕ => (ofK (point (2 * r)) : E)) (range (2 ^ 22) : Set ℕ) :=
    fun i hi j hj h => by
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      have := ofK_point_inj (i := 2 * i) (j := 2 * j) (by omega) (by omega) h
      omega
  have hm : zRows.Monic := by
    rw [zRows_split]
    exact (E2ECompleteness.Pcs.Novel.digit_monic 22).add_of_left lower_degree_lt
  have hP := eq_prod_of_vanish zRows ((range (2 ^ 22)).image fun r => (ofK (point (2 * r)) : E)) hm
    (by rw [zRows_split, natDegree_add_eq_left_of_degree_lt lower_degree_lt,
      E2ECompleteness.Pcs.Novel.digit_natDegree, card_image_of_injOn hinj, card_range])
    (fun x hx => by
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
      exact zRows_vanish (mem_range.mp hr))
  have := congrArg (Polynomial.eval t) hP
  rw [Polynomial.eval_prod, prod_image hinj] at this
  rw [this]
  exact Finset.prod_congr rfl fun i _ => by rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

theorem sq_iterate_one (k : ℕ) : sq^[k] (1 : E) = if k = 0 then 1 else 0 := by
  have h := BE.iterate k 0 (by norm_num)
  rw [BE.zero] at h
  rw [h]
  by_cases hk : k = 0
  · subst hk; simp [BE.zero]
  · rw [ite_eq_right (by omega), ite_eq_right hk]

theorem rowsNextAt5_eq (s : E) : rowsNextAt5 s 23 =
    (List.range 23).foldl (fun acc k ↦ acc + ofK ((rowsVanishing5 23).getD k 0) * wAt5 s 23 k)
      (ofK ((rowsVanishing5 23).getD 0 0)) := rfl

/-- **`rowsNextAt5 s 23 = Z_{R'+1}(s)`.** -/
theorem rowsNext_vRows1 (s : E) : rowsNextAt5 s 23 = (Kc5.mapE (Kc5.vRows1 P5)).eval s := by
  have hR : (Kc5.mapE (Kc5.vRows1 P5)).eval s = ∏ r ∈ range (2 ^ 22), ((s + 1) - ofK (point (2 * r))) := by
    unfold Kc5.vRows1 Kc5.mapE
    rw [Polynomial.map_prod, Polynomial.eval_prod]
    show ∏ r ∈ Kc5Deployed.R5, _ = _
    rw [Kc5Deployed.R5_eq_halfR]
    unfold Kc5Circuit.halfR
    rw [prod_image fun i hi j hj h => by
      have := Kc5Circuit.point_injOn (i := 2 * i) (j := 2 * j) (by simp at hi; omega) (by simp at hj; omega) h
      omega]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, map_add, map_one]
    simp only [CharTwo.sub_eq_add, oK_eq]
    ring
  rw [hR, rows_prod, zRows_eval]
  simp only [sq_iterate_add, mul_add, Finset.sum_add_distrib, sq_iterate_one, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (range 23) 0 tauE, ite_eq_left (by simp)]
  rw [rowsNextAt5_eq, PcsBridge.Kc3.foldl_add_range, add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk => ?_) (by rw [tauE])
  rw [wAt5_eq s (by simp at hk; omega), tauE]

/-! ## The pins -/

theorem pinPoints5_getD {k : ℕ} (hk : k < 11) : pinPoints5.getD k 0 = point (2 * k + 1) := by
  unfold pinPoints5
  rw [PcsBridge.Kc3.getD_map_range _ (by exact hk)]

theorem pinPos_eq (k : Fin 11) : Kc5.pinPos P5 k = point (2 * k.val + 1) := by
  rw [Kc5Circuit.point_two_mul_add_one]
  rfl

theorem pinPos_injective : Function.Injective (Kc5.pinPos P5) := fun a b h => by
  rw [pinPos_eq, pinPos_eq] at h
  have := Kc5Circuit.point_injOn (by have : a.val < 11 := a.isLt; omega) (by have : b.val < 11 := b.isLt; omega) h
  exact Fin.ext (by omega)

theorem ofK_pinWeights5 (k : Fin 11) :
    ofK (pinWeights5.getD k 0) = (∏ j ∈ univ.erase k, (pE k + pE j))⁻¹ := by
  unfold pinWeights5
  rw [PcsBridge.Kc3.getD_map_range _ (show k.val < publicRows from k.isLt), oK_inv]
  congr 1
  rw [show publicRows = 11 from rfl,
    PcsBridge.Kc3.foldl_congr_mem _
      (fun acc j => acc * (if j = k.val then 1 else pinPoints5.getD k 0 + pinPoints5.getD j 0)) _
      (fun j _ acc => by split_ifs <;> simp), PcsBridge.Kc3.foldl_mul_range, one_mul, ofK_prod,
    ← Fin.prod_univ_eq_prod_range, ← Finset.prod_erase _ (a := k) (by simp)]
  refine prod_congr rfl fun j hj => ?_
  have hjk : j ≠ k := Finset.ne_of_mem_erase hj
  rw [ite_eq_right (fun h => hjk (Fin.ext h)), oK_add, pinPoints5_getD k.isLt, pinPoints5_getD j.isLt]

theorem anchorValues_lt (w : List K) {k : ℕ} (hk : k < publicWords) : anchorValues w k = w.getD k 0 := by
  unfold anchorValues
  simp only [hk, ↓reduceIte]

theorem anchorValues_nil (w : List K) {k : ℕ} (hk : ¬ k < publicWords) : anchorValues [] k = anchorValues w k := by
  unfold anchorValues
  simp only [hk, ↓reduceIte]

/-- `pinnedAt5` as a sum over the pins. -/
theorem pinnedAt5_eq (stmt : Statement) (s x : E) :
    pinnedAt5 stmt s x = x * ∏ k : Fin 11, (s + pE k)⁻¹ +
      ∑ k : Fin 11, ofK (pinWeights5.getD k 0) * ofK (anchorValues stmt.words k) * (s + pE k)⁻¹ := by
  unfold pinnedAt5
  rw [show publicRows = 11 from rfl, PcsBridge.Kc3.foldl_mul_range, one_mul,
    PcsBridge.Kc3.foldl_congr_mem _
      (fun acc k => acc + ofK (pinWeights5.getD k 0) * ofK (anchorValues stmt.words k) *
        (s + ofK (pinPoints5.getD k 0))⁻¹) _ ?_,
    PcsBridge.Kc3.foldl_add_range, ← Fin.prod_univ_eq_prod_range (fun k => (s + ofK (pinPoints5.getD k 0))⁻¹),
    ← Fin.sum_univ_eq_sum_range]
  · refine congrArg₂ (· + ·) (congrArg (x * ·) (Finset.prod_congr rfl fun k _ => ?_))
      (Finset.sum_congr rfl fun k _ => ?_)
    · rw [pinPoints5_getD k.isLt]
    · rw [pinPoints5_getD k.isLt]
  · intro k _ acc
    by_cases hk : k < publicWords
    · simp only [hk, ↓reduceIte]
      rw [anchorValues_lt _ hk]
      ring
    · simp only [hk, ↓reduceIte]
      rw [anchorValues_nil stmt.words hk]
      generalize anchorValues stmt.words k = c
      split_ifs with h
      · rw [h, oK_zero]; ring
      · rw [oK_mul]

/-- The pins' Lagrange interpolant at `s`. -/
theorem pinPoly_eval (stmt : Statement) (s : E) :
    (Kc5.mapE (Kc5.pinPoly P5 (Kc5Deployed.stmtOf stmt))).eval s =
      ∑ k : Fin 11, ofK (anchorValues stmt.words k) * ((∏ j ∈ univ.erase k, (pE k + pE j))⁻¹ *
        ∏ j ∈ univ.erase k, (s + pE j)) := by
  unfold Kc5.pinPoly Kc5.mapE
  rw [Lagrange.interpolate_apply]
  simp only [Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine congrArg₂ (· * ·) rfl ?_
  unfold Lagrange.basis Lagrange.basisDivisor
  simp only [Polynomial.map_prod, Polynomial.map_mul, Polynomial.map_sub, map_C, map_X, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Finset.prod_mul_distrib,
    map_inv₀, map_sub, ← Finset.prod_inv_distrib]
  simp only [pinPos_eq, CharTwo.sub_eq_add, oK_eq]

/-- `Z'(s) = (Z'/Z_{P'})(s) · Π_k (s + p_k)`. -/
theorem vT'_split (s : E) :
    (Kc5.mapE (Kc5.vT' P5)).eval s = (Kc5.mapE (Kc5.cofPins P5)).eval s * ∏ k : Fin 11, (s + pE k) := by
  have hsub : Kc5.pinSet P5 ⊆ P5.T' := by
    intro y hy
    obtain ⟨k, -, rfl⟩ := mem_image.mp hy
    rw [Kc5Deployed.deployedParams5_T', pinPos_eq]
    exact mem_image.mpr ⟨2 * k.val + 1, mem_range.mpr (by have : k.val < 11 := k.isLt; omega), rfl⟩
  have hev : ∀ (S : Finset K), (Kc5.mapE (∏ y ∈ S, (X - C y))).eval s = ∏ y ∈ S, (s - ofK y) := fun S => by
    unfold Kc5.mapE
    rw [Polynomial.map_prod, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun y _ => ?_
    simp only [Polynomial.map_sub, map_X, map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, oK_eq]
  unfold Kc5.vT' Kc5.cofPins
  rw [hev, hev, ← Finset.prod_sdiff hsub]
  refine congrArg (_ * ·) ?_
  unfold Kc5.pinSet
  rw [prod_image fun a _ b _ h => pinPos_injective h]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [pinPos_eq, CharTwo.sub_eq_add, oK_eq]

set_option maxRecDepth 20000 in
/-- **`Z'(s) · pinnedAt5 = (Z'/Z_{P'})(s) (x + v(s))`**, `s` off the pins' points. -/
theorem pinned_cofPins (stmt : Statement) (s x : E) (hs : ∀ p ∈ pinPoints5, s + ofK p ≠ 0) :
    wAt5 s 23 23 * pinnedAt5 stmt s x =
      (Kc5.mapE (Kc5.cofPins P5)).eval s * (x + (Kc5.mapE (Kc5.pinPoly P5 (Kc5Deployed.stmtOf stmt))).eval s) := by
  have hk : ∀ k : Fin 11, s + pE k ≠ 0 := fun k =>
    hs (point (2 * k.val + 1)) (List.mem_map.mpr ⟨k.val, List.mem_range.mpr (by show k.val < 11; exact k.isLt), rfl⟩)
  have hQ : (∏ k : Fin 11, (s + pE k)) * ∏ k : Fin 11, (s + pE k)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ => ?_
    exact mul_inv_cancel₀ (hk k)
  rw [wAt5_vT', vT'_split]
  rw [pinnedAt5_eq]
  rw [pinPoly_eval]
  rw [mul_assoc]
  refine congrArg (HMul.hMul (Polynomial.eval s (Kc5.mapE (Kc5.cofPins P5)))) ?_
  rw [mul_add, mul_left_comm, hQ, mul_one, Finset.mul_sum]
  refine congrArg (HAdd.hAdd x) (Finset.sum_congr rfl fun k _ => ?_)
  rw [ofK_pinWeights5, ← Finset.mul_prod_erase univ (fun j : Fin 11 => s + pE j) (mem_univ k)]
  linear_combination (ofK (anchorValues stmt.words k) * ((∏ j ∈ univ.erase k, (pE k + pE j))⁻¹ *
    ∏ j ∈ univ.erase k, (s + pE j))) * mul_inv_cancel₀ (hk k)

/-! ## `ScalarIface` -/

theorem gamma_eq : gamma5 23 = algebraMap K E (P5.γ + 1) := by
  have h : point (2 ^ 23) = P5.γ := by
    rw [show (2 : ℕ) ^ 23 = 0 + 2 ^ 23 from rfl, Kc5Circuit.point_add_top (by norm_num),
      E2ECompleteness.Pcs.H.point_zero, zero_add]
    rfl
  show (ofK (point (2 ^ 23) + 1) : E) = _
  rw [h]
  rfl

end PcsQuotient5.C5.Scalars

namespace PcsQuotient5.C5

open Scalars in
/-- **The verifier's scalars are `P5`'s polynomials.** -/
theorem scalarIface : ScalarIface :=
  ⟨fun stmt s x hs => pinned_cofPins stmt s x hs, rowsNext_vRows1, wAt5_vT', gamma_eq⟩

end PcsQuotient5.C5

/-- info: 'PcsQuotient5.C5.scalarIface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.C5.scalarIface
