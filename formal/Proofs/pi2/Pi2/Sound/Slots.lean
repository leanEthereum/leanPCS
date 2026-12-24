module

public import Pi2.Sound.Table
public import Pi2.Piop.Setting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# `Q`'s claim through its slots

`Q`'s claim (`quotientPure`, `quotient_claim`) is at `u_l = 1 + 1/w_l + 1/w_(l+1)`, which is `w_l / (1 + w_l)`
(`quotientPoint_eq`), then two slot coordinates `z₀, z₁` and the extension's two `Y/(1 + Y)`, `Y²/(1 + Y²)`. So its
value is that of `SlotsValue` (`quotient_claim_slots`) at the four slots' polynomials `slotPoly A s`: slot `s`'s four
limbs' tables (`QuotientSecurity.tablePoly`, the novel basis' digit products) on `1, Y, Y², Y³`, each of degree below
`2^m` (`natDegree_slotPoly_lt`).
-/

@[expose] public section

namespace Pi2.Sound

open Finset Polynomial LeanVM.Parameters Spec.Pi2 Pi2.Piop

local notation "sq" => QuotientSecurity.sq

/-! ## `wInvs`, `u` -/

theorem foldl_headD_list (g : ℕ → E) : ∀ (n : ℕ) (y : E) (rest : List E),
    (List.range n).reverse.foldl (fun (acc : List E) l ↦ g l * acc.headD 0 :: acc) (y :: rest) =
      (List.range n).map (fun l ↦ (∏ j ∈ Ico l n, g j) * y) ++ (y :: rest)
  | 0, y, rest => by simp
  | n + 1, y, rest => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons]
    simp only [List.headD_cons]
    rw [foldl_headD_list g n (g n * y) (y :: rest), List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append]
    have h1 : (∏ j ∈ Ico n (n + 1), g j) * y = g n * y := by rw [Nat.Ico_succ_singleton, prod_singleton]
    rw [h1]
    refine congrArg (· ++ (g n * y :: y :: rest)) (List.map_congr_left fun l hl ↦ ?_)
    rw [prod_Ico_succ_top (by have := List.mem_range.mp hl; omega)]
    ring

theorem sq_iterate_succ (t : E) (j : ℕ) : sq^[j + 1] t = sq^[j] t * (1 + sq^[j] t) := by
  rw [Function.iterate_succ_apply']
  show sq^[j] t * sq^[j] t + sq^[j] t = _
  ring

/-- **The digits telescope**: `Π_(l ≤ j < k) (1 + w_j) · w_l = w_k`. -/
theorem prod_digits (t : E) (l : ℕ) : ∀ k, l ≤ k → (∏ j ∈ Ico l k, (1 + sq^[j] t)) * sq^[l] t = sq^[k] t := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [prod_Ico_succ_top hk, sq_iterate_succ, ← ih]; ring

theorem digits_ne_zero {t : E} {k : ℕ} (h : sq^[k] t ≠ 0) {j : ℕ} (hj : j ≤ k) : sq^[j] t ≠ 0 := by
  intro h0
  apply h
  rw [show k = (k - j) + j by omega, Function.iterate_add_apply, h0, QuotientSecurity.sq_iterate_zero]

theorem one_add_digits_ne_zero {t : E} {k : ℕ} (h : sq^[k] t ≠ 0) {j : ℕ} (hj : j < k) : 1 + sq^[j] t ≠ 0 := by
  intro h0
  apply digits_ne_zero h (show j + 1 ≤ k by omega)
  rw [sq_iterate_succ, h0, mul_zero]

/-- `1 + 1/w + 1/(w(1 + w)) = w / (1 + w)`. -/
theorem u_eq {w : E} (hw : w ≠ 0) (hw1 : 1 + w ≠ 0) : 1 + w⁻¹ + (w * (1 + w))⁻¹ = w / (1 + w) := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  field_simp
  linear_combination (w + 1) * h2

/-! ## The point -/

theorem padded_eq (L : List E) {v : ℕ} (h : L.length = v) : padded L v = L := by
  unfold padded; rw [h, Nat.sub_self, List.replicate_zero, List.append_nil]

/-- **`Q`'s point**: `w_l / (1 + w_l)`, then `z₀ = t w_m / Y₁`, `z₁ = t w_m² / Y₂`, `Y/(1 + Y)`, `Y²/(1 + Y²)`. -/
theorem quotientPoint_eq {t alpha sigmaT den cDen : E} {num1 : E → E → E → E → E} {m : ℕ} (hm : 12 ≤ m)
    (hall : quotientAll (digits t m) alpha t sigmaT den cDen ≠ 0) :
    (quotientPure (digits t m) alpha t sigmaT den cDen num1).1 =
      (List.range m).map (fun l ↦ sq^[l] t / (1 + sq^[l] t)) ++
        [t * sq^[m] t / ((alpha + t) * (alpha + sigmaT) + t * sq^[m] t),
          t * sq^[m] t * sq^[m] t / ((alpha + t) * (alpha + sigmaT) + t * sq^[m] t * sq^[m] t),
          yE / (1 + yE), yE * yE / (1 + yE * yE)] := by
  have hz : at! (digits t m) m = sq^[m] t := by rw [at!, digits_getD _ _ le_rfl]
  unfold quotientAll at hall
  unfold quotientPure
  simp only [digits_size, Nat.add_sub_cancel] at hall ⊢
  simp only [hz] at hall ⊢
  set z := sq^[m] t with hzdef
  set cH := (alpha + t) * (alpha + sigmaT)
  clear_value cH
  have hz0 : z ≠ 0 := by intro h; apply hall; rw [h]; ring
  have hy1 : cH + t * z ≠ 0 := by intro h; apply hall; rw [h]; ring
  have hy2 : cH + t * z * z ≠ 0 := by intro h; apply hall; rw [h]; ring
  have hden : den ≠ 0 := by intro h; apply hall; rw [h]; ring
  have hcd : cDen ≠ 0 := by intro h; apply hall; rw [h]; ring
  have hcH : cH ≠ 0 := by intro h; apply hall; rw [h]; ring
  have hy1' : cH + z * t ≠ 0 := by rw [show z * t = t * z by ring]; exact hy1
  have hy2' : cH + z ^ 2 * t ≠ 0 := by rw [show z ^ 2 * t = t * z * z by ring]; exact hy2
  have hinvZ : (z * (cH + t * z) * (cH + t * z * z) * den * cDen * cH)⁻¹ * cH * cDen * den * (cH + t * z * z) *
      (cH + t * z) = z⁻¹ := by field_simp
  have hinvY1 : (z * (cH + t * z) * (cH + t * z * z) * den * cDen * cH)⁻¹ * cH * cDen * den * (cH + t * z * z) * z =
      (cH + t * z)⁻¹ := by field_simp
  have hinvY2 : (z * (cH + t * z) * (cH + t * z * z) * den * cDen * cH)⁻¹ * cH * cDen * den *
      (z * (cH + t * z)) = (cH + t * z * z)⁻¹ := by field_simp
  simp only [hinvZ, hinvY1, hinvY2, extension, stackVars, show max (m + 4) minLogStack = m + 4 by
    unfold minLogStack; omega]
  have hw : ∀ l ≤ m, at! (digits t m) l = sq^[l] t := fun l hl ↦ by rw [at!, digits_getD _ _ hl]
  rw [foldl_headD_list, padded_eq _ (by simp)]
  have hinv : ∀ l ≤ m, ((List.range m).map (fun l ↦ (∏ j ∈ Ico l m, (1 + at! (digits t m) j)) * z⁻¹) ++
      [z⁻¹]).getD l 0 = (sq^[l] t)⁻¹ := by
    intro l hl
    have hl' := digits_ne_zero hz0 hl
    rcases Nat.lt_or_ge l m with h | h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
      simp only [List.getElem?_map, List.getElem?_range h, Option.map_some, Option.getD_some]
      rw [prod_congr rfl fun j hj ↦ by rw [hw j (by have := (mem_Ico.mp hj).2; omega)]]
      have hP : (∏ j ∈ Ico l m, (1 + sq^[j] t)) ≠ 0 := by
        intro h0; apply hz0; rw [hzdef, ← prod_digits t l m h.le, h0, zero_mul]
      rw [hzdef, ← prod_digits t l m h.le, mul_inv, ← mul_assoc, mul_inv_cancel₀ hP, one_mul]
    · obtain rfl : l = m := by omega
      simp [hzdef]
  congr 1
  · refine List.map_congr_left fun l hl ↦ ?_
    have hl' := List.mem_range.mp hl
    rw [hinv l hl'.le, hinv (l + 1) hl', sq_iterate_succ]
    exact u_eq (digits_ne_zero hz0 hl'.le) (one_add_digits_ne_zero hz0 hl')

/-! ## The slots -/

/-- **Slot `s`'s polynomial** of a table over `m + 4` variables: its limbs' tables (limb `e` at the top two bits) on
`1, Y, Y², Y³`. -/
noncomputable def slotPoly (m : ℕ) (A : ℕ → E) (s : ℕ) : E[X] :=
  ∑ e ∈ range 4, C (yE ^ e) *
    QuotientSecurity.tablePoly (fun b : Fin m → Bool ↦ A (LeanVM.Protocol.Whir.bitsToNat b + 2 ^ m * (s + 4 * e)))

/-- A slot's polynomial has degree below `2^m`. -/
theorem natDegree_slotPoly_lt (m : ℕ) (A : ℕ → E) (s : ℕ) : (slotPoly m A s).natDegree < 2 ^ m := by
  have hpos : 0 < 2 ^ m := by positivity
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun e _ ↦ (natDegree_C_mul_le _ _).trans
    (Nat.le_sub_one_of_lt (QuotientSecurity.natDegree_tablePoly_lt _))) (by omega)

/-- **A table over `m + s` variables**: the extension over the top `s` bits of the low tables' extensions. -/
theorem mleAt_add_sum (m s : ℕ) (A : ℕ → E) (x : ℕ → E) :
    mleAt (m + s) A x = mleAt s (fun h ↦ mleAt m (fun k ↦ A (k + 2 ^ m * h)) x) (fun l ↦ x (m + l)) := by
  rw [mleAt_split m A x s]
  unfold mleAt
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ ↦ sum_congr rfl fun k _ ↦ by ring

theorem mleAt_two (a : ℕ → E) (y : ℕ → E) :
    mleAt 2 a y = (1 + y 1) * ((1 + y 0) * a 0 + y 0 * a 1) + y 1 * ((1 + y 0) * a 2 + y 0 * a 3) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, mleAt_succ, mleAt_succ, mleAt_zero]
  simp only [pow_zero, pow_one, add_zero, Nat.reduceAdd]
  ring

/-- **The digits' product**: `∏_(k < m) (1 + sq^k(t)) = sq^m(t) / t`, where `sq^m(t) ≠ 0`. -/
theorem prod_one_add_digits {t : E} {m : ℕ} (hz0 : sq^[m] t ≠ 0) :
    ∏ k : Fin m, (1 + sq^[(k : ℕ)] t) = sq^[m] t / t := by
  have ht0 : t ≠ 0 := digits_ne_zero hz0 (Nat.zero_le m)
  rw [Fin.prod_univ_eq_prod_range (fun k ↦ 1 + sq^[k] t), eq_div_iff ht0]
  have := prod_digits t 0 m (Nat.zero_le m)
  simpa [Nat.Ico_zero_eq_range] using this

/-- `1 + Y² ≠ 0`. -/
theorem one_add_yE_sq_ne_zero : (1 : E) + yE ^ 2 ≠ 0 := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have : (1 : E) + yE ^ 2 = (1 + yE) ^ 2 := by linear_combination (-yE) * h2
  rw [this]
  exact pow_ne_zero 2 one_add_yE_ne_zero

/-- **Low table `h`** of a table over `m + 4` variables (its words `k + 2^m h`): its polynomial at `t` over
`sq^m(t) / t`. -/
noncomputable def lowAt (m : ℕ) (A : ℕ → E) (t : E) (h : ℕ) : E :=
  (QuotientSecurity.tablePoly (fun b : Fin m → Bool ↦ A (LeanVM.Protocol.Whir.bitsToNat b + 2 ^ m * h))).eval t /
    (sq^[m] t / t)

/-- **A slot's polynomial at `t`** is its four limbs' low tables on `1, Y, Y², Y³`, times `sq^m(t) / t`. -/
theorem slotPoly_eval {m : ℕ} (A : ℕ → E) {t : E} (hz0 : sq^[m] t ≠ 0) (ht0 : t ≠ 0) (s : ℕ) :
    (slotPoly m A s).eval t = (sq^[m] t / t) * (lowAt m A t s + yE * lowAt m A t (s + 4) +
      yE ^ 2 * lowAt m A t (s + 8) + yE ^ 3 * lowAt m A t (s + 12)) := by
  unfold slotPoly lowAt
  simp only [sum_range_succ, sum_range_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    zero_add, pow_zero, pow_one, mul_zero, add_zero, mul_one, Nat.reduceMul]
  field_simp

/-- **The claim on `Q` through the slots.** -/
theorem quotient_claim_slots {t alpha sigmaT den cDen : E} {num1 : E → E → E → E → E} {m : ℕ} (hm : 12 ≤ m)
    (hall : quotientAll (digits t m) alpha t sigmaT den cDen ≠ 0) (Q : Vector K (2 ^ (m + 4))) :
    LeanVM.Protocol.Verifier.multilinearEval (Q.toList.map ofK)
        (quotientPure (digits t m) alpha t sigmaT den cDen num1).1 =
      SlotsValue extScale t (sq^[m] t)
        (t * sq^[m] t / ((alpha + t) * (alpha + sigmaT) + t * sq^[m] t))
        (t * sq^[m] t * sq^[m] t / ((alpha + t) * (alpha + sigmaT) + t * sq^[m] t * sq^[m] t))
        ((slotPoly m (tableOf Q.toList) 0).eval t) ((slotPoly m (tableOf Q.toList) 1).eval t)
        ((slotPoly m (tableOf Q.toList) 2).eval t) ((slotPoly m (tableOf Q.toList) 3).eval t) := by
  have hz : at! (digits t m) ((digits t m).size - 1) = sq^[m] t := by
    rw [digits_size, Nat.add_sub_cancel, at!, digits_getD _ _ le_rfl]
  have hz0 : sq^[m] t ≠ 0 := by
    intro h; apply hall; unfold quotientAll; rw [hz, h]; ring
  have ht0 : t ≠ 0 := digits_ne_zero hz0 (Nat.zero_le m)
  rw [quotientPoint_eq hm hall, multilinearEval_eq_mleAt Q _ (by simp), mleAt_add_sum m 4]
  set A := tableOf Q.toList
  set pt := (List.range m).map (fun l ↦ sq^[l] t / (1 + sq^[l] t)) ++
    [t * sq^[m] t / ((alpha + t) * (alpha + sigmaT) + t * sq^[m] t),
      t * sq^[m] t * sq^[m] t / ((alpha + t) * (alpha + sigmaT) + t * sq^[m] t * sq^[m] t),
      yE / (1 + yE), yE * yE / (1 + yE * yE)] with hpt
  have hlow : ∀ l < m, pt.getD l 0 = sq^[l] t / (1 + sq^[l] t) := fun l hl ↦ by
    rw [hpt, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hl)]
    simp [hl]
  have hhigh : ∀ j < 4, pt.getD (m + j) 0 =
      [t * sq^[m] t / ((alpha + t) * (alpha + sigmaT) + t * sq^[m] t),
        t * sq^[m] t * sq^[m] t / ((alpha + t) * (alpha + sigmaT) + t * sq^[m] t * sq^[m] t),
        yE / (1 + yE), yE * yE / (1 + yE * yE)].getD j 0 := fun j hj ↦ by
    rw [hpt, List.getD_append_right _ _ _ _ (by simp)]
    simp
  -- each low table's extension is its polynomial at `t` over `Π (1 + w_l)`
  have hht : ∀ k : Fin m, 1 + sq^[(k : ℕ)] t ≠ 0 := fun k ↦ one_add_digits_ne_zero hz0 k.isLt
  have hmle : ∀ h, mleAt m (fun k ↦ A (k + 2 ^ m * h)) (fun l ↦ pt.getD l 0) = lowAt m A t h := fun h ↦ by
    rw [lowAt, ← prod_one_add_digits hz0, mleAt_eq_qsMle, ← QuotientSecurity.mle_eq_tablePoly_eval _ t hht]
    congr 1
    funext k
    exact hlow k k.isLt
  -- the top two bits of each slot, then the slots
  have hV : ∀ s, mleAt 2 (fun h ↦ lowAt m A t (s + 2 ^ 2 * h)) (fun l ↦ pt.getD (m + (2 + l)) 0) =
      extScale * (t / sq^[m] t) * (slotPoly m A s).eval t := by
    intro s
    rw [mleAt_two]
    simp only [Nat.reducePow, Nat.reduceMul, mul_zero, mul_one, add_zero]
    rw [hhigh 2 (by norm_num), hhigh 3 (by norm_num)]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [show yE * yE = yE ^ 2 from (pow_two yE).symm,
      QuotientSecurity.limbs_combine one_add_yE_ne_zero one_add_yE_sq_ne_zero, slotPoly_eval A hz0 ht0 s]
    unfold extScale extension
    simp only [show yE * yE = yE ^ 2 from (pow_two yE).symm]
    field_simp
  simp only [hmle]
  rw [show (4 : ℕ) = 2 + 2 from rfl, mleAt_split 2 _ _ 2, mleAt_two]
  simp only [hV]
  rw [hhigh 0 (by norm_num), hhigh 1 (by norm_num)]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  unfold SlotsValue
  ring

end Pi2.Sound

/-- info: 'Pi2.Sound.quotientPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.quotientPoint_eq

/-- info: 'Pi2.Sound.quotient_claim_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.quotient_claim_slots

end
