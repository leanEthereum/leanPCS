-- New here: the prover's coordinates `y(x)` are additive and read a point's bits (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Basic
public import Pi1.Ids.FunctionalsData
public import Pi1.Stack.BetaAgree

/-!
# The coordinates `y(x)`

`coordinatesK x functionals` (`coordinates_k`): `y_l(x) = Σ_m a_(l,m) x^(2^m)`. **`coordinatesK_getD`**: entry `l` is
that sum (`ycoord`); it is additive in `x` (`ycoord_add`) and a polynomial of degree at most `2^(r−1)` (`Ypoly`).
**`coords_point`**: at the Cantor functionals of `r = 11` and `15` (`SHA3`'s heights at the two shapes; checked by the
kernel, `coordOK`), `y_l(ω_i)` is bit `l` of `i` for `i < 2^r`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover

/-- The squares `x, x², x⁴, …` as `coordinatesK` builds them (before its cut). -/
def frobArr (x : K) (n : ℕ) : Array K :=
  (List.range n).foldl (fun acc _ ↦ acc.push ((acc.back?.getD x) * (acc.back?.getD x))) #[x]

theorem frobArr_spec (x : K) : ∀ n, (frobArr x n).size = n + 1 ∧ ∀ m ≤ n, (frobArr x n).getD m 0 = x ^ (2 ^ m)
  | 0 => by
    refine ⟨rfl, fun m hm ↦ ?_⟩
    have : m = 0 := by omega
    subst this
    simp [frobArr]
  | n + 1 => by
    obtain ⟨hs, hg⟩ := frobArr_spec x n
    have hstep : frobArr x (n + 1) = (frobArr x n).push (((frobArr x n).back?.getD x) * ((frobArr x n).back?.getD x)) := by
      unfold frobArr; rw [List.range_succ, List.foldl_append]; rfl
    have hback : (frobArr x n).back?.getD x = x ^ (2 ^ n) := by
      have := hg n le_rfl
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some] at this
      rw [Array.back?_eq_getElem?, hs, Nat.add_sub_cancel, Array.getElem?_eq_getElem (by omega), Option.getD_some,
        this]
    rw [hstep]
    refine ⟨by rw [Array.size_push, hs], fun m hm ↦ ?_⟩
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
    by_cases hmn : m = n + 1
    · subst hmn
      rw [ite_eq_left (by rw [hs])]
      simp only [Option.getD_some]
      rw [hback, ← pow_two, ← pow_mul, pow_succ]
    · rw [ite_eq_right (by rw [hs]; omega), ← Array.getD_eq_getD_getElem?, hg m (by omega)]

/-- `y_l(x) = Σ_(m < min(|row|, n)) a_m x^(2^m)`. -/
def ycoord (row : Array K) (n : ℕ) (x : K) : K := ∑ m ∈ range (min row.size n), row.getD m 0 * x ^ (2 ^ m)

theorem zip_foldl_sum (row frob : Array K) :
    (row.zip frob).foldl (fun acc (p : K × K) ↦ acc + p.1 * p.2) 0 =
      ∑ m ∈ range (min row.size frob.size), row.getD m 0 * frob.getD m 0 := by
  rw [← Array.foldl_toList, Array.toList_zip]
  have : ∀ (l1 l2 : List K) (acc : K), (l1.zip l2).foldl (fun acc (p : K × K) ↦ acc + p.1 * p.2) acc =
      acc + ∑ m ∈ range (min l1.length l2.length), l1.getD m 0 * l2.getD m 0 := by
    intro l1
    induction l1 with
    | nil => intro l2 acc; simp
    | cons a l1 ih =>
      intro l2 acc
      cases l2 with
      | nil => simp
      | cons b l2 =>
        rw [List.zip_cons_cons, List.foldl_cons, ih, List.length_cons, List.length_cons,
          show min (l1.length + 1) (l2.length + 1) = min l1.length l2.length + 1 by omega, Finset.sum_range_succ']
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        ring
  rw [this, zero_add]
  simp only [Array.length_toList]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, ← Array.getElem?_toList]
  simp [List.getD_eq_getElem?_getD]

/-- **`coordinatesK`'s entry `l`** is `y_l`. -/
theorem coordinatesK_getD (x : K) (fs : Array (Array K)) (l : ℕ) :
    (coordinatesK x fs).getD l 0 = ycoord (fs.getD l #[]) fs.size x := by
  unfold coordinatesK
  obtain ⟨hs, hg⟩ := frobArr_spec x fs.size
  have hext : ((List.range fs.size).foldl (fun acc _ ↦ acc.push ((acc.back?.getD x) * (acc.back?.getD x))) #[x] |>.extract
      0 fs.size) = (frobArr x fs.size).extract 0 fs.size := rfl
  simp only [hext]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  by_cases hl : l < fs.size
  · rw [Array.getElem?_eq_getElem hl, Option.map_some, Option.getD_some, zip_foldl_sum]
    unfold ycoord
    rw [Array.size_extract, hs, show min fs.size (fs.size + 1) - 0 = fs.size by omega,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hl]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_range.mp hm
    simp only [Option.getD_some]
    congr 1
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_extract_of_lt (by rw [hs]; omega), Option.getD_some]
    have := hg m (by omega)
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)] at this
    simpa using this
  · rw [Array.getElem?_eq_none (by omega), Option.map_none, Option.getD_none]
    unfold ycoord
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    simp

theorem frob_add (x y : K) (m : ℕ) : (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m) :=
  add_pow_char_pow x y 2 m

/-- **`y` is additive.** -/
theorem ycoord_add (row : Array K) (n : ℕ) (x y : K) : ycoord row n (x + y) = ycoord row n x + ycoord row n y := by
  unfold ycoord
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [frob_add, mul_add]

theorem ycoord_zero (row : Array K) (n : ℕ) : ycoord row n 0 = 0 := by
  unfold ycoord
  exact Finset.sum_eq_zero fun m _ ↦ by rw [zero_pow (by positivity), mul_zero]

/-- `y_l` as a polynomial over `E`. -/
noncomputable def Ypoly (row : Array K) (n : ℕ) : E[X] :=
  ∑ m ∈ range (min row.size n), C (ofK (row.getD m 0)) * X ^ (2 ^ m)

/-- `Ypoly` at `ofK x` is `ofK (ycoord row n x)`. -/
theorem Ypoly_eval (row : Array K) (n : ℕ) (x : K) : (Ypoly row n).eval (ofK x) = ofK (ycoord row n x) := by
  unfold Ypoly ycoord
  rw [eval_finsetSum]
  have : ∀ (s : Finset ℕ) (f : ℕ → K), ofK (∑ m ∈ s, f m) = ∑ m ∈ s, ofK (f m) := by
    intro s f
    exact map_sum ofKHom f s
  rw [this]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, ofK_mul']
  congr 1
  exact (map_pow ofKHom x _).symm

/-- `Ypoly row n` has degree at most `2^(n - 1)`. -/
theorem Ypoly_natDegree (row : Array K) (n : ℕ) : (Ypoly row n).natDegree ≤ 2 ^ (n - 1) := by
  unfold Ypoly
  refine natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  have := Finset.mem_range.mp hm
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ## At the points -/

/-- **The Cantor functionals' check at `r`** (`coordinate_functionals(r)` inverts the Moore matrix): `y_l(β_j) = δ_lj`,
in the form the kernel evaluates. -/
def coordOK (r : ℕ) : Bool :=
  (List.range r).all fun l ↦ (List.range r).all fun j ↦
    (((Spec.Pi1.coordinateFunctionals r).getD l #[]).toList.zip ((List.range r).map
      (Spec.Pi1.frobK (betaAt j)))).foldl (fun acc (p : K × K) ↦ acc + p.1 * p.2) 0 == if l = j then 1 else 0

theorem frobK_eq : ∀ (m : ℕ) (x : K), Spec.Pi1.frobK x m = x ^ (2 ^ m)
  | 0, x => by simp [Spec.Pi1.frobK]
  | m + 1, x => by
    rw [Spec.Pi1.frobK, frobK_eq m, ← pow_two, ← pow_mul, pow_succ, mul_comm]

theorem list_zip_foldl : ∀ (l1 l2 : List K) (acc : K), (l1.zip l2).foldl (fun acc (p : K × K) ↦ acc + p.1 * p.2) acc =
      acc + ∑ m ∈ range (min l1.length l2.length), l1.getD m 0 * l2.getD m 0
  | [], l2, acc => by simp
  | a :: l1, [], acc => by simp
  | a :: l1, b :: l2, acc => by
    rw [List.zip_cons_cons, List.foldl_cons, list_zip_foldl l1 l2, List.length_cons, List.length_cons,
      show min (l1.length + 1) (l2.length + 1) = min l1.length l2.length + 1 by omega, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- `coordOK`'s sum is `y_l`. -/
theorem coordOK_sum (row : Array K) (r : ℕ) (x : K) :
    (row.toList.zip ((List.range r).map (Spec.Pi1.frobK x))).foldl (fun acc (p : K × K) ↦ acc + p.1 * p.2) 0 =
      ycoord row r x := by
  rw [list_zip_foldl, zero_add]
  unfold ycoord
  simp only [Array.length_toList, List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.mp hm
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show m < r by omega),
    Option.map_some, Option.getD_some, frobK_eq, Array.getD_eq_getD_getElem?, Array.getElem?_toList]

/-- There are `r` coordinate functionals. -/
theorem size_coordinateFunctionals (r : ℕ) : (Spec.Pi1.coordinateFunctionals r).size = r := by
  unfold Spec.Pi1.coordinateFunctionals; simp

/-- A sum over `range n` is the sum of the list of its terms. -/
theorem sum_range_eq_list {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n, ∑ m ∈ range n, f m = ((List.range n).map f).sum
  | 0 => rfl
  | n + 1 => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, sum_range_eq_list f n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- `Pi1.Ids.cfCheck`'s sum is `ycoord`, on a row of `r` words. -/
theorem cfCheck_sum (row : Array K) (r : ℕ) (x : K) (hrow : row.size = r) :
    ((List.range r).map fun m ↦ row.getD m 0 * Spec.Pi1.frobK x m).sum = ycoord row r x := by
  unfold ycoord
  rw [hrow, Nat.min_self, sum_range_eq_list]
  exact congrArg List.sum (List.map_congr_left fun m _ ↦ by rw [frobK_eq])

theorem size_getD_coordinateFunctionals {r l : ℕ} (hl : l < r) :
    ((Spec.Pi1.coordinateFunctionals r).getD l #[]).size = r := by
  unfold Spec.Pi1.coordinateFunctionals
  simp [hl]

/-- **`coordOK` from the functionals' check** (`Pi1.Ids.cfCheck`, on `π1`'s basis), where the two bases agree. -/
theorem coordOK_of_cfCheck {r : ℕ} (h : Pi1.Ids.cfCheck r (Spec.Pi1.coordinateFunctionals r) = true)
    (hb : ∀ j < r, betaAt j = Spec.Pi1.beta.getD j 0) : coordOK r = true := by
  unfold coordOK
  unfold Pi1.Ids.cfCheck at h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h ⊢
  intro l hl j hj
  rw [coordOK_sum, ← h l hl j hj, hb j hj, cfCheck_sum _ _ _ (size_getD_coordinateFunctionals hl)]

/-- Membership's Cantor basis is π1's, on the first `15` vectors (`Pi1.Stack.beta_agree`). -/
theorem betaAt_eq_beta : ∀ j < 15, betaAt j = Spec.Pi1.beta.getD j 0 :=
  fun j hj ↦ (Pi1.Stack.beta_agree ⟨j, by omega⟩).symm

/-- **`coordOK 11`**, from the functionals' check the kernel made once (`Pi1.Ids.cfCheck11`). -/
theorem coordOK_11 : coordOK 11 = true :=
  coordOK_of_cfCheck (by rw [Pi1.Ids.cf11_eq]; exact Pi1.Ids.cfCheck11) fun j hj ↦ betaAt_eq_beta j (by omega)

/-- **`coordOK 15`**, from the functionals' check the kernel made once (`Pi1.Ids.cfCheck15`). -/
theorem coordOK_15 : coordOK 15 = true :=
  coordOK_of_cfCheck (by rw [Pi1.Ids.cf15_eq]; exact Pi1.Ids.cfCheck15) betaAt_eq_beta

/-- **`y_l(ω_i)` is bit `l` of `i`** for `i < 2^r`, `l < r`, at an `r` the kernel checked. -/
theorem coords_point {r : ℕ} (hok : coordOK r = true) (hr : r ≤ basisSize) {i : ℕ} (hi : i < 2 ^ r) {l : ℕ}
    (hl : l < r) : (coordinatesK (point i) (Spec.Pi1.coordinateFunctionals r)).getD l 0 =
      if i.testBit l then 1 else 0 := by
  have hbeta : ∀ j < r, ycoord ((Spec.Pi1.coordinateFunctionals r).getD l #[]) (Spec.Pi1.coordinateFunctionals r).size
      (betaAt j) = if l = j then 1 else 0 := by
    intro j hj
    unfold coordOK at hok
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hok
    rw [size_coordinateFunctionals, ← coordOK_sum]
    exact hok l hl j hj
  rw [coordinatesK_getD]
  rw [Base.Ntt.point_eq_sum_of_lt hr hi]
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → K), ycoord ((Spec.Pi1.coordinateFunctionals r).getD l #[])
      (Spec.Pi1.coordinateFunctionals r).size (∑ t ∈ s, f t) =
      ∑ t ∈ s, ycoord ((Spec.Pi1.coordinateFunctionals r).getD l #[]) (Spec.Pi1.coordinateFunctionals r).size (f t) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [ycoord_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ycoord_add, ih]
  rw [hsum]
  have : ∀ t ∈ range r, ycoord ((Spec.Pi1.coordinateFunctionals r).getD l #[]) (Spec.Pi1.coordinateFunctionals r).size
      (if i.testBit t then betaAt t else 0) = if i.testBit t ∧ l = t then 1 else 0 := by
    intro t ht
    split_ifs with h1 h2 h2
    · rw [hbeta t (Finset.mem_range.mp ht), ite_eq_left h2.2]
    · rw [hbeta t (Finset.mem_range.mp ht), ite_eq_right (fun h ↦ h2 ⟨h1, h⟩)]
    · exact absurd h2.1 h1
    · exact ycoord_zero _ _
  rw [Finset.sum_congr rfl this]
  have h2 : ∀ t ∈ range r, (if i.testBit t ∧ l = t then (1 : K) else 0) =
      if l = t then (if i.testBit l then 1 else 0) else 0 := by
    intro t _
    by_cases h : l = t
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq (range r) l, ite_eq_left (Finset.mem_range.mpr hl)]

end Pi1.Complete.Core.Quot

end

/-- info: 'Pi1.Complete.Core.Quot.coords_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.coords_point

/-- info: 'Pi1.Complete.Core.Quot.coordinatesK_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.coordinatesK_getD

/-- info: 'Pi1.Complete.Core.Quot.ycoord_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.ycoord_add

/-- info: 'Pi1.Complete.Core.Quot.coordOK_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.coordOK_11

/-- info: 'Pi1.Complete.Core.Quot.coordOK_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.coordOK_15
