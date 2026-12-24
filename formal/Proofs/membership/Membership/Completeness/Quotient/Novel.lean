-- Ported from b928045d:formal/legacy/EndToEnd/Completeness/E2ECompleteness/{PcsNovel,PcsNovelDiv}.lean and `PcsHCoset.lean`'s
-- `nov_extend`, `PcsHBasis.lean`'s `nov_eval_ofK` and `Completeness5/HonestQ5.lean`'s `X_mul_nov_const`: leanVM
-- module style, on `Spec.Membership`'s `lowBit`, `mulX`, `divX` (`lowBit` has no word-size bound here), and the bridge
-- to `QuotientSecurity.tablePoly`.
module

public import Membership.Claims.Setup
public import Membership.Claims.Ntt

/-!
# The novel basis, `mul_x` and `div_x`

The novel basis at level `s` over `k` digits: `X_j = Π_{bit i of j} w_{s+i}` (`w_k = digitPoly k`), and
`nov s k f = Σ_{j < 2^k} f_j X_j` (`basisAt`, `nov`). With `w_s² = w_{s+1} + w_s` (characteristic two):

* `tablePoly_cube`: F1's `tablePoly` of the table `b ↦ f (cubeIdx b)` is `nov 0 m f`;
* `nov_split`: `nov 0 (k+1) f = nov 0 k f + w_k · nov 0 k f(2^k + ·)`; `natDegree_nov_lt`, `coeff_nov_top`;
* `mul_nov`: `w_s · nov s k f = nov s k (mulCoeff f) + f_{2^k − 1} w_{s+k}`, `mulCoeff f j = f (j − 1) + f (j + low j − 1)`;
  `mulX_getD`: the Statement's `mulX` is `mulCoeff`;
* **`X_mul_nov_divX`**: `X · nov 0 k (divX g) = nov 0 k g − g 0`; `X_mul_nov_const`: `X Σ_j c X_j = c w_k`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Polynomial QuotientSecurity

namespace Membership.Completeness.Novel

open Spec.Membership (lowBit mulX divX)
open Membership.Claims (cubeIdx)

/-! ## `lowBit` -/

theorem testBit_two_mul_zero (y : ℕ) : (2 * y).testBit 0 = false := by
  rw [Nat.testBit_zero, decide_eq_false_iff_not]; omega

theorem testBit_two_mul_add_one_zero (y : ℕ) : (2 * y + 1).testBit 0 = true := by
  rw [Nat.testBit_zero, decide_eq_true_eq]; omega

theorem and_odd (y : ℕ) : (2 * y + 1) &&& (2 * y) = 2 * y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  rcases i with _ | i
  · rw [testBit_two_mul_zero, Bool.and_false]
  · rw [Nat.testBit_succ, Nat.testBit_succ, show (2 * y + 1) / 2 = 2 * y / 2 by omega, Bool.and_self]

/-- `low (2y + 1) = 1`. -/
theorem lowBit_odd (y : ℕ) : lowBit (2 * y + 1) = 1 := by
  unfold lowBit
  rw [Nat.add_sub_cancel, and_odd]
  omega

theorem and_even (x : ℕ) : (2 * (x + 1)) &&& (2 * x + 1) = 2 * ((x + 1) &&& x) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  rcases i with _ | i
  · rw [testBit_two_mul_zero, testBit_two_mul_zero, Bool.false_and]
  · rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, show 2 * (x + 1) / 2 = x + 1 by omega,
      show (2 * x + 1) / 2 = x by omega, show 2 * ((x + 1) &&& x) / 2 = (x + 1) &&& x by omega, Nat.testBit_and]

/-- `low (2y) = 2 low y` for `y ≥ 1`. -/
theorem lowBit_even (y : ℕ) (hy : 0 < y) : lowBit (2 * y) = 2 * lowBit y := by
  obtain ⟨x, rfl⟩ : ∃ x, y = x + 1 := ⟨y - 1, by omega⟩
  unfold lowBit
  rw [show 2 * (x + 1) - 1 = 2 * x + 1 by omega, and_even, Nat.add_sub_cancel]
  have : (x + 1) &&& x ≤ x + 1 := Nat.and_le_left
  omega

theorem lowBit_pos {j : ℕ} (h : 0 < j) : 0 < lowBit j := by
  unfold lowBit
  have : j &&& (j - 1) ≤ j - 1 := Nat.and_le_right
  omega

/-! ## The novel basis at a level -/

section Poly

variable {F : Type} [Field F] [CharP F 2]

/-- The basis element `X_j` at level `s` over `k` digits: `Π_{bit i of j, i < k} w_{s+i}`. -/
noncomputable def basisAt (s k j : ℕ) : F[X] := ∏ i ∈ range k, if j.testBit i then digitPoly (s + i) else 1

/-- **The novel-basis polynomial** at level `s` of `f` on `2^k` coefficients. -/
noncomputable def nov (s k : ℕ) (f : ℕ → F) : F[X] := ∑ j ∈ range (2 ^ k), C (f j) * basisAt s k j

theorem nov_zero (s : ℕ) (f : ℕ → F) : nov s 0 f = C (f 0) := by
  simp [nov, basisAt]

theorem nov_add (s k : ℕ) (f g : ℕ → F) : nov s k (fun j => f j + g j) = nov s k f + nov s k g := by
  simp only [nov, C_add, add_mul, Finset.sum_add_distrib]

theorem nov_congr (s k : ℕ) {f g : ℕ → F} (h : ∀ j < 2 ^ k, f j = g j) : nov s k f = nov s k g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]

theorem nov_zero_fun (k : ℕ) : nov (F := F) 0 k (fun _ => 0) = 0 := by
  simp [nov]

theorem nov_smul (k : ℕ) (b : F) (f : ℕ → F) : nov 0 k (fun j => b * f j) = C b * nov 0 k f := by
  simp only [nov, C_mul, Finset.mul_sum, mul_assoc]

/-- The polynomial of a table zero but at its first entry. -/
theorem nov_single (k : ℕ) (f : ℕ → F) (h : ∀ j, 0 < j → j < 2 ^ k → f j = 0) : nov 0 k f = C (f 0) := by
  unfold nov
  rw [Finset.sum_eq_single 0 (fun j hj hj0 => by rw [h j (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj), C_0,
    zero_mul]) (fun h0 => absurd (Finset.mem_range.mpr (by positivity)) h0)]
  simp [basisAt]

/-- A constant added at coefficient `0`. -/
theorem nov_add_const (k : ℕ) (f : ℕ → F) (c : F) :
    nov 0 k (fun j => f j + (if j = 0 then c else 0)) = nov 0 k f + C c := by
  have hs : nov 0 k (fun j => if j = 0 then c else 0) = C c :=
    (nov_single k (fun j => if j = 0 then c else 0) (fun j hj _ => ite_eq_right (Nat.pos_iff_ne_zero.mp hj))).trans
      (by simp)
  rw [nov_add, hs]

theorem basisAt_even (s k j : ℕ) : basisAt (F := F) s (k + 1) (2 * j) = basisAt (s + 1) k j := by
  unfold basisAt
  rw [Finset.prod_range_succ', testBit_two_mul_zero, ite_eq_right Bool.false_ne_true, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.testBit_succ, show 2 * j / 2 = j by omega, show s + (i + 1) = s + 1 + i by ring]

theorem basisAt_odd (s k j : ℕ) :
    basisAt (F := F) s (k + 1) (2 * j + 1) = digitPoly s * basisAt (s + 1) k j := by
  unfold basisAt
  rw [Finset.prod_range_succ', testBit_two_mul_add_one_zero, ite_eq_left rfl, add_zero, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.testBit_succ, show (2 * j + 1) / 2 = j by omega, show s + (i + 1) = s + 1 + i by ring]

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) : ∀ n : ℕ,
    ∑ j ∈ range (2 * n), g j = ∑ j ∈ range n, g (2 * j) + ∑ j ∈ range n, g (2 * j + 1)
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul g n, Finset.sum_range_succ, Finset.sum_range_succ]
    abel

/-- **One level by the parity of the index**: `nov s (k+1) f = nov (s+1) k f_even + w_s nov (s+1) k f_odd`. -/
theorem nov_succ (s k : ℕ) (f : ℕ → F) :
    nov s (k + 1) f = nov (s + 1) k (fun j => f (2 * j)) + digitPoly s * nov (s + 1) k (fun j => f (2 * j + 1)) := by
  unfold nov
  rw [pow_succ, mul_comm (2 ^ k) 2, sum_range_two_mul, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [basisAt_even]
  · exact Finset.sum_congr rfl fun j _ => by rw [basisAt_odd]; ring

/-- `w_s² = w_{s+1} + w_s` in characteristic two. -/
theorem digit_sq (s : ℕ) : digitPoly (F := F) s * digitPoly s = digitPoly (s + 1) + digitPoly s := by
  have e : (digitPoly (s + 1) : F[X]) = digitPoly s ^ 2 + digitPoly s := by simp [digitPoly]
  rw [e, pow_two, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-! ## The product by `w_s` -/

/-- The coefficients of `w_s · nov s k f` (but its top term): `f (j − 1) + f (j + low j − 1)`, `0` at `j = 0`. -/
def mulCoeff {R : Type*} [Add R] [Zero R] (f : ℕ → R) (j : ℕ) : R :=
  if j = 0 then 0 else f (j - 1) + f (j + lowBit j - 1)

theorem mulCoeff_odd {R : Type*} [Add R] [Zero R] (f : ℕ → R) (y : ℕ) :
    mulCoeff f (2 * y + 1) = f (2 * y) + f (2 * y + 1) := by
  unfold mulCoeff
  rw [ite_eq_right (Nat.succ_ne_zero _), lowBit_odd, show 2 * y + 1 - 1 = 2 * y by omega,
    show 2 * y + 1 + 1 - 1 = 2 * y + 1 by omega]

theorem mulCoeff_even {R : Type*} [Add R] [Zero R] (f : ℕ → R) (y : ℕ) :
    mulCoeff f (2 * y) = mulCoeff (fun j => f (2 * j + 1)) y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [mulCoeff]
  · have hl := lowBit_pos hy
    unfold mulCoeff
    rw [ite_eq_right (by omega), ite_eq_right (by omega), lowBit_even y hy, show 2 * y - 1 = 2 * (y - 1) + 1 by omega,
      show 2 * y + 2 * lowBit y - 1 = 2 * (y + lowBit y - 1) + 1 by omega]

/-- **The product by `w_s` in the novel basis.** -/
theorem mul_nov : ∀ (k s : ℕ) (f : ℕ → F),
    digitPoly s * nov s k f = nov s k (mulCoeff f) + C (f (2 ^ k - 1)) * digitPoly (s + k)
  | 0, s, f => by simp [nov_zero, mulCoeff, mul_comm]
  | k + 1, s, f => by
    rw [nov_succ, nov_succ]
    have hev : nov (s + 1) k (fun j => mulCoeff f (2 * j)) = nov (s + 1) k (mulCoeff fun j => f (2 * j + 1)) :=
      nov_congr _ _ fun j _ => mulCoeff_even f j
    have hod : nov (s + 1) k (fun j => mulCoeff f (2 * j + 1)) =
        nov (s + 1) k (fun j => f (2 * j) + f (2 * j + 1)) :=
      nov_congr _ _ fun j _ => mulCoeff_odd f j
    rw [hev, hod, nov_add]
    have hih := mul_nov k (s + 1) (fun j => f (2 * j + 1))
    have htop : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
    rw [htop, show s + 1 + k = s + (k + 1) by ring] at hih
    rw [mul_add, ← mul_assoc, digit_sq, add_mul, hih]
    ring

/-! ## Halves and degrees -/

theorem digit_monic (k : ℕ) : (digitPoly k : F[X]).Monic := (digitPoly_monic_natDegree k).1

theorem digit_natDegree (k : ℕ) : (digitPoly k : F[X]).natDegree = 2 ^ k := (digitPoly_monic_natDegree k).2

theorem basisAt_low (k j : ℕ) (hj : j < 2 ^ k) : basisAt (F := F) 0 (k + 1) j = basisAt 0 k j := by
  unfold basisAt
  rw [Finset.prod_range_succ, Nat.testBit_eq_false_of_lt hj]
  simp

theorem basisAt_high (k j : ℕ) (hj : j < 2 ^ k) :
    basisAt (F := F) 0 (k + 1) (2 ^ k + j) = basisAt 0 k j * digitPoly k := by
  unfold basisAt
  rw [Finset.prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hj]
  simp only [Bool.not_false, ↓reduceIte, zero_add]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hi)]

/-- **The halves**: `nov 0 (k+1) f = nov 0 k f + w_k · nov 0 k f(2^k + ·)`. -/
theorem nov_split (k : ℕ) (f : ℕ → F) :
    nov 0 (k + 1) f = nov 0 k f + digitPoly k * nov 0 k (fun j => f (2 ^ k + j)) := by
  unfold nov
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j hj => by rw [basisAt_low k j (Finset.mem_range.mp hj)]
  · exact Finset.sum_congr rfl fun j hj => by rw [basisAt_high k j (Finset.mem_range.mp hj)]; ring

theorem basisAt_monic (k j : ℕ) : (basisAt (F := F) 0 k j).Monic :=
  monic_prod_of_monic _ _ fun i _ => by
    split_ifs
    · exact digit_monic _
    · exact monic_one

theorem natDegree_basisAt : ∀ (k j : ℕ), j < 2 ^ k → (basisAt (F := F) 0 k j).natDegree = j
  | 0, j, hj => by
    have : j = 0 := by simpa using hj
    subst this; simp [basisAt]
  | k + 1, j, hj => by
    by_cases hlo : j < 2 ^ k
    · rw [basisAt_low k j hlo, natDegree_basisAt k j hlo]
    · obtain ⟨j', rfl⟩ : ∃ j', j = 2 ^ k + j' := ⟨j - 2 ^ k, by omega⟩
      have hj' : j' < 2 ^ k := by rw [pow_succ] at hj; omega
      rw [basisAt_high k j' hj', (basisAt_monic k j').natDegree_mul (digit_monic k),
        natDegree_basisAt k j' hj', digit_natDegree]
      ring

theorem natDegree_nov_lt (k : ℕ) (f : ℕ → F) : (nov 0 k f).natDegree < 2 ^ k := by
  have hpos : 0 < 2 ^ k := by positivity
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := 2 ^ k - 1) fun j hj => ?_) (by omega)
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_basisAt k j (Finset.mem_range.mp hj)]
  have := Finset.mem_range.mp hj
  omega

/-- The top coefficient of `nov 0 k f` is `f (2^k − 1)`. -/
theorem coeff_nov_top (k : ℕ) (f : ℕ → F) : (nov 0 k f).coeff (2 ^ k - 1) = f (2 ^ k - 1) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  unfold nov
  rw [finsetSum_coeff, Finset.sum_eq_single (2 ^ k - 1)]
  · have hd := natDegree_basisAt (F := F) k (2 ^ k - 1) (by omega)
    have hm := (basisAt_monic (F := F) k (2 ^ k - 1)).coeff_natDegree
    rw [hd] at hm
    rw [coeff_C_mul, hm, mul_one]
  · intro j hj hne
    have hj' : j < 2 ^ k - 1 := by have := Finset.mem_range.mp hj; omega
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [natDegree_basisAt k j (by omega)]; exact hj'),
      mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- A table zero from `2^k` on is the same on more digits. -/
theorem nov_extend (k : ℕ) (f : ℕ → F) (hf : ∀ j, 2 ^ k ≤ j → f j = 0) :
    ∀ l, nov 0 (k + l) f = nov 0 k f
  | 0 => rfl
  | l + 1 => by
    rw [← add_assoc, nov_split, nov_extend k f hf l,
      nov_congr 0 (k + l) (g := fun _ => 0) fun j _ => hf _ (by
        have := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.le_add_right k l); omega),
      nov_zero_fun, mul_zero, add_zero]

/-- **The bridge to F1's tables**: `tablePoly` of the table `b ↦ f (cubeIdx b)` is `nov 0 m f`. -/
theorem tablePoly_cube {m : ℕ} (f : ℕ → F) :
    tablePoly (fun b : Fin m → Bool => f (cubeIdx b)) = nov 0 m f := by
  unfold tablePoly nov
  rw [Membership.Claims.sum_range_eq_sum_cube']
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  unfold basisAt
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Membership.Claims.testBit_cubeIdx, zero_add]

/-- `tablePoly_cube` on an array's entries. -/
theorem tablePoly_getD {m : ℕ} (a : Array F) :
    tablePoly (fun b : Fin m → Bool => a.getD (cubeIdx b) 0) = nov 0 m (fun j => a.getD j 0) :=
  tablePoly_cube (fun j => a.getD j 0)

/-! ## The Statement's `mulX` and `divX` -/

theorem mulX_getD (a : Array F) {j : ℕ} (hj : j < a.size) :
    (mulX a).getD j 0 = mulCoeff (fun i => a.getD i 0) j := by
  unfold mulX
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hj, ↓reduceDIte, Option.getD_some, mulCoeff]

theorem mulX_size (a : Array F) : (mulX a).size = a.size := by
  unfold mulX; rw [Array.size_ofFn]

/-- One step of `divX`'s fold. -/
def divStep (g : Array F) (i : ℕ) (f : Array F) : Array F :=
  if i + 1 < g.size then f.set! i (g.getD (i + 1) 0 + f.getD (i + lowBit (i + 1)) 0) else f

theorem divX_eq (g : Array F) :
    divX g = (List.range' 0 g.size).foldr (divStep g) (Array.replicate g.size 0) := by
  rw [← List.range_eq_range']
  rfl

theorem getD_replicate (n i : ℕ) : (Array.replicate n (0 : F)).getD i 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem getD_set! (f : Array F) (k i : ℕ) (x : F) (hk : k < f.size) :
    (f.set! k x).getD i 0 = if i = k then x else f.getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases hik : k = i
  · subst hik; simp [hk]
  · simp [hik, Ne.symm hik]

/-- The invariant of the fold from `k`. -/
structure DivInv (g : Array F) (k : ℕ) (f : Array F) : Prop where
  size : f.size = g.size
  below : ∀ i < k, f.getD i 0 = 0
  recur : ∀ i, k ≤ i → i + 1 < g.size → f.getD i 0 = g.getD (i + 1) 0 + f.getD (i + lowBit (i + 1)) 0
  top : ∀ i, k ≤ i → g.size ≤ i + 1 → f.getD i 0 = 0

theorem divInv_step (g : Array F) (k : ℕ) (hk : k < g.size) (f : Array F)
    (hI : DivInv g (k + 1) f) : DivInv g k (divStep g k f) := by
  have hlow : 0 < lowBit (k + 1) := lowBit_pos (by omega)
  unfold divStep
  by_cases hk1 : k + 1 < g.size
  · rw [ite_eq_left hk1]
    have hkf : k < f.size := by rw [hI.size]; exact hk
    refine ⟨by simp [hI.size], fun i hi => ?_, fun i hi hi' => ?_, fun i hi hi' => ?_⟩
    · rw [getD_set! f k i _ hkf, ite_eq_right (by omega)]
      exact hI.below i (by omega)
    · rw [getD_set! f k i _ hkf, getD_set! f k _ _ hkf]
      by_cases hik : i = k
      · subst hik
        rw [ite_eq_left rfl, ite_eq_right (by omega)]
      · rw [ite_eq_right hik, ite_eq_right (by omega)]
        exact hI.recur i (by omega) hi'
    · rw [getD_set! f k i _ hkf, ite_eq_right (by omega)]
      exact hI.top i (by omega) hi'
  · rw [ite_eq_right hk1]
    refine ⟨hI.size, fun i hi => ?_, fun i hi hi' => ?_, fun i hi hi' => ?_⟩
    · by_cases hik : i = k
      · subst hik; exact hI.top i (by omega) (by omega)
      · exact hI.below i (by omega)
    · by_cases hik : i = k
      · omega
      · exact hI.recur i (by omega) hi'
    · by_cases hik : i = k
      · subst hik; exact hI.below i (by omega)
      · exact hI.top i (by omega) hi'

theorem divInv_fold (g : Array F) : ∀ n ≤ g.size,
    DivInv g (g.size - n) ((List.range' (g.size - n) n).foldr (divStep g) (Array.replicate g.size 0)) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨by simp, fun i _ => getD_replicate _ _, fun i hi hi' => by omega, fun i _ _ => getD_replicate _ _⟩
  | succ n ih =>
    intro hn
    have hI := ih (by omega)
    have e : List.range' (g.size - (n + 1)) (n + 1) = (g.size - (n + 1)) :: List.range' (g.size - n) n := by
      rw [List.range'_succ]
      congr 2
      omega
    rw [e, List.foldr_cons]
    have hkn : g.size - n = (g.size - (n + 1)) + 1 := by omega
    rw [hkn] at hI ⊢
    exact divInv_step g _ (by omega) _ hI

/-- **`divX` solves its recurrence**, its top entry zero. -/
theorem divX_inv (g : Array F) : DivInv g 0 (divX g) := by
  have h := divInv_fold g g.size le_rfl
  rw [Nat.sub_self] at h
  rw [divX_eq]
  exact h

/-- **`mulCoeff` of `divX g` is `g` but its first entry.** -/
theorem mulCoeff_divX (g : Array F) {j : ℕ} (hj : j < g.size) :
    mulCoeff (fun i => (divX g).getD i 0) j = if j = 0 then 0 else g.getD j 0 := by
  have hI := divX_inv g
  simp only [mulCoeff]
  split_ifs with h0
  · rfl
  · have := hI.recur (j - 1) (by omega) (by omega)
    rw [show j - 1 + 1 = j by omega] at this
    rw [show j + lowBit j - 1 = j - 1 + lowBit j by omega, this, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    simp [Array.getD, hj]

/-- **The quotient by `x`**: `X · nov 0 k (divX g) = nov 0 k g − g 0`, for `g` of `2^k` entries. -/
theorem X_mul_nov_divX (k : ℕ) (g : Array F) (hg : g.size = 2 ^ k) :
    X * nov 0 k (fun i => (divX g).getD i 0) = nov 0 k (fun i => g.getD i 0) - C (g.getD 0 0) := by
  have hI := divX_inv g
  have hmul := mul_nov k 0 (fun i => (divX g).getD i 0)
  rw [show digitPoly (F := F) 0 = X from rfl] at hmul
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [hmul, hI.top (2 ^ k - 1) (by omega) (by rw [hg]; omega), C_0, zero_mul, add_zero]
  rw [nov_congr 0 k (g := fun j => (if j = 0 then 0 else g.getD j 0)) fun j hj => mulCoeff_divX g (by omega)]
  unfold nov
  rw [eq_sub_iff_add_eq]
  have hpos : 0 ∈ range (2 ^ k) := Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_erase_add _ _ hpos, ← Finset.sum_erase_add (range (2 ^ k)) _ hpos]
  simp only [↓reduceIte, C_0, zero_mul, add_zero]
  rw [show basisAt (F := F) 0 k 0 = 1 by simp [basisAt], mul_one]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]

/-- `X Σ_j c X_j = c w_k`. -/
theorem X_mul_nov_const (k : ℕ) (c : F) : X * nov (F := F) 0 k (fun _ => c) = C c * digitPoly k := by
  have h := mul_nov (F := F) k 0 (fun _ => c)
  rw [show digitPoly (F := F) 0 = X from rfl, zero_add] at h
  rw [h, nov_congr 0 k (g := fun _ => 0) fun j _ => by
      unfold mulCoeff; split_ifs
      · rfl
      · exact CharTwo.add_self_eq_zero c,
    nov_zero_fun, zero_add]

/-- `mul_x(h) = X h` when `h`'s top coefficient is zero. -/
theorem nov_mulX (k : ℕ) (a : Array F) (hs : a.size = 2 ^ k) (htop : a.getD (2 ^ k - 1) 0 = 0) :
    nov 0 k (fun j => (mulX a).getD j 0) = X * nov 0 k (fun j => a.getD j 0) := by
  have h := mul_nov k 0 (fun j => a.getD j 0)
  rw [show (digitPoly 0 : F[X]) = X from rfl, htop, C_0, zero_mul, add_zero] at h
  rw [h]
  exact nov_congr 0 k fun j hj => mulX_getD a (by omega)

end Poly

end Membership.Completeness.Novel

/-! ## Axioms -/

/-- info: 'Membership.Completeness.Novel.tablePoly_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Novel.tablePoly_cube

/-- info: 'Membership.Completeness.Novel.mul_nov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Novel.mul_nov

/-- info: 'Membership.Completeness.Novel.X_mul_nov_divX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Novel.X_mul_nov_divX

/-- info: 'Membership.Completeness.Novel.nov_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Novel.nov_split

end
