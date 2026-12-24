-- Ported from b928045d:formal/legacy/EndToEnd/Completeness/E2ECompleteness/{PcsNovel,PcsNovelDiv}.lean and `PcsHCoset.lean`'s
-- `nov_extend`, `PcsHBasis.lean`'s `nov_eval_ofK` and `Completeness5/HonestQ5.lean`'s `X_mul_nov_const`: leanVM
-- module style, on `Spec.Membership`'s `lowBit`, `mulX`, `divX` (`lowBit` has no word-size bound here), and the bridge
-- to `QuotientSecurity.tablePoly`.
module

public import Membership.Claims.Setup
public import Membership.Claims.Ntt
public import Base.Ntt.Novel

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

open PcsUse.Honest Base.Novel

open Spec.Membership (lowBit mulX divX)
open Base.Ntt (cubeIdx)

/-! ## `lowBit` -/

/-! ## The novel basis at a level -/

section Poly

variable {F : Type} [Field F] [CharP F 2]

/-- A constant added at coefficient `0`. -/
theorem nov_add_const (k : ℕ) (f : ℕ → F) (c : F) :
    nov 0 k (fun j => f j + (if j = 0 then c else 0)) = nov 0 k f + C c := by
  have hs : nov 0 k (fun j => if j = 0 then c else 0) = C c :=
    (nov_single k (fun j => if j = 0 then c else 0) (fun j hj _ => ite_eq_right (Nat.pos_iff_ne_zero.mp hj))).trans
      (by simp)
  rw [nov_add, hs]

/-! ## The product by `w_s` -/

/-! ## Halves and degrees -/

/-- `tablePoly_cube` on an array's entries. -/
theorem tablePoly_getD {m : ℕ} (a : Array F) :
    tablePoly (fun b : Fin m → Bool => a.getD (cubeIdx b) 0) = nov 0 m (fun j => a.getD j 0) :=
  tablePoly_cube (fun j => a.getD j 0)

/-! ## The Statement's `mulX` and `divX` -/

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

/-- info: 'Membership.Completeness.Novel.X_mul_nov_divX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Novel.X_mul_nov_divX

end
