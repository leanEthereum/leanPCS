-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- formal/legacy/UniSound/UniSound/Ids/WeightMle.lean (`Mle`, `foldAll_prod`, `mle_lin`, `mle_block`) and
-- formal/legacy/UniKeccakSound/UniKeccakSound/IdsW/WeightMle.lean, on `weightAtE`'s contributions (`Pi1.Ids.Weight`).
module

public import Pi1.Ids.Limbs
public import Pi1.Rounds.Mle

@[expose] public section

/-!
# The batch's weights are multilinear

**`Mle V F`**: the fold of `F`'s values on the cube at a point of `V` coordinates is `F` there. A product of affine
factors, one a coordinate, is multilinear (`mle_lin`); so is each term's contribution to `weightAtE`
(`Pi1.Ids.contrib`): a row's eq product (or the ring's weight, a combination of twisted products) on the coordinates
below the column's variables times the column's selectors above them (`mle_row`, `mle_ring`); a `q_flock` slot's
bits, its point's product and `q_flock`'s selectors where its point has at most `q_flock`'s variables
(`mle_slot`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound UniStatement Spec Spec.Pi1 Pi1.Sound.Code Finset

/-! ## Multilinear functions of the batch's point -/

/-- **A multilinear function** on `V` coordinates: its fold at every point of `V` coordinates is its value. -/
def Mle (V : ℕ) (F : List E → E) : Prop :=
  ∀ r : List E, r.length = V → foldAll (fun u ↦ F (bitsE u V)) r 0 = F r

theorem foldAll_congr0 (f g : ℕ → E) (r : List E) (h : ∀ u < 2 ^ r.length, f u = g u) :
    foldAll f r 0 = foldAll g r 0 := by
  rw [foldAll_eq_sum, foldAll_eq_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  simp only [zero_mul, zero_add, h u (Finset.mem_range.mp hu)]

theorem foldAll_add' (f g : ℕ → E) (r : List E) :
    foldAll (fun u ↦ f u + g u) r 0 = foldAll f r 0 + foldAll g r 0 := by
  simp only [foldAll_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

theorem foldAll_mul_left (c : E) (f : ℕ → E) (r : List E) :
    foldAll (fun u ↦ c * f u) r 0 = c * foldAll f r 0 := by
  simp only [foldAll_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by ring

theorem foldAll_zero' (r : List E) : foldAll (fun _ ↦ (0 : E)) r 0 = 0 := by
  simp [foldAll_eq_sum]

theorem bitsE_length' (u V : ℕ) : (bitsE u V).length = V := by simp [bitsE]

theorem Mle.congr {V : ℕ} {F G : List E → E} (hF : Mle V F) (h : ∀ p, p.length = V → F p = G p) :
    Mle V G := by
  intro r hr
  rw [← h r hr, ← hF r hr]
  exact foldAll_congr0 _ _ r fun u _ ↦ (h _ (bitsE_length' u V)).symm

theorem Mle.zero (V : ℕ) : Mle V (fun _ ↦ 0) := fun r _ ↦ foldAll_zero' r

theorem Mle.add {V : ℕ} {F G : List E → E} (hF : Mle V F) (hG : Mle V G) :
    Mle V (fun p ↦ F p + G p) := by
  intro r hr
  show foldAll (fun u ↦ F (bitsE u V) + G (bitsE u V)) r 0 = F r + G r
  rw [foldAll_add' (fun u ↦ F (bitsE u V)) (fun u ↦ G (bitsE u V)), hF r hr, hG r hr]

theorem Mle.const_mul {V : ℕ} {F : List E → E} (c : E) (hF : Mle V F) : Mle V (fun p ↦ c * F p) := by
  intro r hr
  show foldAll (fun u ↦ c * F (bitsE u V)) r 0 = c * F r
  rw [foldAll_mul_left c (fun u ↦ F (bitsE u V)), hF r hr]

theorem Mle.listSum {α : Type} {V : ℕ} (l : List α) (G : α → List E → E) (h : ∀ a ∈ l, Mle V (G a)) :
    Mle V (fun p ↦ (l.map fun a ↦ G a p).sum) := by
  induction l with
  | nil => exact Mle.congr (Mle.zero V) fun p _ ↦ by simp
  | cons a l ih =>
    exact Mle.congr ((h a List.mem_cons_self).add (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)))
      fun p _ ↦ by simp

/-! ## Products of affine factors -/

/-- A number's bit `k`, in `E`. -/
def bitN (u k : ℕ) : E := if u.testBit k then 1 else 0

theorem bitN_zero (k : ℕ) : bitN 0 k = 0 := by simp [bitN]

theorem bitN_two_mul (i k : ℕ) : bitN (2 * i) (k + 1) = bitN i k := by
  have h := testBit_two_mul_add i 0 k (by norm_num)
  rw [add_zero] at h
  simp only [bitN, h]

theorem bitN_two_mul_one (i k : ℕ) : bitN (2 * i + 1) (k + 1) = bitN i k := by
  simp only [bitN, testBit_two_mul_add i 1 k (by norm_num)]

theorem bitN_two_mul_zero (i : ℕ) : bitN (2 * i) 0 = 0 := by
  have h := testBit_two_mul_add_zero i 0 (by norm_num)
  rw [add_zero] at h
  simp [bitN, h]

theorem bitN_two_mul_one_zero (i : ℕ) : bitN (2 * i + 1) 0 = 1 := by
  simp [bitN, testBit_two_mul_add_zero i 1 (by norm_num)]

/-- An affine function of a coordinate (characteristic two). -/
def Aff (φ : E → E) : Prop := ∀ y, φ y = φ 0 + y * (φ 0 + φ 1)

/-- **A product of affine factors is fixed by the fold.** -/
theorem foldAll_prod : ∀ (r : List E) (N : ℕ) (φ : ℕ → E → E) (c : E), (∀ k, Aff (φ k)) →
    foldAll (fun u ↦ c * ∏ k ∈ range N, φ k (bitN u k)) r 0 = c * ∏ k ∈ range N, φ k (r.getD k 0)
  | [], N, φ, c, _ => by
    simp only [foldAll, List.foldl_nil, bitN_zero, List.getD_nil]
  | x :: r, 0, φ, c, hφ => by
    have h := foldAll_prod r 0 φ c hφ
    simp only [Finset.range_zero, Finset.prod_empty, mul_one] at h ⊢
    simp only [foldAll, List.foldl_cons] at h ⊢
    have hT : foldT (fun _ ↦ c) x = fun _ ↦ c := by
      funext i
      simp only [foldT, CharTwo.add_self_eq_zero, mul_zero, add_zero]
    rw [hT]
    exact h
  | x :: r, n + 1, φ, c, hφ => by
    have hT : foldT (fun u ↦ c * ∏ k ∈ range (n + 1), φ k (bitN u k)) x =
        fun i ↦ (c * φ 0 x) * ∏ k ∈ range n, φ (k + 1) (bitN i k) := by
      funext i
      simp only [foldT, Finset.prod_range_succ', bitN_two_mul, bitN_two_mul_one, bitN_two_mul_zero,
        bitN_two_mul_one_zero]
      rw [hφ 0 x]
      ring
    have h := foldAll_prod r n (fun k ↦ φ (k + 1)) (c * φ 0 x) (fun k ↦ hφ (k + 1))
    simp only [foldAll, List.foldl_cons] at h ⊢
    rw [hT, h]
    simp only [Finset.prod_range_succ', List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem bitsE_getD_lt (u V k : ℕ) (hu : u < 2 ^ V) : (bitsE u V).getD k 0 = bitN u k := by
  unfold bitsE bitN
  by_cases hk : k < V
  · simp [List.getD_eq_getElem?_getD, hk]
  · have : u.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [List.getD_eq_getElem?_getD, hk, this]

/-- **A product of affine factors is multilinear.** -/
theorem mle_prod (V N : ℕ) (φ : ℕ → E → E) (hφ : ∀ k, Aff (φ k)) (c : E) :
    Mle V (fun p ↦ c * ∏ k ∈ range N, φ k (p.getD k 0)) := by
  intro r hr
  have h := foldAll_prod r N φ c hφ
  refine Eq.trans (foldAll_congr0 _ (fun u ↦ c * ∏ k ∈ range N, φ k (bitN u k)) r fun u hu ↦ ?_) h
  rw [hr] at hu
  simp only [bitsE_getD_lt u V _ hu]

theorem aff_const (a : E) : Aff fun _ ↦ a := fun y ↦ by
  simp only [CharTwo.add_self_eq_zero, mul_zero, add_zero]

theorem aff_lin (a b : E) : Aff fun y ↦ a + b * y := fun y ↦ by
  linear_combination (-(y * a)) * (CharTwo.two_eq_zero : (2 : E) = 0)

theorem aff_mul_const {φ : E → E} (h : Aff φ) (c : E) : Aff fun y ↦ φ y * c := fun y ↦ by
  beta_reduce; rw [h y]; ring

theorem aff_const_mul {φ : E → E} (h : Aff φ) (c : E) : Aff fun y ↦ c * φ y := fun y ↦ by
  beta_reduce; rw [h y]; ring

/-! ## The contributions' products -/

theorem foldl_mul_range (f : ℕ → E) : ∀ n, (List.range n).foldl (fun a k ↦ a * f k) 1 = ∏ k ∈ range n, f k
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_mul_range f n, Finset.prod_range_succ]
    rfl

theorem bang_eq (p : List E) (k : ℕ) : p[k]! = if k < p.length then p.getD k 0 else default := by
  split_ifs with h
  · rw [getElem!_pos p k h, List.getD_eq_getElem _ _ h]
  · rw [getElem!_neg p k h]

theorem opr_bang (p : List E) (k : ℕ) : (opr p)[k]! = if k < p.length then 1 + p.getD k 0 else default := by
  rw [bang_eq]
  by_cases h : k < p.length
  · simp [opr, h, List.getD_eq_getElem?_getD]
  · simp [opr, h]

theorem zip_prod : ∀ (l1 l2 : List E) (a : E), (l1.zip l2).foldl (fun acc (c, b) ↦ acc * (b + c)) a =
    a * ∏ n ∈ range (min l1.length l2.length), (l2.getD n 0 + l1.getD n 0)
  | [], _, a => by simp
  | _ :: _, [], a => by simp
  | x :: l1, y :: l2, a => by
    rw [List.zip_cons_cons, List.foldl_cons, zip_prod l1 l2]
    simp only [List.length_cons, Nat.add_min_add_right, Finset.prod_range_succ', List.getD_cons_succ,
      List.getD_cons_zero]
    ring

/-- **A selector is a product** over the coordinates from its start. -/
theorem selT_prod (p : List E) (o : ℕ) : ∀ fuel fr N, p.length ≤ fr + fuel → p.length ≤ N →
    selT p fr o fuel = ∏ b ∈ range N,
      (if fr ≤ b ∧ b < p.length then (if o.testBit b then p.getD b 0 else 1 + p.getD b 0) else 1)
  | fuel, fr, N, h1, h2 => by
    by_cases hf : p.length ≤ fr
    · have e : selT p fr o fuel = 1 := by cases fuel <;> simp [selT, hf]
      rw [e]
      exact (Finset.prod_eq_one fun b _ ↦ ite_eq_right (fun h ↦ by omega)).symm
    · obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      have ih := selT_prod p o k (fr + 1) N (by omega) h2
      simp only [selT, ge_iff_le, hf, ↓reduceIte, ih]
      have hfr : fr < N := by omega
      have split : ∀ b, (if fr ≤ b ∧ b < p.length then (if o.testBit b then p.getD b 0 else 1 + p.getD b 0)
          else (1 : E)) = (if b = fr then (if o.testBit fr then p.getD fr 0 else 1 + p.getD fr 0) else 1) *
          (if fr + 1 ≤ b ∧ b < p.length then (if o.testBit b then p.getD b 0 else 1 + p.getD b 0) else 1) := by
        intro b
        by_cases hb : b = fr
        · subst hb; simp [show b < p.length by omega]
        · have hbf : (b = fr) ↔ False := iff_false_intro hb
          by_cases hb2 : fr ≤ b ∧ b < p.length
          · have h3 : (fr + 1 ≤ b ∧ b < p.length) ↔ True := iff_true_intro ⟨by omega, hb2.2⟩
            simp only [iff_true_intro hb2, h3, hbf, ↓reduceIte, one_mul]
          · have h3 : (fr + 1 ≤ b ∧ b < p.length) ↔ False := iff_false_intro fun h ↦ hb2 ⟨by omega, h.2⟩
            simp only [iff_false_intro hb2, h3, hbf, ↓reduceIte, one_mul]
      rw [Finset.prod_congr rfl fun b _ ↦ split b, Finset.prod_mul_distrib, Finset.prod_ite_eq' (range N) fr]
      simp only [Finset.mem_range, hfr, ↓reduceIte, bang_eq, show fr < p.length by omega]

theorem prod_ite_range (N M : ℕ) (f : ℕ → E) (P : ℕ → Prop) [DecidablePred P] (hMN : M ≤ N)
    (hP : ∀ k, P k → k < M) :
    ∏ k ∈ range N, (if P k then f k else 1) = ∏ k ∈ range M, (if P k then f k else 1) := by
  refine (Finset.prod_subset (fun k hk ↦ Finset.mem_range.mpr
    (lt_of_lt_of_le (Finset.mem_range.mp hk) hMN)) fun k _ hk ↦ ?_).symm
  rw [ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (hP k h)) hk]

/-- A selector's factor at coordinate `k`. -/
def selF (len V off k : ℕ) (y : E) : E := if len ≤ k ∧ k < V then (if off.testBit k then y else 1 + y) else 1

theorem aff_selF (len V off k : ℕ) : Aff (selF len V off k) := fun y ↦ by
  unfold selF
  split_ifs
  · ring
  · linear_combination (-y) * (CharTwo.two_eq_zero : (2 : E) = 0)
  · exact (aff_const 1) y

/-- **A row on the coordinates below `len` times a selector above is multilinear.** -/
theorem mle_rowsel (V len off : ℕ) (R : ℕ → E → E) (hR : ∀ k, Aff (R k)) (hV : V ≤ len + 64) :
    Mle V (fun p ↦ (∏ k ∈ range len, R k (p.getD k 0)) * selT p len off 64) := by
  refine Mle.congr (mle_prod V (len + V) (fun k y ↦ (if k < len then R k y else 1) * selF len V off k y)
    (fun k ↦ ?_) 1) fun p hp ↦ ?_
  · by_cases hk : k < len
    · simp only [hk, ↓reduceIte, selF, show ¬ (len ≤ k ∧ k < V) by omega, mul_one]
      exact hR k
    · simp only [hk, ↓reduceIte, one_mul]
      exact aff_selF len V off k
  · rw [one_mul, Finset.prod_mul_distrib, prod_ite_range (len + V) len _ (fun k ↦ k < len) (by omega)
      fun k h ↦ h, selT_prod p off 64 len (len + V) (by omega) (by omega)]
    congr 1
    · exact Finset.prod_congr rfl fun k hk ↦ by simp only [Finset.mem_range.mp hk, ↓reduceIte]
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp only [selF, hp]

end Pi1.Ids

end
