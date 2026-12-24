-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniSound/UniSound/Ids/WeightMle.lean (`Mle`, `foldAll_prod`, `mle_lin`, `mle_block`) and
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/IdsW/WeightMle.lean, on `weightAtE`'s contributions (`Pi1.Ids.Weight`).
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

/-! ## A row's contribution -/

/-- A limb's scale. -/
def limbSc (x : ℕ × ℕ × ℕ) : E := if x.1 = 0 then 1 else limbBasisE[x.1]!

theorem limbVal_eq (r : List E) (L : StackLayout) (col : Column) (x : ℕ × ℕ × ℕ) :
    limbVal r L col x = limbSc x * selT r (lv L col) x.2.2 64 := by
  unfold limbVal limbSc
  split_ifs <;> ring

/-- `1 + p_k` as the point of `V` coordinates reads it. -/
def oprF (V k : ℕ) (y : E) : E := if k < V then 1 + y else default

theorem aff_oprF_add (V k : ℕ) (q : E) : Aff fun y ↦ oprF V k y + q := by
  unfold oprF
  split_ifs
  · intro y; linear_combination (-y - y * q) * (CharTwo.two_eq_zero : (2 : E) = 0)
  · exact aff_const _

theorem opr_bang_V {V : ℕ} {p : List E} (hp : p.length = V) (k : ℕ) : (opr p)[k]! = oprF V k (p.getD k 0) := by
  rw [opr_bang, hp]; rfl

theorem rowProd_eq {V : ℕ} {p : List E} (hp : p.length = V) (Q : List E) (len : ℕ) :
    rowProd p Q len = ∏ k ∈ range len, (oprF V k (p.getD k 0) + Q[k]!) := by
  unfold rowProd
  rw [foldl_mul_range (fun k ↦ (opr p)[k]! + Q[k]!)]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [opr_bang_V hp]

/-- **A selector-weighted sum is multilinear** where each limb's row-times-selector is. -/
theorem mle_limbs (V : ℕ) (L : StackLayout) (col : Column) (c : E) (Rw : List E → E)
    (h : ∀ off, Mle V (fun p ↦ Rw p * selT p (lv L col) off 64)) :
    Mle V (fun p ↦ Rw p * (c * partSum p L col)) := by
  refine Mle.congr (Mle.listSum (L.limbs col) (fun x p ↦ (c * limbSc x) * (Rw p * selT p (lv L col) x.2.2 64))
    fun x _ ↦ (h x.2.2).const_mul _) fun p _ ↦ ?_
  simp only [partSum, limbVal_eq, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun x _ ↦ by ring)

/-- **An untwisted or twisted row's contribution** (not the ring's) is multilinear. -/
theorem mle_row (V : ℕ) (hV : V ≤ 64) (L : StackLayout) (rm : List E) (col : Column) (pt : List E) (tw : ℕ)
    (htw : tw ≠ ringTwist) (c : E) :
    Mle V (fun p ↦ rowVal p rm pt (lv L col) tw * (c * partSum p L col)) := by
  refine mle_limbs V L col c _ fun off ↦ ?_
  refine Mle.congr (mle_rowsel V (lv L col) off (fun k y ↦ oprF V k y + (sqIter tw pt)[k]!)
    (fun k ↦ aff_oprF_add V k _) (by omega)) fun p hp ↦ ?_
  simp only [rowVal, htw, ↓reduceIte, rowProd_eq hp]

/-! ## The ring's contribution -/

/-- `ring_weight`'s twisted products, step `k`. -/
def rwStep1 (onePlusR : List E) : List E × Array E → ℕ → List E × Array E
  | (chain, g), k =>
    let chain := if k > 0 then chain.map fun c ↦ c * c else chain
    (chain, g.push ((chain.zip onePlusR).foldl (fun acc (c, a) ↦ acc * (a + c)) 1))

/-- `ring_weight`'s stage step. -/
def rwInner (step : ℕ) : E × Array E → ℕ → E × Array E
  | (power, g), kk =>
    let k := kk * (2 * step)
    let power := if k > 0 then Tower.frob power (2 * step) else power
    (power, g.set! k (g.getD k 0 + power * g.getD (k + step) 0))

/-- `ring_weight`'s stage `j`. -/
def rwStage (map : List E) (g : Array E) (j : ℕ) : Array E :=
  let step := 2 ^ j
  let (_, g) := (List.range (Tower.kBits / (2 * step))).foldl (rwInner step) (map.getD j 0, g)
  g

/-- `ring_weight`, by its steps. -/
def ringW (point onePlusR map : List E) : E :=
  let (_, g) := (List.range Tower.kBits).foldl (rwStep1 onePlusR) (point, (#[] : Array E))
  let g := (List.range Tower.stages).foldl (rwStage map) g
  g.getD 0 0

theorem ringWeightE_eq (point onePlusR map : List E) : Tower.ringWeightE point onePlusR map = ringW point onePlusR map :=
  rfl

/-- **Entries multilinear times `S`**, of a size independent of the point. -/
def Good (V : ℕ) (S : List E → E) (G : List E → Array E) : Prop :=
  (∀ p q, (G p).size = (G q).size) ∧ ∀ i, Mle V (fun p ↦ (G p).getD i 0 * S p)

theorem getD_set! (arr : Array E) (k i : ℕ) (v : E) :
    (arr.set! k v).getD i 0 = if i = k ∧ k < arr.size then v else arr.getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h1 : k = i
  · subst h1
    by_cases h2 : k < arr.size
    · simp [h2]
    · simp [h2]
  · simp [h1, Ne.symm h1]

theorem getD_push (arr : Array E) (i : ℕ) (v : E) :
    (arr.push v).getD i 0 = if i = arr.size then v else arr.getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split_ifs <;> rfl

theorem Good.congr {V : ℕ} {S : List E → E} {G G' : List E → Array E} (h : Good V S G) (e : ∀ p, G' p = G p) :
    Good V S G' :=
  ⟨fun p q ↦ by rw [e, e]; exact h.1 p q, fun i ↦ Mle.congr (h.2 i) fun p _ ↦ by rw [e]⟩

theorem Good.set {V : ℕ} {S : List E → E} {G : List E → Array E} (hG : Good V S G) (k step : ℕ) (pw : E) :
    Good V S (fun p ↦ (G p).set! k ((G p).getD k 0 + pw * (G p).getD (k + step) 0)) := by
  refine ⟨fun p q ↦ by simp [hG.1 p q], fun i ↦ ?_⟩
  obtain ⟨q0⟩ : Nonempty (List E) := ⟨[]⟩
  by_cases h : i = k ∧ k < (G q0).size
  · refine Mle.congr ((hG.2 k).add ((hG.2 (k + step)).const_mul pw)) fun p _ ↦ ?_
    rw [getD_set!, ite_eq_left (show i = k ∧ k < (G p).size from ⟨h.1, by rw [hG.1 p q0]; exact h.2⟩)]
    ring
  · refine Mle.congr (hG.2 i) fun p _ ↦ ?_
    rw [getD_set!, ite_eq_right (show ¬ (i = k ∧ k < (G p).size) from
      fun h' ↦ h ⟨h'.1, by rw [← hG.1 p q0]; exact h'.2⟩)]

theorem good_inner {V : ℕ} {S : List E → E} (step : ℕ) : ∀ (l : List ℕ) (pw : E) (G : List E → Array E),
    Good V S G → (∃ pw', ∀ p, (l.foldl (rwInner step) (pw, G p)).1 = pw') ∧
      Good V S (fun p ↦ (l.foldl (rwInner step) (pw, G p)).2)
  | [], pw, _, hG => ⟨⟨pw, fun _ ↦ rfl⟩, hG⟩
  | kk :: l, pw, G, hG =>
    good_inner step l (if kk * (2 * step) > 0 then Tower.frob pw (2 * step) else pw)
      (fun p ↦ (G p).set! (kk * (2 * step)) ((G p).getD (kk * (2 * step)) 0 +
        (if kk * (2 * step) > 0 then Tower.frob pw (2 * step) else pw) * (G p).getD (kk * (2 * step) + step) 0))
      (hG.set _ _ _)

theorem good_stages {V : ℕ} {S : List E → E} (map : List E) : ∀ (l : List ℕ) (G : List E → Array E),
    Good V S G → Good V S (fun p ↦ l.foldl (rwStage map) (G p))
  | [], G, hG => hG
  | j :: l, G, hG => by
    refine good_stages map l _ ?_
    refine (good_inner (V := V) (S := S) (2 ^ j) (List.range (Tower.kBits / (2 * 2 ^ j))) (map.getD j 0) G
      hG).2.congr fun p ↦ ?_
    simp only [rwStage]

theorem good_step1 {V : ℕ} {S : List E → E} (opr' : List E → List E)
    (hnew : ∀ ch : List E, Mle V (fun p ↦ (ch.zip (opr' p)).foldl (fun acc (c, a) ↦ acc * (a + c)) 1 * S p)) :
    ∀ (l : List ℕ) (ch : List E) (G : List E → Array E), Good V S G →
      (∃ ch', ∀ p, (l.foldl (rwStep1 (opr' p)) (ch, G p)).1 = ch') ∧
        Good V S (fun p ↦ (l.foldl (rwStep1 (opr' p)) (ch, G p)).2)
  | [], ch, G, hG => ⟨⟨ch, fun _ ↦ rfl⟩, hG⟩
  | k :: l, ch, G, hG => by
    let ch1 := if k > 0 then ch.map fun c ↦ c * c else ch
    have hG1 : Good V S (fun p ↦ (G p).push ((ch1.zip (opr' p)).foldl (fun acc (c, a) ↦ acc * (a + c)) 1)) := by
      refine ⟨fun p q ↦ by simp [hG.1 p q], fun i ↦ ?_⟩
      obtain ⟨q0⟩ : Nonempty (List E) := ⟨[]⟩
      by_cases h : i = (G q0).size
      · refine Mle.congr (hnew ch1) fun p _ ↦ ?_
        rw [getD_push, ite_eq_left (show i = (G p).size by rw [hG.1 p q0]; exact h)]
      · refine Mle.congr (hG.2 i) fun p _ ↦ ?_
        rw [getD_push, ite_eq_right (show ¬ i = (G p).size by rw [hG.1 p q0]; exact h)]
    exact good_step1 opr' hnew l ch1 _ hG1

theorem getD_take_opr {V : ℕ} {p : List E} (hp : p.length = V) (len k : ℕ) (hk : k < min len V) :
    ((opr p).take len).getD k 0 = 1 + p.getD k 0 := by
  have h1 : k < p.length := by omega
  simp [opr, List.getD_eq_getElem?_getD, show k < len by omega, h1]

/-- **The ring's weight times a selector above** is multilinear. -/
theorem mle_ringsel (V len off : ℕ) (hV : V ≤ len + 64) (pt rm : List E) :
    Mle V (fun p ↦ Tower.ringWeightE (pt.take len) ((opr p).take len) rm * selT p len off 64) := by
  have hnew : ∀ ch : List E, Mle V (fun p ↦ (ch.zip ((opr p).take len)).foldl (fun acc (c, a) ↦ acc * (a + c)) 1 *
      selT p len off 64) := by
    intro ch
    refine Mle.congr (mle_rowsel V len off
      (fun k y ↦ if k < min ch.length (min len V) then 1 + y + ch.getD k 0 else 1) (fun k ↦ ?_) hV) fun p hp ↦ ?_
    · by_cases hk : k < min ch.length (min len V)
      · simp only [hk, ↓reduceIte]
        exact fun y ↦ by linear_combination (-y - y * ch.getD k 0) * (CharTwo.two_eq_zero : (2 : E) = 0)
      · simp only [hk, ↓reduceIte]; exact aff_const 1
    · rw [zip_prod, one_mul]
      congr 1
      have hl : ((opr p).take len).length = min len V := by simp [opr, hp]
      rw [hl, prod_ite_range len (min ch.length (min len V)) _ (fun k ↦ k < min ch.length (min len V)) (by omega)
        fun k h ↦ h]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      rw [ite_eq_left hk', getD_take_opr hp len k (by omega)]
  have hG0 : Good V (fun p ↦ selT p len off 64) (fun _ ↦ (#[] : Array E)) :=
    ⟨fun _ _ ↦ rfl, fun i ↦ Mle.congr (Mle.zero V) fun p _ ↦ by simp⟩
  obtain ⟨-, h1⟩ := good_step1 (fun p ↦ (opr p).take len) hnew (List.range Tower.kBits) (pt.take len) _ hG0
  have h2 := good_stages rm (List.range Tower.stages) _ h1
  refine Mle.congr (h2.2 0) fun p _ ↦ ?_
  rw [ringWeightE_eq]
  simp only [ringW]

/-- **The ring's contribution** is multilinear. -/
theorem mle_ring (V : ℕ) (hV : V ≤ 64) (L : StackLayout) (rm : List E) (col : Column) (pt : List E) (c : E) :
    Mle V (fun p ↦ rowVal p rm pt (lv L col) ringTwist * (c * partSum p L col)) := by
  refine mle_limbs V L col c _ fun off ↦ ?_
  refine Mle.congr (mle_ringsel V (lv L col) off (by omega) pt rm) fun p _ ↦ ?_
  simp only [rowVal, ↓reduceIte]

/-! ## A slot's contribution -/

/-- `p_k` as the point of `V` coordinates reads it. -/
def bangF (V k : ℕ) (y : E) : E := if k < V then y else default

/-- A slot's row factor: its bits below `sb`, its point's from `sb`. -/
def slotR (V j sb : ℕ) (P : List E) (k : ℕ) (y : E) : E :=
  if k < sb then (if j.testBit k then bangF V k y else oprF V k y)
  else if k - sb < min P.length (V - sb) then 1 + y + P.getD (k - sb) 0 else 1

theorem aff_slotR (V j sb : ℕ) (P : List E) (k : ℕ) : Aff (slotR V j sb P k) := by
  unfold slotR bangF oprF
  intro y
  split_ifs
  · ring
  · exact aff_const _ y
  · linear_combination (-y) * (CharTwo.two_eq_zero : (2 : E) = 0)
  · exact aff_const _ y
  · linear_combination (-y - y * P.getD (k - sb) 0) * (CharTwo.two_eq_zero : (2 : E) = 0)
  · exact aff_const _ y

theorem bitsV_eq {V : ℕ} {p : List E} (hp : p.length = V) (j sb : ℕ) :
    bitsV p j sb = ∏ k ∈ range sb, (if j.testBit k then bangF V k (p.getD k 0) else oprF V k (p.getD k 0)) := by
  unfold bitsV
  rw [foldl_mul_range (fun b ↦ if j.testBit b then p[b]! else (opr p)[b]!)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [bang_eq, opr_bang_V hp, hp]
  rfl

theorem getD_drop_opr {V : ℕ} {p : List E} (hp : p.length = V) (sb n : ℕ) (hn : n < V - sb) :
    ((opr p).drop sb).getD n 0 = 1 + p.getD (sb + n) 0 := by
  have h1 : sb + n < p.length := by omega
  simp [opr, List.getD_eq_getElem?_getD, h1]

theorem rowFromProd_eq {V : ℕ} {p : List E} (hp : p.length = V) (P : List E) (sb : ℕ) :
    rowFromProd p P sb = ∏ n ∈ range (min P.length (V - sb)), (1 + p.getD (sb + n) 0 + P.getD n 0) := by
  unfold rowFromProd
  rw [zip_prod, one_mul]
  have hl : ((opr p).drop sb).length = V - sb := by simp [opr, hp]
  rw [hl]
  exact Finset.prod_congr rfl fun n hn ↦ by
    rw [getD_drop_opr hp sb n (by have := Finset.mem_range.mp hn; omega)]

/-- **A slot's contribution** is multilinear where its point has at most `q_flock`'s variables. -/
theorem mle_slot (V : ℕ) (hV : V ≤ 64) (L : StackLayout) (j : ℕ) (P : List E) (hP : P.length ≤ lv L .qflock)
    (c : E) :
    Mle V (fun p ↦ slotG p L P * (c * bitsV p j (lv L .qflock - P.length))) := by
  set qv := lv L .qflock with hqv
  set sb := qv - P.length with hsb
  have hmle := mle_limbs V L .qflock c (fun p ↦ bitsV p j sb * rowFromProd p P sb) fun off ↦
    Mle.congr (mle_rowsel V qv off (slotR V j sb P) (aff_slotR V j sb P) (by omega)) fun p hp ↦ by
      congr 1
      have hq : qv = sb + P.length := by omega
      rw [hq, Finset.prod_range_add, bitsV_eq hp, rowFromProd_eq hp]
      congr 1
      · exact Finset.prod_congr rfl fun k hk ↦ by
          simp only [slotR, Finset.mem_range.mp hk, ↓reduceIte]
      · have e : ∏ n ∈ range (min P.length (V - sb)), (1 + p.getD (sb + n) 0 + P.getD n 0) =
            ∏ n ∈ range P.length, (if n < min P.length (V - sb) then 1 + p.getD (sb + n) 0 + P.getD n 0 else 1) := by
          rw [prod_ite_range P.length (min P.length (V - sb)) (fun n ↦ 1 + p.getD (sb + n) 0 + P.getD n 0)
            (fun n ↦ n < min P.length (V - sb)) (by omega) fun n h ↦ h]
          exact Finset.prod_congr rfl fun n hn ↦ (ite_eq_left (Finset.mem_range.mp hn)).symm
        rw [e]
        refine Finset.prod_congr rfl fun n _ ↦ ?_
        simp only [slotR, show ¬ sb + n < sb by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  refine Mle.congr hmle fun p _ ↦ ?_
  simp only [slotG]
  ring

/-- **A term's contribution is multilinear**, a slot's where its point has at most `q_flock`'s variables. -/
theorem mle_contrib (V : ℕ) (hV : V ≤ 64) (L : StackLayout) (rm : List E) (col : Column) (pt : List E) (tw : ℕ)
    (c : E) (hslot : ∀ j, col = .qflockSlot j → pt.length ≤ lv L .qflock) :
    Mle V (fun p ↦ contrib p rm L col pt tw c) := by
  by_cases hs : ∃ j, col = .qflockSlot j
  · obtain ⟨j, rfl⟩ := hs
    exact mle_slot V hV L j pt (hslot j rfl) c
  · have hcol : ∀ j, col ≠ .qflockSlot j := fun j h ↦ hs ⟨j, h⟩
    refine Mle.congr (?_ : Mle V (fun p ↦ rowVal p rm pt (lv L col) tw * (c * partSum p L col)))
      fun p _ ↦ (contrib_row p rm L col pt tw c hcol).symm
    by_cases htw : tw = ringTwist
    · subst htw; exact mle_ring V hV L rm col pt c
    · exact mle_row V hV L rm col pt tw htw c

/-! ## A claim's weight -/

/-- **A claim's weight is multilinear** in the batch's point, where its slots' points have at most `q_flock`'s
variables. -/
theorem mle_weightAt (V : ℕ) (hV : V ≤ 64) (claim : Combined E) (L : StackLayout) (hL : LimbsSmall L)
    (rm : List E) (hslot : ∀ tm ∈ claim.terms, ∀ j, tm.1 = .qflockSlot j →
      (claim.points.getD tm.2.1 []).length ≤ lv L .qflock) :
    Mle V (fun p ↦ weightAtE claim L p 0 rm) :=
  Mle.congr (Mle.listSum claim.terms
    (fun tm p ↦ contrib p rm L tm.1 (claim.points.getD tm.2.1 []) tm.2.2.1 tm.2.2.2)
    fun tm htm ↦ mle_contrib V hV L rm tm.1 _ tm.2.2.1 tm.2.2.2 (hslot tm htm))
    fun p hp ↦ (weightAtE_eq claim L p 0 rm (by omega) hL).symm

/-- **The slots' points are short**: in a commitment's combined claim, off `Z_bad`'s roots, every `q_flock` slot's
point has at most `q_flock`'s variables (legacy `y_selfK`, `relsAtK_kinds`: the slots are at `y(t)`, its own merged
point). -/
def SlotsShort (D : Dep) : Prop :=
  ∀ s ch fd t vals ρ c, CountsFit D.shape s.2 → FlockGood D.κ fd → (zb D fd).eval t ≠ 0 →
    ∀ tm ∈ (combAt D s ch fd t vals ρ c).terms, ∀ j, tm.1 = .qflockSlot j →
      ((combAt D s ch fd t vals ρ c).points.getD tm.2.1 []).length ≤ lv (layoutOf D.shape c) .qflock

/-- **`weightMle`** from the batch's variables and the slots' points. -/
theorem weightMle_of (D : Dep) (hV : batchV D.shape ≤ 64) (hS : SlotsShort D) (s : St4) (ch : List E)
    (fd : Done) (t : E) (vals : List E) (ρ : E) (r : List E) (c : Commitment) (hc : CountsFit D.shape s.2)
    (hf : FlockGood D.κ fd) (hz : (zb D fd).eval t ≠ 0) (hr : r.length = batchV D.shape) :
    foldAll (fun u ↦ weightAtE (combAt D s ch fd t vals ρ c) (layoutOf D.shape c) (bitsE u (batchV D.shape)) 0
      (ringMapAt D.κ fd)) r 0 =
      weightAtE (combAt D s ch fd t vals ρ c) (layoutOf D.shape c) r 0 (ringMapAt D.κ fd) :=
  mle_weightAt _ hV _ _ (limbsSmall_of D.shape hV c) _ (hS s ch fd t vals ρ c hc hf hz) r hr

/-- info: 'Pi1.Ids.weightMle_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Ids.weightMle_of

end Pi1.Ids

end
