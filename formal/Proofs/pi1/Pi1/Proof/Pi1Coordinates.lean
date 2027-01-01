module

public import Pi1.Proof.Parts.Front
public import Pi1.Proof.CopyPoly
public import Pi1.Proof.Dual
public import Mathlib.Data.Matrix.Mul

/-!
# The coordinates `y_l` on `V_r`

`functionals r` runs Gauss and Jordan on `[M | I]` with the Moore matrix `M[j][m] = β_j^(2^m)`. Each step keeps the
left half of each row equal to its right half times `M` and keeps the left half injective (`Eliminated.step`). So the
right half `A` ends with `A M = I` and thus `M A = I` (`moore_mul_inverse`). Each `y_l` is additive, so
`y_l(ω_i) = i_l` on `V_r` (`coordinatesAt_tag`), and a column of values reads its word `i` at `ω_i` (`valuesAt_tag`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement LeanPcs.Field Finset Polynomial
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-! ## Arrays -/

section Arrays

variable {α β γ : Type} [Inhabited α] [Inhabited β] [Inhabited γ]

theorem getElem!_swapIfInBounds (xs : Array α) {i j k : ℕ} (hi : i < xs.size) (hj : j < xs.size)
    (hk : k < xs.size) : (xs.swapIfInBounds i j)[k]! = xs[Equiv.swap i j k]! := by
  rw [getElem!_pos (xs.swapIfInBounds i j) k (by simpa using hk), Array.getElem_swapIfInBounds,
    Equiv.swap_apply_def]
  split_ifs <;> simp_all [getElem!_pos]

theorem getElem!_mapIdx (xs : Array α) (f : ℕ → α → β) {i : ℕ} (hi : i < xs.size) :
    (xs.mapIdx f)[i]! = f i xs[i]! := by
  rw [getElem!_pos (xs.mapIdx f) i (by simpa using hi), Array.getElem_mapIdx, getElem!_pos xs i hi]

theorem getElem!_map (xs : Array α) (f : α → β) {i : ℕ} (hi : i < xs.size) : (xs.map f)[i]! = f xs[i]! := by
  rw [getElem!_pos (xs.map f) i (by simpa using hi), Array.getElem_map, getElem!_pos xs i hi]

theorem getElem!_zipWith (xs : Array α) (ys : Array β) (f : α → β → γ) {i : ℕ} (hx : i < xs.size)
    (hy : i < ys.size) : (xs.zipWith f ys)[i]! = f xs[i]! ys[i]! := by
  rw [getElem!_pos (xs.zipWith f ys) i (by simp [hx, hy]), Array.getElem_zipWith, getElem!_pos xs i hx,
    getElem!_pos ys i hy]

end Arrays

/-! ## The Moore matrix -/

variable {r : ℕ}

/-- `ω_i = Σ_(bit k of i) β_k`. -/
theorem ofK_tag_eq_sum (i : ℕ) : ofK (tag i) = ∑ k ∈ range 36, if i.testBit k then ofK (tag (2 ^ k)) else 0 := by
  rw [ofK_tag, Base.Heap.omega]
  exact sum_congr rfl fun k hk ↦ by
    rw [ofK_tag, Base.Heap.omega_two_pow _ (show k < Spec.Pi2.extBasis from mem_range.mp hk)]

/-- A linearized polynomial `Σ_m a_m x^(2^m)` at `ω_i` is its sum at the `β_k` of the bits of `i`. -/
theorem linearized_tag (a : ℕ → E) (n i : ℕ) : ∑ m ∈ range n, a m * ofK (tag i) ^ 2 ^ m =
    ∑ k ∈ range 36, if i.testBit k then ∑ m ∈ range n, a m * ofK (tag (2 ^ k)) ^ 2 ^ m else 0 := by
  simp only [ofK_tag_eq_sum i, sum_pow_char_pow 2, ite_pow, zero_pow (Nat.two_pow_pos _).ne', mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ by split_ifs <;> simp only [mul_zero, sum_const_zero]

theorem lt_of_testBit_of_lt {i k : ℕ} (hi : i < 2 ^ r) (hk : i.testBit k) : k < r :=
  (Nat.pow_lt_pow_iff_right one_lt_two).mp ((Nat.ge_two_pow_of_testBit hk).trans_lt hi)

/-- **The Moore matrix is injective.** If `Σ_(m<r) β_j^(2^m) x_m = 0` for all `j < r`, then `Σ_m x_m X^(2^m)` has
the `2^r` roots `ω_i` and degree below `2^r`, so `x = 0`. -/
theorem moore_injective (hr : r ≤ 36) (x : ℕ → K) (hx : ∀ j < r, ∑ m ∈ range r, tag (2 ^ j) ^ 2 ^ m * x m = 0) :
    ∀ m < r, x m = 0 := by
  intro m hm
  set P : E[X] := ∑ c ∈ range r, C (ofK (x c)) * X ^ 2 ^ c
  have hroot : ∀ i < 2 ^ r, P.eval (ofK (tag i)) = 0 := fun i hi ↦ by
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [linearized_tag]
    refine sum_eq_zero fun k _ ↦ ?_
    split_ifs with hk
    · simp only [← ofK_pow, ← ofK_mul, ← ofK_sum, mul_comm (x _)]
      rw [hx k (lt_of_testBit_of_lt hi hk), ofK_zero]
    · rfl
  have hdeg : P.natDegree < 2 ^ r := (natDegree_sum_le_of_forall_le _ _ (n := 2 ^ (r - 1)) fun c hc ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right two_pos (by simp at hc; omega))).trans_lt
      (Nat.pow_lt_pow_right one_lt_two (by omega))
  have hP := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P ((range (2 ^ r)).image fun i ↦ ofK (tag i))
    (by simpa using hroot) (by rwa [card_image_of_injOn (injOn_tag hr), card_range])
  have h := congrArg (fun p : E[X] ↦ p.coeff (2 ^ m)) hP
  simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero, (Nat.pow_right_injective le_rfl).eq_iff] at h
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr hm)] at h
  exact ofK_injective (by rw [h, ofK_zero])

/-! ## Gauss and Jordan -/

/-- The start `[M | I]` of `functionals r`. -/
def mooreRows (r : ℕ) : Array (Array K) := ((List.range r).map fun j ↦
    ((List.range r).map fun m ↦ K.powTwoPow (tag (2 ^ j)) m).toArray ++
      ((List.range r).map fun c ↦ if c = j then (1 : K) else 0).toArray).toArray

/-- The step of `functionals r` that makes `column` a unit column. -/
def eliminateColumn (r : ℕ) (rows : Array (Array K)) (column : ℕ) : Array (Array K) :=
  let pivot := ((List.range' column (r - column)).find? fun i ↦ (rows[i]!)[column]! ≠ (0 : K)).getD column
  let rows := rows.swapIfInBounds column pivot
  let inverse := (rows[column]!)[column]!⁻¹
  let pivotRow := rows[column]!.map (· * inverse)
  rows.mapIdx fun i row ↦
    if i = column then pivotRow
    else
      let factor := row[column]!
      row.zipWith (fun x p ↦ x + factor * p) pivotRow

theorem functionals_eq (r : ℕ) : functionals r = (List.range r).map fun l ↦ (List.range r).map fun m ↦
    (((List.range r).foldl (eliminateColumn r) (mooreRows r))[m]!)[r + l]! :=
  rfl

/-- The rows after `column` steps. Each row has `2r` entries, its left half is its right half times `M`, the left
halves are injective, and the columns below `column` are unit columns. -/
structure Eliminated (r column : ℕ) (rows : Array (Array K)) : Prop where
  size : rows.size = r
  width : ∀ i < r, (rows[i]!).size = r + r
  moore : ∀ i < r, ∀ c < r, (rows[i]!)[c]! = ∑ k ∈ range r, (rows[i]!)[r + k]! * tag (2 ^ k) ^ 2 ^ c
  injective : ∀ x : ℕ → K, (∀ i < r, ∑ c ∈ range r, (rows[i]!)[c]! * x c = 0) → ∀ c < r, x c = 0
  unit : ∀ i < r, ∀ c < column, (rows[i]!)[c]! = if i = c then 1 else 0

theorem swap_lt_of_lt {column p j : ℕ} (hc : column < r) (hp : p < r) (hj : j < r) : Equiv.swap column p j < r := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

variable {column : ℕ} {rows : Array (Array K)}

theorem eliminateColumn_row {p : ℕ} (hsize : rows.size = r) (hc : column < r) (hp : p < r)
    (hpivot : ((List.range' column (r - column)).find? fun i ↦ (rows[i]!)[column]! ≠ (0 : K)).getD column = p)
    {i : ℕ} (hi : i < r) :
    (eliminateColumn r rows column)[i]! =
      let q := Equiv.swap column p
      let pivotRow := (rows[p]!).map (· * ((rows[p]!)[column]!)⁻¹)
      if i = column then pivotRow
      else (rows[q i]!).zipWith (fun x y ↦ x + (rows[q i]!)[column]! * y) pivotRow := by
  simp only [eliminateColumn, hpivot]
  rw [getElem!_mapIdx _ _ (by simpa [hsize] using hi), getElem!_swapIfInBounds _ (by omega) (by omega) (by omega),
    getElem!_swapIfInBounds _ (by omega) (by omega) (by omega), Equiv.swap_apply_left]

theorem eliminateColumn_entry {p : ℕ} (hsize : rows.size = r) (hwidth : ∀ i < r, (rows[i]!).size = r + r)
    (hc : column < r) (hp : p < r)
    (hpivot : ((List.range' column (r - column)).find? fun i ↦ (rows[i]!)[column]! ≠ (0 : K)).getD column = p)
    {i x : ℕ} (hi : i < r) (hx : x < r + r) :
    ((eliminateColumn r rows column)[i]!).size = r + r ∧ ((eliminateColumn r rows column)[i]!)[x]! =
      if i = column then (rows[p]!)[x]! * ((rows[p]!)[column]!)⁻¹
      else (rows[Equiv.swap column p i]!)[x]! + (rows[Equiv.swap column p i]!)[column]! *
        ((rows[p]!)[x]! * ((rows[p]!)[column]!)⁻¹) := by
  have hq := hwidth _ (swap_lt_of_lt hc hp hi)
  rw [eliminateColumn_row hsize hc hp hpivot hi]
  split_ifs
  · simp only [Array.size_map, hwidth p hp, getElem!_map _ _ (hwidth p hp ▸ hx), and_self]
  · simp only [Array.size_zipWith, Array.size_map, hq, hwidth p hp, min_self, true_and]
    rw [getElem!_zipWith _ _ _ (hq ▸ hx) (by simpa [hwidth p hp] using hx), getElem!_map _ _ (hwidth p hp ▸ hx)]

/-- A pivot exists in column `column` at or below row `column`, and the search finds one. -/
theorem Eliminated.pivot (h : Eliminated r column rows) (hc : column < r) : ∃ p, column ≤ p ∧ p < r ∧
    (rows[p]!)[column]! ≠ 0 ∧
      ((List.range' column (r - column)).find? fun i ↦ (rows[i]!)[column]! ≠ (0 : K)).getD column = p := by
  have hne : ∃ p, column ≤ p ∧ p < r ∧ (rows[p]!)[column]! ≠ 0 := by
    by_contra hall
    push Not at hall
    have hx := h.injective (fun c ↦ if c < column then (rows[c]!)[column]! else if c = column then 1 else 0)
      (fun i hi ↦ ?_) column hc
    · simp only [lt_irrefl, ↓reduceIte, one_ne_zero] at hx
    by_cases hic : i < column
    · rw [sum_eq_add_of_mem i column (mem_range.mpr hi) (mem_range.mpr hc) (by omega) fun c hc' hne ↦ ?_]
      · simp only [h.unit i hi i hic, hic, lt_irrefl, ↓reduceIte, one_mul, mul_one, CharTwo.add_self_eq_zero]
      · by_cases h1 : c < column
        · rw [ite_eq_left h1, h.unit i hi c h1, ite_eq_right (Ne.symm hne.1), zero_mul]
        · rw [ite_eq_right h1, ite_eq_right hne.2, mul_zero]
    · rw [sum_eq_single column (fun c _ hne ↦ ?_) (fun h' ↦ absurd (mem_range.mpr hc) h')]
      · simp only [lt_irrefl, ↓reduceIte, mul_one, hall i (by omega) hi]
      · split_ifs with h1
        · rw [h.unit i hi c h1, ite_eq_right (by omega), zero_mul]
        · rw [mul_zero]
  obtain ⟨p, hcp, hpr, hp0⟩ := hne
  cases hfind : (List.range' column (r - column)).find? fun i ↦ (rows[i]!)[column]! ≠ (0 : K) with
  | none =>
    rw [List.find?_eq_none] at hfind
    exact absurd (hfind p (List.mem_range'_1.mpr ⟨hcp, by omega⟩)) (by simpa using hp0)
  | some q =>
    have hq := List.mem_range'_1.mp (List.mem_of_find?_eq_some hfind)
    exact ⟨q, hq.1, by omega, by simpa using List.find?_some hfind, rfl⟩

/-- **A step of Gauss and Jordan** keeps the invariant and adds the unit column `column`. -/
theorem Eliminated.step (h : Eliminated r column rows) (hc : column < r) :
    Eliminated r (column + 1) (eliminateColumn r rows column) := by
  obtain ⟨p, hcp, hpr, hp0, hpivot⟩ := h.pivot hc
  have he := fun {i x : ℕ} (hi : i < r) (hx : x < r + r) ↦
    eliminateColumn_entry h.size h.width hc hpr hpivot hi hx
  have hq := fun {i : ℕ} (hi : i < r) ↦ swap_lt_of_lt (j := i) hc hpr hi
  refine ⟨by simp only [eliminateColumn, Array.size_mapIdx, Array.size_swapIfInBounds, h.size],
    fun i hi ↦ (he hi (x := 0) (by omega)).1, fun i hi c hc' ↦ ?_, fun x hx c hc' ↦ ?_, fun i hi c hc' ↦ ?_⟩
  · rw [(he hi (by omega)).2, sum_congr rfl fun k hk ↦ by rw [(he hi (by simp at hk; omega)).2]]
    split_ifs
    · rw [h.moore p hpr c hc', sum_mul]
      exact sum_congr rfl fun k _ ↦ by ring
    · rw [h.moore _ (hq hi) c hc', h.moore p hpr c hc', sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ ↦ by ring
  · have hs : ∀ i < r, ∑ c ∈ range r, ((eliminateColumn r rows column)[i]!)[c]! * x c =
        if i = column then ((rows[p]!)[column]!)⁻¹ * ∑ c ∈ range r, (rows[p]!)[c]! * x c
        else ∑ c ∈ range r, (rows[Equiv.swap column p i]!)[c]! * x c + (rows[Equiv.swap column p i]!)[column]! *
          ((rows[p]!)[column]!)⁻¹ * ∑ c ∈ range r, (rows[p]!)[c]! * x c := fun i hi ↦ by
      rw [sum_congr rfl fun c hc ↦ by rw [(he hi (by simp at hc; omega)).2]]
      split_ifs
      · rw [mul_sum]
        exact sum_congr rfl fun c _ ↦ by ring
      · rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun c _ ↦ by ring
    have hsp : ∑ c ∈ range r, (rows[p]!)[c]! * x c = 0 := by
      have := hx column hc
      rwa [hs column hc, ite_eq_left rfl, mul_eq_zero, or_iff_right (inv_ne_zero hp0)] at this
    refine h.injective x (fun j hj ↦ ?_) c hc'
    by_cases hjp : j = p
    · rw [hjp, hsp]
    have hqj : Equiv.swap column p j ≠ column := fun h' ↦
      hjp (by rwa [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h')
    have := hx _ (hq hj)
    rwa [hs _ (hq hj), ite_eq_right hqj, Equiv.swap_apply_self, hsp, mul_zero, add_zero] at this
  · rw [(he hi (by omega)).2]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hlt | rfl
    · have hqc : Equiv.swap column p i = c ↔ i = c := by
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne (x := c) (by omega) (by omega)]
      rw [h.unit p hpr c hlt, h.unit _ (hq hi) c hlt, ite_eq_right (show p ≠ c by omega), zero_mul, mul_zero,
        add_zero]
      simp only [hqc]
      split_ifs <;> first | rfl | omega
    · rw [mul_inv_cancel₀ hp0, mul_one, CharTwo.add_self_eq_zero]

theorem mooreRows_entry {i x : ℕ} (hi : i < r) (hx : x < r) : ((mooreRows r)[i]!).size = r + r ∧
    ((mooreRows r)[i]!)[x]! = tag (2 ^ i) ^ 2 ^ x ∧ ((mooreRows r)[i]!)[r + x]! = if x = i then 1 else 0 := by
  have hrow : (mooreRows r)[i]! = ((List.range r).map fun m ↦ K.powTwoPow (tag (2 ^ i)) m).toArray ++
      ((List.range r).map fun c ↦ if c = i then (1 : K) else 0).toArray := by
    rw [mooreRows, getElem!_pos _ i (by simpa using hi)]
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
  have hsize : ((mooreRows r)[i]!).size = r + r := by
    simp only [hrow, Array.size_append, List.size_toArray, List.length_map, List.length_range]
  rw [hrow] at hsize ⊢
  refine ⟨hsize, ?_, ?_⟩
  · rw [getElem!_pos _ x (by omega), Array.getElem_append_left (by simpa using hx)]
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, K.powTwoPow_eq]
  · rw [getElem!_pos _ (r + x) (by omega), Array.getElem_append_right (by simp)]
    simp only [List.size_toArray, List.length_map, List.length_range, List.getElem_toArray, List.getElem_map,
      List.getElem_range, Nat.add_sub_cancel_left]

theorem eliminated_mooreRows (hr : r ≤ 36) : Eliminated r 0 (mooreRows r) where
  size := by simp only [mooreRows, List.size_toArray, List.length_map, List.length_range]
  width _ hi := (mooreRows_entry hi (x := 0) (by omega)).1
  moore i hi c hc := by
    rw [(mooreRows_entry hi hc).2.1, sum_congr rfl fun k hk ↦ by rw [(mooreRows_entry hi (mem_range.mp hk)).2.2]]
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, hi, ↓reduceIte]
  injective x hx := moore_injective hr x fun j hj ↦ by
    rw [← hx j hj]
    exact sum_congr rfl fun m hm ↦ by rw [(mooreRows_entry hj (mem_range.mp hm)).2.1]
  unit _ _ _ hc := absurd hc (Nat.not_lt_zero _)

theorem eliminated_foldl (hr : r ≤ 36) :
    ∀ n ≤ r, Eliminated r n ((List.range n).foldl (eliminateColumn r) (mooreRows r))
  | 0, _ => eliminated_mooreRows hr
  | n + 1, hn => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (eliminated_foldl hr n (by omega)).step (by omega)

/-- **`M A = I`** for the right half `A` of the last rows, from `A M = I`. -/
theorem moore_mul_inverse (hr : r ≤ 36) {j l : ℕ} (hj : j < r) (hl : l < r) :
    ∑ m ∈ range r, tag (2 ^ j) ^ 2 ^ m * (((List.range r).foldl (eliminateColumn r) (mooreRows r))[m]!)[r + l]! =
      if j = l then 1 else 0 := by
  have h := eliminated_foldl hr r le_rfl
  set rows := (List.range r).foldl (eliminateColumn r) (mooreRows r)
  let A : Matrix (Fin r) (Fin r) K := fun i k ↦ (rows[(i : ℕ)]!)[r + k]!
  let M : Matrix (Fin r) (Fin r) K := fun k c ↦ tag (2 ^ (k : ℕ)) ^ 2 ^ (c : ℕ)
  have hAM : A * M = 1 := by
    ext i c
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_eq_sum_range (fun k ↦ (rows[(i : ℕ)]!)[r + k]! *
      tag (2 ^ k) ^ 2 ^ (c : ℕ)), ← h.moore i i.2 c c.2, h.unit i i.2 c c.2]
    simp only [Fin.val_inj]
  have hMA := congrFun (congrFun (mul_eq_one_comm.mp hAM : M * A = 1) (⟨j, hj⟩ : Fin r)) (⟨l, hl⟩ : Fin r)
  simp only [Matrix.one_apply, Fin.mk.injEq] at hMA
  rwa [Matrix.mul_apply, Fin.sum_univ_eq_sum_range (fun m ↦ tag (2 ^ j) ^ 2 ^ m * (rows[m]!)[r + l]!)] at hMA

/-! ## The coordinates -/

/-- **The coordinates at a tag** are its bits, `y_l(ω_i) = i_l` for `i < 2^r`. -/
theorem coordinatesAt_tag {r i : ℕ} (hr : r ≤ 36) (hi : i < 2 ^ r) :
    coordinatesAt (ofK (tag i)) r = (List.range r).map fun l ↦ if i.testBit l then 1 else 0 := by
  have hzip : ∀ g : ℕ → K, ((List.range r).map g).zipIdx = (List.range r).map fun m ↦ (g m, m) := fun g ↦ by
    apply List.ext_getElem?
    intro m
    by_cases hm : m < r <;> simp only [List.length_zipIdx, List.length_map, List.length_range, hm,
      not_false_eq_true, getElem?_pos, getElem?_neg, List.getElem_zipIdx, List.getElem_map, List.getElem_range,
      zero_add]
  rw [coordinatesAt, functionals_eq, List.map_map]
  refine List.map_congr_left fun l hl ↦ ?_
  simp only [Function.comp_apply, hzip, List.map_map]
  rw [← Base.sum_range_eq_list]
  simp only [Function.comp_apply]
  have hl := List.mem_range.mp hl
  rw [linearized_tag, sum_congr rfl fun k _ ↦ ?_, sum_ite_eq' (range 36) l, ite_eq_left (mem_range.mpr (by omega))]
  by_cases hb : i.testBit k
  · simp only [hb, ↓reduceIte, ← ofK_pow, ← ofK_mul, ← ofK_sum, mul_comm (_ : K) (tag _ ^ _)]
    rw [moore_mul_inverse hr (lt_of_testBit_of_lt hi hb) hl]
    split_ifs <;> simp only [ofK_one, ofK_zero]
  · split_ifs <;> rfl

/-- `eq` at the bits of `i` is the indicator of `i`. -/
theorem eqAt_bits {r i j : ℕ} (hi : i < 2 ^ r) (hj : j < 2 ^ r) :
    eqAt ((List.range r).map fun l ↦ if i.testBit l then 1 else 0) j = if j = i then 1 else 0 := by
  rw [eqAt_eq_prod, List.length_map, List.length_range]
  have hk : ∀ k ∈ range r, (if j.testBit k then ((List.range r).map fun l ↦ if i.testBit l then (1 : E) else 0).getD k 0
      else 1 + ((List.range r).map fun l ↦ if i.testBit l then (1 : E) else 0).getD k 0) =
        if j.testBit k = i.testBit k then 1 else 0 := fun k hk ↦ by
    rw [Base.getD_map_range _ _ (mem_range.mp hk)]
    cases j.testBit k <;> cases i.testBit k <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero, CharTwo.add_self_eq_zero]
  have hbits : (∀ k ∈ range r, j.testBit k = i.testBit k) ↔ j = i := ⟨fun h ↦ Nat.eq_of_testBit_eq fun k ↦ by
    by_cases hk : k < r
    · exact h k (mem_range.mpr hk)
    · rw [Nat.testBit_eq_false_of_lt (hj.trans_le (Nat.pow_le_pow_right two_pos (by omega))),
        Nat.testBit_eq_false_of_lt (hi.trans_le (Nat.pow_le_pow_right two_pos (by omega)))], fun h _ _ ↦ h ▸ rfl⟩
  rw [prod_congr rfl hk, prod_boole]
  simp only [hbits]

/-- A table read at the bits of `i` is its word `i`. -/
theorem rowValue_bits (w : ℕ → E) {r i : ℕ} (hi : i < 2 ^ r) :
    rowValue w ((List.range r).map fun l ↦ if i.testBit l then 1 else 0) = w i := by
  rw [rowValue, List.length_map, List.length_range,
    sum_congr rfl fun j hj ↦ by rw [eqAt_bits hi (mem_range.mp hj)]]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, hi, ↓reduceIte]

/-- **A column of values at `ω_i`** is its word `i`. -/
theorem valuesAt_tag (S : ℕ → ℕ → E) {c : Column} (hc : c.vars ≤ 36) {i : ℕ} (hi : i < 2 ^ c.vars) :
    valuesAt S c (ofK (tag i)) = S c.stack (c.offset + i) := by
  rw [valuesAt, coordinatesAt_tag hc hi, columnAt, rowValue_bits _ hi]

end Pi1.Proof

end
