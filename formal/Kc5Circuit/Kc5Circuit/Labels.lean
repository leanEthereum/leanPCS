-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import Kc5Circuit.Honest

/-!
# The half domain's labels (`half::label`)

Cell `c` of v5c's `2^24` cells sits at position `c >> 1` of the column `ũ` or `ṽ` over `T' = span(β₀ … β₂₂)`,
`column c = (c ^ (c >> 1)) & 1` (roles `X, V`: `ũ`; `Y, C`: `ṽ`), and its **label** is
`halfLabel c = B(c >> 1) + column(c) γ`, `γ = β₂₃` (`crates/membership/quotient/src/half.rs`, `label`):
`B(labelIndex c)`, `labelIndex c = (c >> 1) | column(c) 2^23`.

* `halfLabel_bijective`: a bijection of the cells onto `span(β₀ … β₂₃)` (the statement's basis is a Cantor basis,
  `isCantorBasis`, by kernel evaluation, so its points are distinct: `point_injOn`);
* `halfLabel_row`: row `r`'s cells `X, Y, C, V` are labelled `y, y + γ, y + 1 + γ, y + 1`, `y = B(2r)`;
* `sum_halfT`: the `ũ`-positions `T' = R' ∪ (R' + 1)`, `R' = {B(2r)}`, sum a polynomial of degree `≤ 2^23 − 2` to
  zero (`Kc3.sum_cells_eq_zero`).
-/

set_option linter.unusedSectionVars false

namespace Kc5Circuit

open PcsQuotient PcsQuotient.Domain LeanVM.Parameters Finset Polynomial

/-! ## The statement's basis is a Cantor basis -/

/-- **`beta()` is a Cantor basis** (its `28` vectors), by kernel evaluation. -/
theorem isCantorBasis : IsCantorBasis := by decide +kernel

/-- The statement's basis as F1's `CantorBasis`. -/
def cB : QuotientSecurity.CantorBasis K 28 where
  β := betaAt
  zero := isCantorBasis.1
  succ k hk := isCantorBasis.2 ⟨k, by unfold basisSize; omega⟩

theorem foldl_point (n : ℕ) : ∀ M : ℕ,
    (List.range M).foldl (fun acc k ↦ if n.testBit k then acc + betaAt k else acc) 0 =
      ∑ t ∈ range M, if n.testBit t then betaAt t else 0
  | 0 => by simp
  | M + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_point n M, Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    split_ifs <;> simp

/-- `B(n)` as a sum over the first `M` vectors, for `n < 2^M`. -/
theorem point_eq_sum_of_lt {M n : ℕ} (hM : M ≤ basisSize) (hn : n < 2 ^ M) :
    point n = ∑ t ∈ range M, if n.testBit t then betaAt t else 0 := by
  rw [point, foldl_point]
  have e : range basisSize = range (M + (basisSize - M)) := by congr 1; omega
  rw [e, Finset.sum_range_add]
  have z : ∑ x ∈ range (basisSize - M), (if n.testBit (M + x) then betaAt (M + x) else 0) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp
  rw [z, add_zero]

/-- The bits of a number, as `cB`'s point reads them. -/
def bitsOf (M i : ℕ) : Fin M → Bool := fun t => i.testBit t

theorem point_eq_cB {M i : ℕ} (hM : M ≤ 28) (hi : i < 2 ^ M) : point i = cB.point (bitsOf M i) := by
  rw [point_eq_sum_of_lt (by unfold basisSize; omega) hi]
  unfold QuotientSecurity.CantorBasis.point bitsOf
  exact (Fin.sum_univ_eq_sum_range (fun t => if i.testBit t then betaAt t else 0) M).symm

theorem bitsOf_injOn {M i j : ℕ} (hi : i < 2 ^ M) (hj : j < 2 ^ M) (h : bitsOf M i = bitsOf M j) : i = j := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < M
  · exact congrFun h ⟨t, ht⟩
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (not_lt.mp ht))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (not_lt.mp ht)))]

/-- **Distinct numbers below `2^24` are distinct points.** -/
theorem point_injOn {i j : ℕ} (hi : i < 2 ^ 24) (hj : j < 2 ^ 24) (h : point i = point j) : i = j := by
  rw [point_eq_cB (M := 24) (by norm_num) hi, point_eq_cB (M := 24) (by norm_num) hj] at h
  exact bitsOf_injOn hi hj (cB.point_injective (m := 24) (by norm_num) h)

/-- `B(2H + 1) = B(2H) + 1`. -/
theorem point_two_mul_add_one (H : ℕ) : point (2 * H + 1) = point (2 * H) + 1 := by
  rw [point, point, foldl_point, foldl_point, show basisSize = 27 + 1 from rfl]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ']
  have hs : ∀ i ∈ range 27, (if (2 * H + 1).testBit (i + 1) then betaAt (i + 1) else 0) =
      (if (2 * H).testBit (i + 1) then betaAt (i + 1) else 0) := by
    intro i _
    rw [Nat.testBit_succ, Nat.testBit_succ, show (2 * H + 1) / 2 = (2 * H) / 2 by omega]
  rw [Finset.sum_congr rfl hs]
  have h1 : (2 * H + 1).testBit 0 = true := by simp [Nat.testBit_zero]
  have h1' : (2 * H).testBit 0 = false := by simp [Nat.testBit_zero]
  rw [h1, h1', if_pos rfl, isCantorBasis.1]
  simp

/-- `B(m + 2^k) = B(m) + β_k` for `m < 2^k`, `k < 28`. -/
theorem point_add_two_pow {k m : ℕ} (hk : k + 1 ≤ basisSize) (hm : m < 2 ^ k) :
    point (m + 2 ^ k) = point m + betaAt k := by
  have h2 : m + 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ]; omega
  rw [point_eq_sum_of_lt hk h2, point_eq_sum_of_lt (by omega) hm, Finset.sum_range_succ]
  have hs : ∀ t ∈ range k, (if (m + 2 ^ k).testBit t then betaAt t else 0) =
      (if m.testBit t then betaAt t else 0) := by
    intro t ht
    rw [Nat.add_comm, Nat.testBit_two_pow_add_gt (Finset.mem_range.mp ht)]
  rw [Finset.sum_congr rfl hs, Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hm]
  simp

/-- `B(m + 2^23) = B(m) + β₂₃` for `m < 2^23`. -/
theorem point_add_top {m : ℕ} (hm : m < 2 ^ 23) : point (m + 2 ^ 23) = point m + betaAt 23 :=
  point_add_two_pow (by unfold basisSize; norm_num) hm

/-! ## The labels -/

/-- `γ = β₂₃`: the `ṽ`-positions' shift. -/
def gammaH : K := betaAt 23

/-- **`half::column`** (v5c): `0` (`ũ`) for roles `X, V`, `1` (`ṽ`) for roles `Y, C`: `(c ^ (c >> 1)) & 1`. -/
def column (c : ℕ) : ℕ := (c % 2 + c / 2 % 2) % 2

/-- `half::label_index` at `2^24` cells: `(c >> 1) | column(c) 2^23`. -/
def labelIndex (c : ℕ) : ℕ := c / 2 + column c * 2 ^ 23

/-- **`half::label`** (v5c): `B(c >> 1)`, plus `γ` for a `ṽ`-cell (`column c = 1`: roles `Y`, `C`). -/
def halfLabel (c : ℕ) : K := point (c / 2) + if column c = 1 then gammaH else 0

theorem column_lt (c : ℕ) : column c < 2 := by unfold column; omega

theorem labelIndex_lt {c : ℕ} (hc : c < 2 ^ 24) : labelIndex c < 2 ^ 24 := by
  have := column_lt c; unfold labelIndex column at *; omega

theorem labelIndex_inj {c c' : ℕ} (hc : c < 2 ^ 24) (hc' : c' < 2 ^ 24) (h : labelIndex c = labelIndex c') :
    c = c' := by
  have h1 := column_lt c
  have h2 := column_lt c'
  unfold labelIndex at h
  have e1 : c / 2 = c' / 2 := by omega
  have e2 : column c = column c' := by omega
  unfold column at e2
  omega

theorem halfLabel_eq {c : ℕ} (hc : c < 2 ^ 24) : halfLabel c = point (labelIndex c) := by
  unfold halfLabel labelIndex gammaH
  have := column_lt c
  rcases (by omega : column c = 0 ∨ column c = 1) with h | h
  · rw [h, if_neg (by norm_num)]; simp
  · rw [h, if_pos rfl, one_mul, point_add_top (by omega)]

/-- **Distinct cells have distinct labels.** -/
theorem halfLabel_injOn {c c' : ℕ} (hc : c < 2 ^ 24) (hc' : c' < 2 ^ 24) (h : halfLabel c = halfLabel c') :
    c = c' := by
  rw [halfLabel_eq hc, halfLabel_eq hc'] at h
  exact labelIndex_inj hc hc' (point_injOn (labelIndex_lt hc) (labelIndex_lt hc') h)

/-- `span(β₀ … β₂₃)`: the points of the numbers below `2^24`. -/
def spanH : Set K := {x | ∃ i < 2 ^ 24, point i = x}

theorem halfLabel_mem {c : ℕ} (hc : c < 2 ^ 24) : halfLabel c ∈ spanH :=
  ⟨labelIndex c, labelIndex_lt hc, (halfLabel_eq hc).symm⟩

/-- **The labels are a bijection of the cells onto `span(β₀ … β₂₃)`.** -/
theorem halfLabel_bijective :
    Function.Bijective (fun c : Fin (2 ^ 24) => (⟨halfLabel c, halfLabel_mem c.isLt⟩ : spanH)) := by
  refine ⟨fun c c' h => Fin.ext (halfLabel_injOn c.isLt c'.isLt (congrArg Subtype.val h)), ?_⟩
  rintro ⟨x, i, hi, rfl⟩
  obtain ⟨p, q, hp, hq, rfl⟩ : ∃ p q, p < 2 ^ 23 ∧ q < 2 ∧ i = p + q * 2 ^ 23 :=
    ⟨i % 2 ^ 23, i / 2 ^ 23, by omega, by omega, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (q + p % 2) % 2 := ⟨_, rfl⟩
  have hb2 : b < 2 := by omega
  refine ⟨⟨2 * p + b, by omega⟩, Subtype.ext ?_⟩
  show halfLabel (2 * p + b) = point (p + q * 2 ^ 23)
  have h1 : (2 * p + b) / 2 = p := by omega
  have h2 : (2 * p + b) % 2 = b := by omega
  have hcol : column (2 * p + b) = q := by unfold column; rw [h1, h2]; omega
  rw [halfLabel_eq (by omega)]
  congr 1
  unfold labelIndex; rw [h1, hcol]

/-- **Row `r`'s labels** (v5c): `X, Y, C, V` at `y, y + γ, y + 1 + γ, y + 1`, `y = B(2r)`. -/
theorem halfLabel_row (r j : ℕ) (hj : j < 4) :
    halfLabel (4 * r + j) =
      point (2 * r) + (if j = 2 ∨ j = 3 then 1 else 0) + (if j = 1 ∨ j = 2 then gammaH else 0) := by
  unfold halfLabel column
  interval_cases j
  · rw [show (4 * r + 0) / 2 = 2 * r by omega, show (4 * r + 0) % 2 = 0 by omega,
      show (2 * r) % 2 = 0 by omega]; simp
  · rw [show (4 * r + 1) / 2 = 2 * r by omega, show (4 * r + 1) % 2 = 1 by omega,
      show (2 * r) % 2 = 0 by omega]; simp
  · rw [show (4 * r + 2) / 2 = 2 * r + 1 by omega, show (4 * r + 2) % 2 = 0 by omega,
      show (2 * r + 1) % 2 = 1 by omega, point_two_mul_add_one]; simp
  · rw [show (4 * r + 3) / 2 = 2 * r + 1 by omega, show (4 * r + 3) % 2 = 1 by omega,
      show (2 * r + 1) % 2 = 1 by omega, point_two_mul_add_one]; simp

/-! ## The `ũ`-positions sum low-degree polynomials to zero -/

/-- The rows' points `R' = span(β₁ … β₂₂)`: `B(2r)`, `r < 2^22`. -/
def halfR : Finset K := (range (2 ^ 22)).image fun r => point (2 * r)

/-- The `ũ`-positions `T' = span(β₀ … β₂₂)`. -/
def halfT : Finset K := (range (2 ^ 23)).image point

theorem card_halfR : halfR.card = 2 ^ 22 := by
  unfold halfR
  rw [card_image_of_injOn, card_range]
  intro r hr r' hr' h
  have := point_injOn (i := 2 * r) (j := 2 * r') (by simp at hr; omega) (by simp at hr'; omega) h
  omega

theorem halfT_eq : halfR ∪ halfR.image (· + 1) = halfT := by
  ext y
  simp only [halfR, halfT, mem_union, mem_image, mem_range]
  constructor
  · rintro (⟨r, hr, rfl⟩ | ⟨_, ⟨r, hr, rfl⟩, rfl⟩)
    · exact ⟨2 * r, by omega, rfl⟩
    · exact ⟨2 * r + 1, by omega, point_two_mul_add_one r⟩
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.even_or_odd' i with ⟨r, rfl | rfl⟩
    · exact Or.inl ⟨r, by omega, rfl⟩
    · exact Or.inr ⟨_, ⟨r, by omega, rfl⟩, (point_two_mul_add_one r).symm⟩

/-- **The `ũ`-positions sum a polynomial of degree `≤ 2^23 − 2` to zero.** -/
theorem sum_halfT (p : K[X]) (hp : p.natDegree + 2 ≤ 2 ^ 23) : ∑ y ∈ halfT, p.eval y = 0 := by
  unfold halfT
  rw [sum_image fun i hi j hj h => point_injOn (by simp at hi; omega) (by simp at hj; omega) h]
  have e : ∀ i ∈ range (2 ^ 23), p.eval (point i) = p.eval (cB.point (bitsOf 23 i)) := fun i hi => by
    rw [point_eq_cB (by norm_num) (Finset.mem_range.mp hi)]
  rw [Finset.sum_congr rfl e]
  have hinj : Set.InjOn (bitsOf 23) (range (2 ^ 23) : Set ℕ) := fun i hi j hj h =>
    bitsOf_injOn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
  rw [← sum_image (f := fun x => p.eval (cB.point x)) hinj]
  have huniv : (range (2 ^ 23)).image (bitsOf 23) = univ := by
    apply Finset.eq_univ_of_card
    rw [card_image_of_injOn hinj, card_range]
    simp
  rw [huniv]
  exact Kc3.sum_cells_eq_zero cB (by norm_num) p hp

end Kc5Circuit
