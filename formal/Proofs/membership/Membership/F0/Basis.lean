-- Ported from b928045d:formal/legacy/Kc5Circuit/Kc5Circuit/Labels.lean and Deployed.lean (the basis, the labels, the rows
-- and cells by number), restated on `Spec.Membership`'s `point`, `betaAt` and `cellLabel`.
module

public import Spec.Membership.Half
public import Membership.F1.Cantor
public import Common.FieldLaws

/-!
# The deployed half domain: the basis, the labels, the rows and cells by number

`Spec.Membership.beta` (`crates/membership/quotient/src/domain.rs`, `beta_ext`) is a Cantor basis (`isCantorBasis`, by
kernel evaluation), so `point` is injective below `2^36` (`point_injOn`). On it:

* **the labels** (`cellLabel c (2^24)`, `half::label`): a bijection of the `2^24` cells onto `span(β₀ … β₂₃)`
  (`cellLabel_injOn`), row `r`'s cells `X, Y, C, V` at `y, y + γ, y + 1 + γ, y + 1`, `y = point (2r)`, `γ = β₂₃`
  (`cellLabel_row`);
* **the rows' points** `R' = span(β₁ … β₂₂)` (`R'`, F1's `cantorR'`), row `r` at `point (2r)` (`rowE`); the cells
  `R' × Fin 4` by number, `(y, role) ↦ 4 · rowIdx y + role` (`idx`, `cellE`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Membership.F0

open Spec.Membership LeanVM.Parameters
open Membership.F1 (Cell)

/-! ## The basis -/

/-- `beta` is a Cantor basis: `β₀ = 1` and `S(β_{k+1}) = β_k`. -/
def IsCantorBasis : Prop :=
  betaAt 0 = 1 ∧ ∀ k : Fin (basisSize - 1), sMap (betaAt (k.val + 1)) = betaAt k.val

instance : Decidable IsCantorBasis := inferInstanceAs (Decidable (_ ∧ _))

/-- **`beta` is a Cantor basis**, by kernel evaluation. -/
theorem isCantorBasis : IsCantorBasis := by decide +kernel

/-- The statement's basis as F1's `CantorBasis`. -/
def cB : QuotientSecurity.CantorBasis K basisSize where
  β := betaAt
  zero := isCantorBasis.1
  succ k hk := isCantorBasis.2 ⟨k, by omega⟩

theorem foldl_point (n : ℕ) : ∀ M : ℕ,
    (List.range M).foldl (fun acc k ↦ if n.testBit k then acc + betaAt k else acc) 0 =
      ∑ t ∈ range M, if n.testBit t then betaAt t else 0
  | 0 => by simp
  | M + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_point n M, Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    split_ifs <;> simp

/-- `point n` as a sum over the first `M` vectors, for `n < 2^M`. -/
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

theorem point_eq_cB {M i : ℕ} (hM : M ≤ basisSize) (hi : i < 2 ^ M) : point i = cB.point (bitsOf M i) := by
  rw [point_eq_sum_of_lt hM hi]
  unfold QuotientSecurity.CantorBasis.point bitsOf
  exact (Fin.sum_univ_eq_sum_range (fun t => if i.testBit t then betaAt t else 0) M).symm

theorem bitsOf_injOn {M i j : ℕ} (hi : i < 2 ^ M) (hj : j < 2 ^ M) (h : bitsOf M i = bitsOf M j) : i = j := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < M
  · exact congrFun h ⟨t, ht⟩
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (not_lt.mp ht))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (not_lt.mp ht)))]

/-- **Distinct numbers below `2^M` (`M ≤ 36`) are distinct points.** -/
theorem point_injOn' {M i j : ℕ} (hM : M ≤ basisSize) (hi : i < 2 ^ M) (hj : j < 2 ^ M)
    (h : point i = point j) : i = j := by
  rw [point_eq_cB hM hi, point_eq_cB hM hj] at h
  exact bitsOf_injOn hi hj (cB.point_injective (m := M) hM h)

/-- **Distinct numbers below `2^24` are distinct points.** -/
theorem point_injOn {i j : ℕ} (hi : i < 2 ^ 24) (hj : j < 2 ^ 24) (h : point i = point j) : i = j :=
  point_injOn' (M := 24) (by decide) hi hj h

/-- `point (2H + 1) = point (2H) + 1`. -/
theorem point_two_mul_add_one (H : ℕ) : point (2 * H + 1) = point (2 * H) + 1 := by
  rw [point, point, foldl_point, foldl_point, show basisSize = 35 + 1 from rfl]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ']
  have hs : ∀ i ∈ range 35, (if (2 * H + 1).testBit (i + 1) then betaAt (i + 1) else 0) =
      (if (2 * H).testBit (i + 1) then betaAt (i + 1) else 0) := by
    intro i _
    rw [Nat.testBit_succ, Nat.testBit_succ, show (2 * H + 1) / 2 = (2 * H) / 2 by omega]
  rw [Finset.sum_congr rfl hs]
  have h1 : (2 * H + 1).testBit 0 = true := by simp [Nat.testBit_zero]
  have h1' : (2 * H).testBit 0 = false := by simp [Nat.testBit_zero]
  rw [h1, h1', ite_eq_left rfl, isCantorBasis.1]
  simp

/-- `point (m + 2^k) = point m + β_k` for `m < 2^k`, `k < 36`. -/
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

/-! ## The labels -/

/-- `γ = β₂₃`: the `ṽ`-positions' shift. -/
def gammaH : K := betaAt 23

theorem column_eq (c : ℕ) : column c = (c % 2 + c / 2 % 2) % 2 := by
  unfold column
  rw [Nat.and_one_is_mod, Nat.xor_mod_two_eq, Nat.shiftRight_eq_div_pow, pow_one]
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> rcases Nat.mod_two_eq_zero_or_one (c / 2) with h' | h' <;>
    simp [h, h'] <;> omega

theorem column_lt (c : ℕ) : column c < 2 := by rw [column_eq]; omega

theorem labelIndex_eq (c : ℕ) : labelIndex c (2 ^ 24) = c / 2 + column c * 2 ^ 23 := by
  unfold labelIndex; norm_num

theorem labelIndex_lt {c : ℕ} (hc : c < 2 ^ 24) : labelIndex c (2 ^ 24) < 2 ^ 24 := by
  have := column_lt c; rw [labelIndex_eq]; omega

theorem labelIndex_inj {c c' : ℕ} (hc : c < 2 ^ 24) (hc' : c' < 2 ^ 24)
    (h : labelIndex c (2 ^ 24) = labelIndex c' (2 ^ 24)) : c = c' := by
  have h1 := column_lt c
  have h2 := column_lt c'
  rw [labelIndex_eq, labelIndex_eq] at h
  have e1 : c / 2 = c' / 2 := by omega
  have e2 : column c = column c' := by omega
  rw [column_eq, column_eq] at e2
  omega

/-- A cell's label: `point (c / 2)`, plus `γ` for a `ṽ`-cell. -/
theorem cellLabel_eq {c : ℕ} (hc : c < 2 ^ 24) :
    cellLabel c (2 ^ 24) = point (c / 2) + if column c = 1 then gammaH else 0 := by
  unfold cellLabel gammaH
  rw [labelIndex_eq]
  have := column_lt c
  rcases (by omega : column c = 0 ∨ column c = 1) with h | h
  · rw [h, ite_eq_right (by norm_num)]; simp
  · rw [h, ite_eq_left rfl, one_mul, point_add_two_pow (by decide) (by omega)]

/-- **Distinct cells have distinct labels.** -/
theorem cellLabel_injOn {c c' : ℕ} (hc : c < 2 ^ 24) (hc' : c' < 2 ^ 24)
    (h : cellLabel c (2 ^ 24) = cellLabel c' (2 ^ 24)) : c = c' :=
  labelIndex_inj hc hc' (point_injOn (labelIndex_lt hc) (labelIndex_lt hc') h)

/-- **Row `r`'s labels** (v5c): `X, Y, C, V` at `y, y + γ, y + 1 + γ, y + 1`, `y = point (2r)`. -/
theorem cellLabel_row {r j : ℕ} (hr : r < 2 ^ 22) (hj : j < 4) :
    cellLabel (4 * r + j) (2 ^ 24) =
      point (2 * r) + (if j = 2 ∨ j = 3 then 1 else 0) + (if j = 1 ∨ j = 2 then gammaH else 0) := by
  rw [cellLabel_eq (by omega), column_eq]
  interval_cases j
  · rw [show (4 * r + 0) / 2 = 2 * r by omega, show (4 * r + 0) % 2 = 0 by omega,
      show (2 * r) % 2 = 0 by omega]; simp
  · rw [show (4 * r + 1) / 2 = 2 * r by omega, show (4 * r + 1) % 2 = 1 by omega,
      show (2 * r) % 2 = 0 by omega]; simp
  · rw [show (4 * r + 2) / 2 = 2 * r + 1 by omega, show (4 * r + 2) % 2 = 0 by omega,
      show (2 * r + 1) % 2 = 1 by omega, point_two_mul_add_one]; simp
  · rw [show (4 * r + 3) / 2 = 2 * r + 1 by omega, show (4 * r + 3) % 2 = 1 by omega,
      show (2 * r + 1) % 2 = 1 by omega, point_two_mul_add_one]; simp

/-! ## Rows and cells by number -/

/-- The rows' points `R' = span(β₁ … β₂₂)`, as `F1.Params.ofCantor5` takes them on the statement's basis. -/
noncomputable abbrev R' : Finset K := Membership.F1.cantorR' cB 22

theorem bitsOf_two_mul (r : ℕ) : bitsOf 23 (2 * r) = (Fin.cons false (bitsOf 22 r) : Fin 23 → Bool) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [bitsOf, Nat.testBit_zero]
  · simp only [bitsOf, Fin.cons_succ, Fin.val_succ]
    rw [Nat.testBit_succ, show 2 * r / 2 = r by omega]

theorem row_mem (r : Fin (2 ^ 22)) : point (2 * (r : ℕ)) ∈ R' := by
  rw [point_eq_cB (M := 23) (by decide) (by have := r.isLt; omega), bitsOf_two_mul]
  exact mem_image_of_mem _ (mem_univ _)

/-- The rows' points by number: row `r` at `point (2r)`. -/
noncomputable def rowE : Fin (2 ^ 22) ≃ R' :=
  have hinj : Function.Injective (fun r : Fin (2 ^ 22) => (⟨point (2 * (r : ℕ)), row_mem r⟩ : R')) :=
    fun r r' h => Fin.ext (by
      have := point_injOn (i := 2 * (r : ℕ)) (j := 2 * (r' : ℕ)) (by omega) (by omega) (congrArg Subtype.val h)
      omega)
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe, Membership.F1.card_cantorR' cB (by decide)]⟩)

theorem rowE_val (r : Fin (2 ^ 22)) : (rowE r : K) = point (2 * (r : ℕ)) := rfl

/-- A row's number. -/
noncomputable def rowIdx (y : R') : ℕ := (rowE.symm y : ℕ)

theorem rowIdx_lt (y : R') : rowIdx y < 2 ^ 22 := (rowE.symm y).isLt

theorem point_rowIdx (y : R') : point (2 * rowIdx y) = y := by
  have := rowE_val (rowE.symm y)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

theorem rowIdx_rowE (r : Fin (2 ^ 22)) : rowIdx (rowE r) = r := by unfold rowIdx; rw [Equiv.symm_apply_apply]

/-- **The cells by number**: `(y, role) ↦ 4 · rowIdx y + role`. -/
noncomputable def cellE : Cell R' ≃ Fin (2 ^ 24) :=
  (Equiv.prodCongr rowE.symm (Equiv.refl (Fin 4))).trans (finProdFinEquiv.trans (finCongr (by norm_num)))

/-- A cell's number. -/
noncomputable def idx (i : Cell R') : ℕ := cellE i

theorem idx_eq (i : Cell R') : idx i = 4 * rowIdx i.1 + i.2 := by
  unfold idx cellE rowIdx
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map, finCongr_apply,
    Fin.val_cast]
  show (i.2 : ℕ) + 4 * (rowE.symm i.1 : ℕ) = _
  ring

theorem idx_lt (i : Cell R') : idx i < 4 * 2 ^ 22 := by
  have := (cellE i).isLt; unfold idx; norm_num at this ⊢; omega

theorem idx_injective : Function.Injective idx := fun _ _ h => cellE.injective (Fin.ext h)

theorem idx_row (r : Fin (2 ^ 22)) (j : Fin 4) : idx (rowE r, j) = 4 * (r : ℕ) + j := by
  rw [idx_eq, rowIdx_rowE]

theorem exists_idx {c : ℕ} (hc : c < 4 * 2 ^ 22) : ∃ i, idx i = c :=
  ⟨cellE.symm ⟨c, by norm_num at hc ⊢; omega⟩, by unfold idx; rw [Equiv.apply_symm_apply]⟩

/-- **A cell's label is `half::label` of its number**: F1's `label γ` on `R'` at `γ = β₂₃`. -/
theorem label_eq_cellLabel (i : Cell R') :
    Membership.F1.label (R' := R') gammaH i = cellLabel (idx i) (2 ^ 24) := by
  rw [idx_eq, cellLabel_row (rowIdx_lt i.1) i.2.isLt, point_rowIdx]
  unfold Membership.F1.label
  obtain ⟨y, j⟩ := i
  fin_cases j <;> simp

end Membership.F0

/-- info: 'Membership.F0.isCantorBasis' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Membership.F0.isCantorBasis

/-- info: 'Membership.F0.label_eq_cellLabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.F0.label_eq_cellLabel

end
