-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import LeanPcs.WhirProver.Ntt
public import Spec.Pi1.Setup
public import Base.Ntt.Basis
public import Base.Ntt.Transform

/-!
# The subset sums turn the factors of the basis

The column of `2^r` values `v` is committed as its basis-`B` coefficients (`Spec.Pi1.bCoefficients`: the additive
transform to novel coefficients, then subset sums). Its value at `ω_x` is `gv r f c = Σ_k c_k Π_l f_l(bit l of k)`
with `y_l = S^l(ω_x)` in the factors. Subset-sum stage `l` turns factor `l` from `(y, 1 + y)` into `(y, 1)`
(`stage_gv`), so after the `r` stages the sum is the novel-basis polynomial `Σ_j d_j X_j(ω_x)` of the novel
coefficients `d` (`stages_gv`), which is `v_x` (`Base.Ntt.values_getD_K`, `values_coefficients_K`).
-/

@[expose] public section

namespace Pi1.Stack

open LeanVM.Parameters Finset LeanPcs.Field
open LeanVM.Prover.Enc (testBit_two_mul_add_one_succ testBit_two_mul_succ)

/-! ## The multilinear extension as a sum -/

/-- `Σ_(k<2^r) a_k Π_(l<r) f_l(bit l of k)`. -/
def gv (r : ℕ) (f : ℕ → Bool → K) (a : ℕ → K) : K :=
  ∑ k ∈ range (2 ^ r), a k * ∏ l ∈ range r, f l (k.testBit l)

theorem sum_range_two_mul (g : ℕ → K) : ∀ m : ℕ,
    ∑ k ∈ range (2 * m), g k = ∑ i ∈ range m, (g (2 * i) + g (2 * i + 1))
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul g m, Finset.sum_range_succ, add_assoc]

/-- One fold of `mleK`. -/
def foldK (cur : Array K) (p : K) : Array K := Array.ofFn (n := cur.size / 2) fun i ↦
  cur.getD (2 * i.val) 0 + p * (cur.getD (2 * i.val) 0 + cur.getD (2 * i.val + 1) 0)

theorem mleK_cons (c : Array K) (p : K) (ps : List K) : mleK c (p :: ps) = mleK (foldK c p) ps := rfl

/-- **`mleK` is the multilinear extension**: `Σ_k c_k Π_l (k_l ? p_l : 1 + p_l)`. -/
theorem mleK_eq : ∀ (pts : List K) (c : Array K), c.size = 2 ^ pts.length →
    mleK c pts = ∑ k ∈ range (2 ^ pts.length), c.getD k 0 *
      ∏ l ∈ range pts.length, (if k.testBit l then pts.getD l 0 else 1 + pts.getD l 0)
  | [], c, _ => by simp [mleK]
  | p :: ps, c, hc => by
    have hs : (foldK c p).size = 2 ^ ps.length := by
      rw [foldK, Array.size_ofFn, hc, List.length_cons, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    rw [mleK_cons, mleK_eq ps _ hs, List.length_cons, pow_succ, mul_comm (2 ^ ps.length) 2,
      sum_range_two_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < 2 ^ ps.length := Finset.mem_range.mp hi
    rw [Finset.prod_range_succ', Finset.prod_range_succ']
    have hg : (foldK c p).getD i 0 =
        c.getD (2 * i) 0 + p * (c.getD (2 * i) 0 + c.getD (2 * i + 1) 0) := by
      simp [foldK, Array.getD_eq_getD_getElem?, hc, pow_succ, hi']
    have h0 : (2 * i).testBit 0 = false := by simp [Nat.testBit_zero]
    have h1 : (2 * i + 1).testBit 0 = true := by simp [Nat.testBit_zero]
    simp only [LeanVM.Prover.Enc.testBit_two_mul_succ, LeanVM.Prover.Enc.testBit_two_mul_add_one_succ, h0, h1,
      List.getD_cons_succ, List.getD_cons_zero, hg]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring

/-! ## The subset sums turn the factors -/

/-- Stage `l` of `subsetSums`. -/
def ssStage (a : Array K) (l : ℕ) : Array K := Array.ofFn (n := a.size) fun k ↦
  if k.val.testBit l then a.getD k.val 0 + a.getD (k.val - 2 ^ l) 0 else a.getD k.val 0

/-- `subsetSums` is the fold of `ssStage` over `r` stages. -/
theorem subsetSums_eq (r : ℕ) (d : Array K) : Spec.Pi1.subsetSums r d = (List.range r).foldl ssStage d := rfl

theorem ssStage_size (a : Array K) (l : ℕ) : (ssStage a l).size = a.size := Array.size_ofFn

/-- The stages keep the array's size. -/
theorem foldl_ssStage_size (d : Array K) : ∀ j, ((List.range j).foldl ssStage d).size = d.size
  | 0 => rfl
  | j + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ssStage_size,
      foldl_ssStage_size d j]

/-- Stage `l` adds entry `k - 2^l` to entry `k` when bit `l` of `k` is set. -/
theorem ssStage_getD (a : Array K) (l k : ℕ) (hk : k < a.size) :
    (ssStage a l).getD k 0 = a.getD k 0 + if k.testBit l then a.getD (k - 2 ^ l) 0 else 0 := by
  simp only [ssStage, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hk]
  split_ifs <;> simp_all

/-- Bit `m` of `j + 2^l`, bit `l` of `j` clear. -/
theorem testBit_add_two_pow_of_false {j l : ℕ} (h : j.testBit l = false) (m : ℕ) :
    (j + 2 ^ l).testBit m = (decide (m = l) || j.testBit m) := by
  have hj : j = 2 ^ l * (j / 2 ^ l) + j % 2 ^ l := (Nat.div_add_mod j (2 ^ l)).symm
  have hlt : j % 2 ^ l < 2 ^ l := Nat.mod_lt _ (by positivity)
  have hq : (j / 2 ^ l) % 2 = 0 := by
    have := Nat.testBit_div_two_pow (n := l) j 0
    rw [zero_add, h, Nat.testBit_zero] at this
    simpa using this
  have e : j + 2 ^ l = 2 ^ l * (j / 2 ^ l + 1) + j % 2 ^ l := by
    conv_lhs => rw [hj]
    ring
  rw [e, Nat.testBit_two_pow_mul_add _ hlt]
  conv_rhs => rw [hj, Nat.testBit_two_pow_mul_add _ hlt]
  by_cases hm : m < l
  · simp [hm, show m ≠ l by omega]
  · simp only [hm, ↓reduceIte]
    rcases Nat.eq_or_lt_of_le (not_lt.mp hm) with rfl | hml
    · simp only [Nat.sub_self, Nat.testBit_zero, decide_true, Bool.true_or, decide_eq_true_eq]
      omega
    · obtain ⟨s, hs⟩ : ∃ s, m - l = s + 1 := ⟨m - l - 1, by omega⟩
      rw [hs, Nat.testBit_add_one, Nat.testBit_add_one, show (j / 2 ^ l + 1) / 2 = j / 2 ^ l / 2 by omega]
      simp [show m ≠ l by omega]

/-- Factor `l` turned (`(f_l(true), f_l(false))` to `(f_l(true), f_l(false) + f_l(true))`). -/
def upd (f : ℕ → Bool → K) (l : ℕ) : ℕ → Bool → K := fun m b ↦
  if m = l then (if b then f l true else f l false + f l true) else f m b

/-- A row's product, factor `l` taken out. -/
theorem prod_split (r l : ℕ) (hl : l < r) (g : ℕ → Bool → K) (k : ℕ) :
    ∏ m ∈ range r, g m (k.testBit m) = g l (k.testBit l) * ∏ m ∈ (range r).erase l, g m (k.testBit m) :=
  (Finset.mul_prod_erase _ (fun m ↦ g m (k.testBit m)) (Finset.mem_range.mpr hl)).symm

/-- **The turned factor's product**: `P_upd(k) = P(k) + [k_l = 0] P(k + 2^l)`. -/
theorem prod_upd (r l : ℕ) (hl : l < r) (f : ℕ → Bool → K) (k : ℕ) :
    ∏ m ∈ range r, upd f l m (k.testBit m) =
      ∏ m ∈ range r, f m (k.testBit m) +
        if k.testBit l then 0 else ∏ m ∈ range r, f m ((k + 2 ^ l).testBit m) := by
  rw [prod_split r l hl, prod_split r l hl f, prod_split r l hl f (k + 2 ^ l)]
  have hrest : ∀ k' : ℕ, ∏ m ∈ (range r).erase l, upd f l m (k'.testBit m) =
      ∏ m ∈ (range r).erase l, f m (k'.testBit m) := fun k' ↦
    Finset.prod_congr rfl fun m hm ↦ by simp [upd, Finset.ne_of_mem_erase hm]
  rw [hrest]
  cases hk : k.testBit l
  · have hrest' : ∏ m ∈ (range r).erase l, f m ((k + 2 ^ l).testBit m) =
        ∏ m ∈ (range r).erase l, f m (k.testBit m) :=
      Finset.prod_congr rfl fun m hm ↦ by
        rw [testBit_add_two_pow_of_false hk, decide_eq_false (Finset.ne_of_mem_erase hm), Bool.false_or]
    rw [hrest', testBit_add_two_pow_of_false hk]
    simp only [upd, ↓reduceIte, Bool.false_eq_true, decide_true, Bool.true_or]
    ring
  · simp [upd]

/-- The pairing `k ↦ k − 2^l` of the rows with bit `l` set with those without, in any semiring. -/
theorem sum_pair {R : Type} [NonUnitalNonAssocSemiring R] (r l : ℕ) (hl : l < r) (A : ℕ → R) (P : ℕ → R) :
    ∑ k ∈ range (2 ^ r), (if k.testBit l then A (k - 2 ^ l) * P k else 0) =
      ∑ k ∈ range (2 ^ r), (if k.testBit l then 0 else A k * P (k + 2 ^ l)) := by
  rw [← Finset.sum_filter]
  have e : ∀ k, (if k.testBit l then (0 : R) else A k * P (k + 2 ^ l)) =
      if k.testBit l = false then A k * P (k + 2 ^ l) else 0 := fun k ↦ by cases k.testBit l <;> rfl
  simp only [e]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun k ↦ k - 2 ^ l) (fun j ↦ j + 2 ^ l) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    have hge := Nat.ge_two_pow_of_testBit hk.2
    refine ⟨lt_of_le_of_lt (Nat.sub_le _ _) hk.1, ?_⟩
    have := Nat.testBit_two_pow_add_eq (k - 2 ^ l) l
    rw [show 2 ^ l + (k - 2 ^ l) = k by omega, hk.2] at this
    revert this
    cases (k - 2 ^ l).testBit l <;> simp
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    refine ⟨Nat.lt_pow_two_of_testBit _ fun i hi ↦ ?_, ?_⟩
    · rw [testBit_add_two_pow_of_false hj.2, decide_eq_false (by omega), Bool.false_or]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hj.1 (Nat.pow_le_pow_right (by norm_num) hi))
    · rw [testBit_add_two_pow_of_false hj.2]
      simp
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have := Nat.ge_two_pow_of_testBit hk.2
    show k - 2 ^ l + 2 ^ l = k
    omega
  · intro j _
    show j + 2 ^ l - 2 ^ l = j
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have := Nat.ge_two_pow_of_testBit hk.2
    show A (k - 2 ^ l) * P k = A (k - 2 ^ l) * P (k - 2 ^ l + 2 ^ l)
    rw [show k - 2 ^ l + 2 ^ l = k by omega]

/-- **Stage `l` turns factor `l`.** -/
theorem stage_gv (r l : ℕ) (hl : l < r) (f : ℕ → Bool → K) (a : Array K) (ha : a.size = 2 ^ r) :
    gv r f (fun k ↦ (ssStage a l).getD k 0) = gv r (upd f l) (fun k ↦ a.getD k 0) := by
  unfold gv
  have hL : ∀ k ∈ range (2 ^ r), (ssStage a l).getD k 0 * ∏ m ∈ range r, f m (k.testBit m) =
      a.getD k 0 * ∏ m ∈ range r, f m (k.testBit m) +
        if k.testBit l then a.getD (k - 2 ^ l) 0 * ∏ m ∈ range r, f m (k.testBit m) else 0 :=
    fun k hk ↦ by
      rw [ssStage_getD a l k (by rw [ha]; exact Finset.mem_range.mp hk)]
      split_ifs <;> ring
  have hR : ∀ k ∈ range (2 ^ r), a.getD k 0 * ∏ m ∈ range r, upd f l m (k.testBit m) =
      a.getD k 0 * ∏ m ∈ range r, f m (k.testBit m) +
        if k.testBit l then 0 else a.getD k 0 * ∏ m ∈ range r, f m ((k + 2 ^ l).testBit m) :=
    fun k _ ↦ by
      rw [prod_upd r l hl]
      split_ifs <;> ring
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_pair r l hl (fun k ↦ a.getD k 0) fun k ↦ ∏ m ∈ range r, f m (k.testBit m)]

/-- The first `j` factors turned. -/
def conv (j : ℕ) (f : ℕ → Bool → K) : ℕ → Bool → K := fun m b ↦
  if m < j then (if b then f m true else f m false + f m true) else f m b

theorem conv_upd (j : ℕ) (f : ℕ → Bool → K) : conv j (upd f j) = conv (j + 1) f := by
  funext m b
  unfold conv upd
  by_cases h1 : m < j
  · simp [h1, show m ≠ j by omega, show m < j + 1 by omega]
  · by_cases h2 : m = j
    · subst h2
      simp
    · simp [h1, h2, show ¬ m < j + 1 by omega]

/-- **The stages turn the factors**, one each. -/
theorem stages_gv (r : ℕ) (d : Array K) (hd : d.size = 2 ^ r) : ∀ j ≤ r, ∀ f : ℕ → Bool → K,
    gv r f (fun k ↦ ((List.range j).foldl ssStage d).getD k 0) = gv r (conv j f) (fun k ↦ d.getD k 0)
  | 0, _, f => by
    have : conv 0 f = f := by funext m b; simp [conv]
    rw [this]
    rfl
  | j + 1, hj, f => by
    have e : (List.range (j + 1)).foldl ssStage d = ssStage ((List.range j).foldl ssStage d) j := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [e, stage_gv r j (by omega) f _ (by rw [foldl_ssStage_size, hd]),
      stages_gv r d hd j (by omega) (upd f j), conv_upd]

/-! ## The inverse -/

/-- `bCoefficients` keeps the array's size. -/
theorem bCoefficients_size (r : ℕ) (v : Array K) : (Spec.Pi1.bCoefficients r v).size = v.size := by
  rw [Spec.Pi1.bCoefficients, subsetSums_eq, foldl_ssStage_size, Spec.Pi1.novelCoefficients,
    Base.Ntt.coefficients_size]

end Pi1.Stack

end
