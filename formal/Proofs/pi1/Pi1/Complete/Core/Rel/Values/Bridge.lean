-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Stack.Basis
public import Spec.Pi1.Prover

/-!
# The multilinear of basis-`B` coefficients at `E` points

`Spec.Pi1.Prover.mleB b w` (`eval_k`) folds the `2^r` words `b` at `w_0 … w_(r−1)`, least significant variable first:

* **`mleE_eq`**: the fold is the multilinear extension `Σ_k c_k Π_l (k_l ? w_l : 1 + w_l)` (`mleK_eq` over `E`);
* **`mleB_subsetSums`**: on basis-`B` coefficients `b = subsetSums r d` of novel coefficients `d`, it is
  `novelAt d w = Σ_j d_j Π_(l ∈ j) w_l`: at `w_l = S^l(t)` (the verifier's digits of `t`) the novel-basis polynomial
  `Σ_j d_j X_j(t)` (`X_j = Π_(bit l of j) S^l`, `Base.Ntt.Transform`); the subset sums turn each factor
  `(w_l, 1 + w_l)` into `(w_l, 1)` (`stage_gvE`, `stages_gvE`).
* **`mleB_take`**: `mleB` reads only its first `log₂` size coordinates.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Core.Values

open LeanVM.Parameters Finset Spec.Pi1 Spec.Pi1.Prover Pi1.Stack

/-! ## `log2Ceil` of a power of two -/

/-- `log2Ceil (2^r) = r`. -/
theorem log2Ceil_pow (r : ℕ) : log2Ceil (2 ^ r) = r := by
  unfold log2Ceil
  rcases r with _ | r
  · simp
  · have h2 : ¬ 2 ^ (r + 1) ≤ 1 := by
      have := Nat.one_lt_two_pow (n := r + 1) (by omega)
      omega
    simp only [h2, ↓reduceIte]
    have hne : 2 ^ (r + 1) - 1 ≠ 0 := by
      have := Nat.one_lt_two_pow (n := r + 1) (by omega)
      omega
    have hlo : r ≤ Nat.log2 (2 ^ (r + 1) - 1) := (Nat.le_log2 hne).mpr (by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := r)
      omega)
    have hhi : Nat.log2 (2 ^ (r + 1) - 1) < r + 1 := (Nat.log2_lt hne).mpr (by omega)
    omega

/-- `log2Ceil v ≤ k` when `v ≤ 2^k`. -/
theorem log2Ceil_le {v k : ℕ} (h : v ≤ 2 ^ k) : log2Ceil v ≤ k := by
  unfold log2Ceil
  split_ifs with h1
  · omega
  · have hne : v - 1 ≠ 0 := by omega
    have := (Nat.log2_lt hne).mpr (show v - 1 < 2 ^ k by omega)
    omega

/-! ## The fold as a sum -/

/-- One fold of `mleB` (`lo + x (lo + hi)` on each pair). -/
def foldE (cur : Array E) (x : E) : Array E := Array.ofFn (n := cur.size / 2) fun j ↦
  cur.getD (2 * j.val) 0 + x * (cur.getD (2 * j.val) 0 + cur.getD (2 * j.val + 1) 0)

/-- `mleB`'s fold on an `E` array, every coordinate taken. -/
def mleE (c : Array E) (w : List E) : E := (w.foldl foldE c).getD 0 0

/-- `mleB b w` is `mleE` of `b` lifted to `E` at the first `log2Ceil b.size` coordinates of `w`. -/
theorem mleB_eq (b : Array K) (w : List E) : mleB b w = mleE (b.map ofK) (w.take (log2Ceil b.size)) := rfl

/-- A sum over `2m` terms is a sum over `m` pairs. -/
theorem sum_range_two_mulE (g : ℕ → E) : ∀ m : ℕ,
    ∑ k ∈ range (2 * m), g k = ∑ i ∈ range m, (g (2 * i) + g (2 * i + 1))
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mulE g m, Finset.sum_range_succ, add_assoc]

/-- **The fold is the multilinear extension**: `Σ_k c_k Π_l (k_l ? w_l : 1 + w_l)`. -/
theorem mleE_eq : ∀ (pts : List E) (c : Array E), c.size = 2 ^ pts.length →
    mleE c pts = ∑ k ∈ range (2 ^ pts.length), c.getD k 0 *
      ∏ l ∈ range pts.length, (if k.testBit l then pts.getD l 0 else 1 + pts.getD l 0)
  | [], c, hc => by
    simp only [mleE, List.foldl_nil, List.length_nil, pow_zero, Finset.range_one, Finset.sum_singleton,
      Finset.range_zero, Finset.prod_empty, mul_one]
  | p :: ps, c, hc => by
    have hs : (foldE c p).size = 2 ^ ps.length := by
      rw [foldE, Array.size_ofFn, hc, List.length_cons, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    rw [show mleE c (p :: ps) = mleE (foldE c p) ps from rfl, mleE_eq ps _ hs, List.length_cons, pow_succ,
      mul_comm (2 ^ ps.length) 2, sum_range_two_mulE]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < 2 ^ ps.length := Finset.mem_range.mp hi
    rw [Finset.prod_range_succ', Finset.prod_range_succ']
    have hg : (foldE c p).getD i 0 =
        c.getD (2 * i) 0 + p * (c.getD (2 * i) 0 + c.getD (2 * i + 1) 0) := by
      simp [foldE, Array.getD_eq_getD_getElem?, hc, pow_succ, hi']
    have h0 : (2 * i).testBit 0 = false := by simp [Nat.testBit_zero]
    have h1 : (2 * i + 1).testBit 0 = true := by simp [Nat.testBit_zero]
    simp only [testBit_two_mul, testBit_two_mul_add_one, h0, h1, List.getD_cons_succ,
      List.getD_cons_zero, hg]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring

/-- **`mleB` reads its first `log₂` size coordinates**: a longer prefix gives the same value. -/
theorem mleB_take (b : Array K) (w : List E) {v : ℕ} (hv : log2Ceil b.size ≤ v) :
    mleB b (w.take v) = mleB b w := by
  rw [mleB_eq, mleB_eq, List.take_take, Nat.min_eq_left hv]

/-! ## The subset sums turn the factors, over `E` -/

/-- `Σ_(k<2^r) a_k Π_(l<r) f_l(bit l of k)` over `E`. -/
def gvE (r : ℕ) (f : ℕ → Bool → E) (a : ℕ → E) : E :=
  ∑ k ∈ range (2 ^ r), a k * ∏ l ∈ range r, f l (k.testBit l)

/-- Factor `l` turned. -/
def updE (f : ℕ → Bool → E) (l : ℕ) : ℕ → Bool → E := fun m b ↦
  if m = l then (if b then f l true else f l false + f l true) else f m b

theorem prod_splitE (r l : ℕ) (hl : l < r) (g : ℕ → Bool → E) (k : ℕ) :
    ∏ m ∈ range r, g m (k.testBit m) = g l (k.testBit l) * ∏ m ∈ (range r).erase l, g m (k.testBit m) :=
  (Finset.mul_prod_erase _ (fun m ↦ g m (k.testBit m)) (Finset.mem_range.mpr hl)).symm

theorem prod_updE (r l : ℕ) (hl : l < r) (f : ℕ → Bool → E) (k : ℕ) :
    ∏ m ∈ range r, updE f l m (k.testBit m) =
      ∏ m ∈ range r, f m (k.testBit m) +
        if k.testBit l then 0 else ∏ m ∈ range r, f m ((k + 2 ^ l).testBit m) := by
  rw [prod_splitE r l hl, prod_splitE r l hl f, prod_splitE r l hl f (k + 2 ^ l)]
  have hrest : ∀ k' : ℕ, ∏ m ∈ (range r).erase l, updE f l m (k'.testBit m) =
      ∏ m ∈ (range r).erase l, f m (k'.testBit m) := fun k' ↦
    Finset.prod_congr rfl fun m hm ↦ by simp [updE, Finset.ne_of_mem_erase hm]
  rw [hrest]
  cases hk : k.testBit l
  · have hrest' : ∏ m ∈ (range r).erase l, f m ((k + 2 ^ l).testBit m) =
        ∏ m ∈ (range r).erase l, f m (k.testBit m) :=
      Finset.prod_congr rfl fun m hm ↦ by
        rw [testBit_add_two_pow_of_false hk, decide_eq_false (Finset.ne_of_mem_erase hm), Bool.false_or]
    rw [hrest', testBit_add_two_pow_of_false hk]
    simp only [updE, ↓reduceIte, Bool.false_eq_true, decide_true, Bool.true_or]
    ring
  · simp [updE]

theorem sum_pairE (r l : ℕ) (hl : l < r) (A : ℕ → E) (P : ℕ → E) :
    ∑ k ∈ range (2 ^ r), (if k.testBit l then A (k - 2 ^ l) * P k else 0) =
      ∑ k ∈ range (2 ^ r), (if k.testBit l then 0 else A k * P (k + 2 ^ l)) := by
  rw [← Finset.sum_filter]
  have e : ∀ k, (if k.testBit l then (0 : E) else A k * P (k + 2 ^ l)) =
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

/-- **Stage `l` turns factor `l`**, over `E`. -/
theorem stage_gvE (r l : ℕ) (hl : l < r) (f : ℕ → Bool → E) (a : Array K) (ha : a.size = 2 ^ r) :
    gvE r f (fun k ↦ ofK ((ssStage a l).getD k 0)) = gvE r (updE f l) (fun k ↦ ofK (a.getD k 0)) := by
  unfold gvE
  have hL : ∀ k ∈ range (2 ^ r), ofK ((ssStage a l).getD k 0) * ∏ m ∈ range r, f m (k.testBit m) =
      ofK (a.getD k 0) * ∏ m ∈ range r, f m (k.testBit m) +
        if k.testBit l then ofK (a.getD (k - 2 ^ l) 0) * ∏ m ∈ range r, f m (k.testBit m) else 0 :=
    fun k hk ↦ by
      rw [ssStage_getD a l k (by rw [ha]; exact Finset.mem_range.mp hk)]
      split_ifs
      · rw [ofK_add]
        ring
      · simp
  have hR : ∀ k ∈ range (2 ^ r), ofK (a.getD k 0) * ∏ m ∈ range r, updE f l m (k.testBit m) =
      ofK (a.getD k 0) * ∏ m ∈ range r, f m (k.testBit m) +
        if k.testBit l then 0 else ofK (a.getD k 0) * ∏ m ∈ range r, f m ((k + 2 ^ l).testBit m) :=
    fun k _ ↦ by
      rw [prod_updE r l hl]
      split_ifs <;> ring
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_pairE r l hl (fun k ↦ ofK (a.getD k 0)) fun k ↦ ∏ m ∈ range r, f m (k.testBit m)]

/-- The first `j` factors turned. -/
def convE (j : ℕ) (f : ℕ → Bool → E) : ℕ → Bool → E := fun m b ↦
  if m < j then (if b then f m true else f m false + f m true) else f m b

theorem convE_updE (j : ℕ) (f : ℕ → Bool → E) : convE j (updE f j) = convE (j + 1) f := by
  funext m b
  unfold convE updE
  by_cases h1 : m < j
  · simp [h1, show m ≠ j by omega, show m < j + 1 by omega]
  · by_cases h2 : m = j
    · subst h2
      simp
    · simp [h1, h2, show ¬ m < j + 1 by omega]

/-- **The stages turn the factors**, one each, over `E`. -/
theorem stages_gvE (r : ℕ) (d : Array K) (hd : d.size = 2 ^ r) : ∀ j ≤ r, ∀ f : ℕ → Bool → E,
    gvE r f (fun k ↦ ofK (((List.range j).foldl ssStage d).getD k 0)) = gvE r (convE j f) (fun k ↦ ofK (d.getD k 0))
  | 0, _, f => by
    have : convE 0 f = f := by funext m b; simp [convE]
    rw [this]
    rfl
  | j + 1, hj, f => by
    have e : (List.range (j + 1)).foldl ssStage d = ssStage ((List.range j).foldl ssStage d) j := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [e, stage_gvE r j (by omega) f _ (by rw [foldl_ssStage_size, hd]),
      stages_gvE r d hd j (by omega) (updE f j), convE_updE]

/-! ## The novel-basis polynomial -/

/-- **The novel-basis polynomial of `2^r` coefficients at the digits `w`**: `Σ_j d_j Π_(l<r, bit l of j) w_l`. At
`w_l = S^l(t)` it is `Σ_j d_j X_j(t)`. -/
def novelAt (r : ℕ) (d : Array K) (w : List E) : E :=
  ∑ j ∈ range (2 ^ r), ofK (d.getD j 0) * ∏ l ∈ range r, (if j.testBit l then w.getD l 0 else 1)

/-- **The bridge**: the multilinear of the basis-`B` coefficients `subsetSums r d` at the digits is the novel-basis
polynomial of `d` there. -/
theorem mleB_subsetSums (r : ℕ) (d : Array K) (hd : d.size = 2 ^ r) (w : List E) (hw : r ≤ w.length) :
    mleB (Spec.Pi1.subsetSums r d) w = novelAt r d w := by
  have hs : (Spec.Pi1.subsetSums r d).size = 2 ^ r := by rw [subsetSums_eq, foldl_ssStage_size, hd]
  have htake : (w.take r).length = r := by rw [List.length_take]; omega
  rw [mleB_eq, hs, log2Ceil_pow, mleE_eq _ _ (by rw [Array.size_map, hs, htake]), htake]
  have hgetD : ∀ l ∈ range r, (w.take r).getD l 0 = w.getD l 0 := fun l hl ↦ by
    have := Finset.mem_range.mp hl
    simp [List.getD_eq_getElem?_getD, this]
  let f : ℕ → Bool → E := fun l b ↦ if b then w.getD l 0 else 1 + w.getD l 0
  have h1 : ∑ k ∈ range (2 ^ r), ((Spec.Pi1.subsetSums r d).map ofK).getD k 0 *
      ∏ l ∈ range r, (if k.testBit l then (w.take r).getD l 0 else 1 + (w.take r).getD l 0) =
      gvE r f (fun k ↦ ofK (((List.range r).foldl ssStage d).getD k 0)) := by
    unfold gvE
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← subsetSums_eq]
    congr 1
    · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
      rcases (Spec.Pi1.subsetSums r d)[k]? with _ | x <;> simp
    · exact Finset.prod_congr rfl fun l hl ↦ by rw [hgetD l hl]
  rw [h1, stages_gvE r d hd r le_rfl f]
  unfold gvE novelAt
  refine Finset.sum_congr rfl fun k _ ↦ congrArg _ (Finset.prod_congr rfl fun l hl ↦ ?_)
  have hl' : l < r := Finset.mem_range.mp hl
  by_cases hb : k.testBit l
  · simp [convE, hl', f, hb]
  · simp only [convE, hl', ↓reduceIte, f, hb, Bool.false_eq_true]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

end Pi1.Complete.Core.Values

end

/-- info: 'Pi1.Complete.Core.Values.mleE_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.mleE_eq

/-- info: 'Pi1.Complete.Core.Values.mleB_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.mleB_take

/-- info: 'Pi1.Complete.Core.Values.mleB_subsetSums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.mleB_subsetSums
