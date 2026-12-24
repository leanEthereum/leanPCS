-- New here: the prover's coset evaluations are the polynomial's values (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Basic

/-!
# The prover's values on cosets

**`valuesOnK_getD`**: entry `i < 2^p` of `valuesOnK m c first p` (`2^p ∣ first`) is the novel polynomial of the
`2^m` coefficients `c` at `ω_(first + i)`, for `m ≤ p` (the transform on each coset of `V_m`) and for `p < m` (the
coefficients folded onto the coset by the digits `w_(p+l)`, constant there). **`valuesOnE_getD`**: the same over `E`,
limb by limb, at `ofK ω_(first + i)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover
open Base.Novel (nov)
open Base.Novel (nov_eval_K nov_eval_ofK values_getD_nov_K getD_ofFn)

/-! ## Arrays -/

/-- Below `a.size`, `a ++ b` reads `a`. -/
theorem getD_append_of_lt {α : Type} (a b : Array α) {i : ℕ} (h : i < a.size) (d : α) :
    (a ++ b).getD i d = a.getD i d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_append_left h]

/-- From `a.size` on, `a ++ b` reads `b`. -/
theorem getD_append_of_ge {α : Type} (a b : Array α) {i : ℕ} (h : a.size ≤ i) (d : α) :
    (a ++ b).getD i d = b.getD (i - a.size) d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_append_right h]

/-- Blocks of `2^m` entries appended: entry `i` is entry `i % 2^m` of block `i / 2^m`. -/
theorem foldl_append_blocks {α : Type} (m : ℕ) (blk : ℕ → Array α) (hb : ∀ j, (blk j).size = 2 ^ m) :
    ∀ n, ((List.range n).foldl (fun acc j ↦ acc ++ blk j) #[]).size = n * 2 ^ m ∧
      ∀ i < n * 2 ^ m, ∀ d, ((List.range n).foldl (fun acc j ↦ acc ++ blk j) #[]).getD i d =
        (blk (i / 2 ^ m)).getD (i % 2 ^ m) d
  | 0 => ⟨by simp, fun i hi ↦ by simp at hi⟩
  | n + 1 => by
    obtain ⟨hs, hg⟩ := foldl_append_blocks m blk hb n
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by rw [Array.size_append, hs, hb]; ring, fun i hi d ↦ ?_⟩
    by_cases hlt : i < n * 2 ^ m
    · rw [getD_append_of_lt _ _ (by rw [hs]; exact hlt), hg i hlt]
    · rw [getD_append_of_ge _ _ (by rw [hs]; omega), hs]
      have hpos : 0 < 2 ^ m := by positivity
      have hr : i - n * 2 ^ m < 2 ^ m := by rw [add_mul, one_mul] at hi; omega
      have hi' : i = 2 ^ m * n + (i - n * 2 ^ m) := by rw [mul_comm]; omega
      have hq : i / 2 ^ m = n := by
        rw [hi', Nat.mul_add_div hpos, Nat.div_eq_of_lt hr, add_zero]
      have hmod : i % 2 ^ m = i - n * 2 ^ m := by
        rw [hi', Nat.mul_add_mod, Nat.mod_eq_of_lt hr]; omega
      rw [hq, hmod]

/-! ## Sums and bits -/

/-- **Reindexing by blocks**: `Σ_(j < P n) f j = Σ_(b < n) Σ_(a < P) f (a + P b)`. -/
theorem sum_range_mul_blocks {M : Type} [AddCommMonoid M] (f : ℕ → M) (P : ℕ) :
    ∀ n, ∑ j ∈ range (P * n), f j = ∑ b ∈ range n, ∑ a ∈ range P, f (a + P * b)
  | 0 => by simp
  | n + 1 => by
    rw [show P * (n + 1) = P * n + P by ring, Finset.sum_range_add, sum_range_mul_blocks f P n,
      Finset.sum_range_succ]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by rw [add_comm]

/-- `X_(a + 2^p b) = X_a · Π_(bit l of b) w_(p+l)` (`a < 2^p`). -/
theorem X_split (p q : ℕ) {a : ℕ} (b : ℕ) (ha : a < 2 ^ p) (x : K) :
    Base.Ntt.X (p + q) (a + 2 ^ p * b) x =
      Base.Ntt.X p a x * ∏ l ∈ range q, (if b.testBit l then sMap^[p + l] x else 1) := by
  unfold Base.Ntt.X
  rw [Finset.prod_range_add]
  have hbit : ∀ t, (a + 2 ^ p * b).testBit t = if t < p then a.testBit t else b.testBit (t - p) := by
    intro t; rw [add_comm]; exact Nat.testBit_two_pow_mul_add b ha t
  congr 1
  · exact Finset.prod_congr rfl fun t ht ↦ by
      have h := Finset.mem_range.mp ht
      simp only [hbit, h, ↓reduceIte]
  · exact Finset.prod_congr rfl fun l _ ↦ by
      have h : ¬ p + l < p := by omega
      simp only [hbit, h, ↓reduceIte, Nat.add_sub_cancel_left]

/-- `Nat.fold` of a sum is the sum. -/
theorem fold_add_eq_sum {M : Type} [AddCommMonoid M] (g : ℕ → M) :
    ∀ n, Nat.fold n (fun b _ acc ↦ acc + g b) 0 = ∑ b ∈ range n, g b
  | 0 => by simp
  | n + 1 => by rw [Nat.fold_succ, fold_add_eq_sum g n, Finset.sum_range_succ]

/-- The doubled products' array. -/
def weightsOf (ds : List K) : Array K := ds.foldl (fun acc d ↦ acc ++ acc.map (· * d)) #[(1 : K)]

theorem getD_map_lt (a : Array K) (f : K → K) {i : ℕ} (h : i < a.size) : (a.map f).getD i 0 = f (a.getD i 0) := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem h]
  rfl

/-- **The doubled products**: `2^|ds|` entries, entry `b` is `Π_(bit l of b) ds_l`. -/
theorem weightsOf_spec (ds : List K) : (weightsOf ds).size = 2 ^ ds.length ∧ ∀ b < 2 ^ ds.length,
    (weightsOf ds).getD b 0 = ∏ l ∈ range ds.length, (if b.testBit l then ds.getD l 0 else 1) := by
  induction ds using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, fun b hb ↦ ?_⟩
    have : b = 0 := by simpa using hb
    subst this; rfl
  | append_singleton L d ih =>
    obtain ⟨hs, hg⟩ := ih
    have hW : weightsOf (L ++ [d]) = weightsOf L ++ (weightsOf L).map (· * d) := by
      unfold weightsOf; rw [List.foldl_append]; rfl
    have hlen : (L ++ [d]).length = L.length + 1 := by simp
    have hgl : ∀ l < L.length, (L ++ [d]).getD l 0 = L.getD l 0 := fun l hl ↦ List.getD_append _ _ _ _ hl
    have hgd : (L ++ [d]).getD L.length 0 = d := by
      rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
    refine ⟨by rw [hW, Array.size_append, Array.size_map, hs, hlen, pow_succ]; ring, fun b hb ↦ ?_⟩
    rw [hlen, pow_succ] at hb
    rw [hW, hlen, Finset.prod_range_succ, hgd]
    by_cases hlo : b < 2 ^ L.length
    · rw [getD_append_of_lt _ _ (by rw [hs]; exact hlo), hg b hlo, Nat.testBit_eq_false_of_lt hlo]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      exact Finset.prod_congr rfl fun l hl ↦ by rw [hgl l (Finset.mem_range.mp hl)]
    · have hb' : b - 2 ^ L.length < 2 ^ L.length := by omega
      have hbe : b = 2 ^ L.length + (b - 2 ^ L.length) := by omega
      rw [getD_append_of_ge _ _ (by rw [hs]; omega), hs, getD_map_lt _ _ (by rw [hs]; exact hb'), hg _ hb']
      have hbit : b.testBit L.length = true := by
        rw [hbe, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hb']; rfl
      simp only [hbit, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.mp hl
      rw [hgl l hl', hbe, Nat.testBit_two_pow_add_gt hl', ← hbe]

/-! ## `valuesOnK` -/

theorem two_pow_dvd_of_le {p m first : ℕ} (hm : m ≤ p) (h : 2 ^ p ∣ first) : 2 ^ m ∣ first :=
  (Nat.pow_dvd_pow 2 hm).trans h

/-- `(2^p c + i) >>> (p + l) = (2^p c) >>> (p + l)` for `i < 2^p`. -/
theorem shift_add_small {p l first i : ℕ} (hdiv : 2 ^ p ∣ first) (hi : i < 2 ^ p) :
    (first + i) >>> (p + l) = first >>> (p + l) := by
  obtain ⟨c, rfl⟩ := hdiv
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hi, add_zero,
    Nat.mul_div_cancel_left _ (by positivity)]

/-- **`valuesOnK`'s entries** are the polynomial's values at `ω_(first + i)`. -/
theorem valuesOnK_getD {m : ℕ} (hm : m ≤ basisSize) (c : Array K) (hc : c.size = 2 ^ m) {first p : ℕ}
    (hdiv : 2 ^ p ∣ first) (hlt : first + 2 ^ p ≤ 2 ^ basisSize) {i : ℕ} (hi : i < 2 ^ p) :
    (valuesOnK m c first p).getD i 0 = (nov 0 m fun j ↦ c.getD j 0).eval (point (first + i)) := by
  unfold valuesOnK
  split_ifs with hmp
  · have hb := foldl_append_blocks m (fun j ↦ values m (pointK (first + j * 2 ^ m)) c)
      (fun j ↦ by rw [Base.Ntt.values_size, hc]) (2 ^ (p - m))
    have hn : 2 ^ (p - m) * 2 ^ m = 2 ^ p := by rw [← pow_add]; congr 1; omega
    rw [hb.2 i (by rw [hn]; exact hi), values_getD_nov_K hm _ c hc (Nat.mod_lt _ (by positivity)), pointK_eq]
    congr 1
    have hd : 2 ^ m ∣ first + i / 2 ^ m * 2 ^ m :=
      Nat.dvd_add (two_pow_dvd_of_le hmp hdiv) (Nat.dvd_mul_left _ _)
    rw [← point_add_of_dvd hd (Nat.mod_lt _ (by positivity)), add_assoc, Nat.div_add_mod']
  · have hpm : p < m := by omega
    have hds : ((List.range (m - p)).map fun l ↦ wK (p + l) (point first)).length = m - p := by simp
    rw [values_getD_nov_K (by omega) _ _ (by simp) hi, pointK_eq,
      ← point_add_of_dvd hdiv hi, nov_eval_K, nov_eval_K]
    have hsplit : 2 ^ m = 2 ^ p * 2 ^ (m - p) := by rw [← pow_add]; congr 1; omega
    rw [hsplit, sum_range_mul_blocks _ (2 ^ p) (2 ^ (m - p)), Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' := Finset.mem_range.mp ha
    rw [getD_ofFn _ ha', fold_add_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb' := Finset.mem_range.mp hb
    have hX := X_split p (m - p) b ha' (point (first + i))
    rw [show p + (m - p) = m by omega] at hX
    rw [hX]
    have hwt := (weightsOf_spec ((List.range (m - p)).map fun l ↦ wK (p + l) (point first))).2 b
      (by rw [hds]; exact hb')
    unfold weightsOf at hwt
    rw [hwt, hds]
    have hw : ∀ l ∈ range (m - p), (if b.testBit l then sMap^[p + l] (point (first + i)) else 1) =
        (if b.testBit l then ((List.range (m - p)).map fun l ↦ wK (p + l) (point first)).getD l 0 else 1) := by
      intro l hl
      have hl' := Finset.mem_range.mp hl
      have hpl : p + l ≤ basisSize := by omega
      have hfi : first + i < 2 ^ basisSize := by omega
      rw [iterate_pointK hfi hpl, shift_add_small hdiv hi]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl', Option.map_some,
        Option.getD_some]
      have hf : first < 2 ^ basisSize := by have := Nat.one_le_two_pow (n := p); omega
      have hw := wK_pointK (n := first) (k := p + l) hf hpl
      rw [pointK_eq, pointK_eq] at hw
      rw [hw]
    rw [Finset.prod_congr rfl hw]
    ring

/-! ## Sizes -/

/-- `valuesOnK` has `2^p` entries. -/
theorem valuesOnK_size (m : ℕ) (c : Array K) (hc : c.size = 2 ^ m) (first p : ℕ) :
    (valuesOnK m c first p).size = 2 ^ p := by
  unfold valuesOnK
  split_ifs with hmp
  · rw [(foldl_append_blocks m (fun j ↦ values m (pointK (first + j * 2 ^ m)) c)
      (fun j ↦ by rw [Base.Ntt.values_size, hc]) (2 ^ (p - m))).1, ← pow_add]
    congr 1; omega
  · rw [Base.Ntt.values_size, Array.size_ofFn]

/-! ## Over `E` -/

theorem ofK_mul_limbs (a : K) (y : E) : ofK a * y = E.ofLimbs (a * y.c0) (a * y.c1) (a * y.c2) := by
  rw [E.mul_def]
  apply E.ext_c <;> simp

theorem sum_limbs (s : Finset ℕ) (f : ℕ → E) :
    ∑ j ∈ s, f j = E.ofLimbs (∑ j ∈ s, (f j).c0) (∑ j ∈ s, (f j).c1) (∑ j ∈ s, (f j).c2) := by
  induction s using Finset.induction_on with
  | empty => simp [E.zero_def]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj, ih]
    apply E.ext_c <;> simp

/-- **A novel polynomial over `E` at a point of `K`**, limb by limb. -/
theorem nov_eval_ofK_limbs (m : ℕ) (f : ℕ → E) (x : K) :
    (nov 0 m f).eval (ofK x) = E.ofLimbs ((nov 0 m fun j ↦ (f j).c0).eval x)
      ((nov 0 m fun j ↦ (f j).c1).eval x) ((nov 0 m fun j ↦ (f j).c2).eval x) := by
  rw [nov_eval_ofK, nov_eval_K, nov_eval_K, nov_eval_K, sum_limbs]
  apply E.ext_c <;> simp [ofK_mul_limbs]

/-- `getD` commutes with mapping a `g` with `g 0 = 0`. -/
theorem getD_map_limb (a : Array E) (g : E → K) (hg : g 0 = 0) (j : ℕ) : (a.map g).getD j 0 = g (a.getD j 0) := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  generalize a[j]? = x
  cases x <;> simp [hg]

/-- **`valuesOnE`'s entries** are the polynomial's values at `ofK ω_(first + i)`. -/
theorem valuesOnE_getD {m : ℕ} (hm : m ≤ basisSize) (c : Array E) (hc : c.size = 2 ^ m) {first p : ℕ}
    (hdiv : 2 ^ p ∣ first) (hlt : first + 2 ^ p ≤ 2 ^ basisSize) {i : ℕ} (hi : i < 2 ^ p) :
    (valuesOnE m c first p).getD i 0 = (nov 0 m fun j ↦ c.getD j 0).eval (ofK (point (first + i))) := by
  have hE : valuesOnE m c first p = Array.ofFn (n := (valuesOnK m (c.map (·.c0)) first p).size) fun i ↦
      ⟨(valuesOnK m (c.map (·.c0)) first p).getD i.val 0, (valuesOnK m (c.map (·.c1)) first p).getD i.val 0,
        (valuesOnK m (c.map (·.c2)) first p).getD i.val 0⟩ := rfl
  rw [hE]
  have hs : ∀ (g : E → K), ((valuesOnK m (c.map g) first p)).size = 2 ^ p :=
    fun g ↦ valuesOnK_size m _ (by rw [Array.size_map, hc]) first p
  rw [getD_ofFn _ (by rw [hs]; exact hi), nov_eval_ofK_limbs]
  have hv := fun (g : E → K) (hg : g 0 = 0) ↦ valuesOnK_getD hm (c.map g) (by rw [Array.size_map, hc]) hdiv hlt hi
  rw [hv _ E.c0_zero, hv _ E.c1_zero, hv _ E.c2_zero]
  simp only [getD_map_limb c _ E.c0_zero, getD_map_limb c _ E.c1_zero, getD_map_limb c _ E.c2_zero]

end Pi1.Complete.Core.Quot

end

/-- info: 'Pi1.Complete.Core.Quot.valuesOnK_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.valuesOnK_getD

/-- info: 'Pi1.Complete.Core.Quot.valuesOnE_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.valuesOnE_getD
