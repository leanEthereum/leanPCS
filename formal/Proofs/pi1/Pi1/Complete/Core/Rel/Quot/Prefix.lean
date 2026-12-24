-- New here: `prefixQuotient` on a numerator vanishing on `V_r` (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Div

/-!
# `prefixQuotient` on a numerator vanishing on `V_r`

`prefixSizes count grain` is the binary of `⌈count / 2^grain⌉`, shifted by `grain`: its exponents strictly decrease,
the last is the least, and they sum to at least `count` (`prefixSizes_desc`, `T_prefixSizes`).
**`prefixQuotient_exact`**: if every piece is a numerator `N`'s values over `w_r` at its points, `N` vanishing on
`V_r` and of degree below `count + 2^r`, then the quotient is the polynomial `Q` with `N = Q · w_r`: its coefficients
`q` (zero from `count` on), its check holds, it fits.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover
open Membership.Completeness.Novel (nov nov_extend natDegree_nov_lt)

/-! ## Bits -/

/-- **A number is the sum of its bits' powers.** -/
theorem sum_bits : ∀ (N n : ℕ), n < 2 ^ N → ∑ b ∈ range N, (if n.testBit b then 2 ^ b else 0) = n
  | 0, n, h => by simp at h; simp [h]
  | N + 1, n, h => by
    rw [Finset.sum_range_succ']
    have ih := sum_bits N (n / 2) (by rw [pow_succ] at h; omega)
    have e : ∀ b ∈ range N, (if n.testBit (b + 1) then 2 ^ (b + 1) else 0) =
        2 * (if (n / 2).testBit b then 2 ^ b else 0) := by
      intro b _
      rw [Nat.testBit_succ]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ih, Nat.testBit_zero]
    split_ifs with h0 <;> simp at h0 <;> omega

theorem list_sum_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ b ∈ range n, f b
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n, Finset.sum_range_succ]; simp

/-! ## `prefixSizes` -/

/-- `prefix_sizes`' count of blocks of `2^grain`: `⌈max(count, 1) / 2^grain⌉`. -/
def units (count grain : ℕ) : ℕ := (max count 1 + 2 ^ grain - 1) / 2 ^ grain

theorem prefixSizes_eq (count grain : ℕ) : prefixSizes count grain =
    (List.range 64).reverse.filterMap fun b ↦ if (units count grain).testBit b then some (b + grain) else none := rfl

theorem mem_prefixSizes {count grain e : ℕ} (h : e ∈ prefixSizes count grain) :
    ∃ b < 64, (units count grain).testBit b = true ∧ e = b + grain := by
  rw [prefixSizes_eq, List.mem_filterMap] at h
  obtain ⟨b, hb, he⟩ := h
  rw [List.mem_reverse, List.mem_range] at hb
  split_ifs at he with hbit
  · exact ⟨b, hb, hbit, (Option.some.inj he).symm⟩

/-- **The exponents strictly decrease.** -/
theorem prefixSizes_desc (count grain : ℕ) : (prefixSizes count grain).Pairwise (· > ·) := by
  rw [prefixSizes_eq]
  refine List.Pairwise.filterMap (R := fun a b : ℕ ↦ a > b) _ (fun a a' haa' b hb b' hb' ↦ ?_) ?_
  · split_ifs at hb hb'
    simp only [Option.mem_def, Option.some.injEq] at hb hb'
    subst hb; subst hb'
    omega
  · rw [List.pairwise_reverse]
    exact (List.pairwise_lt_range).imp fun h ↦ h

theorem sum_filterMap (u grain : ℕ) : ∀ l : List ℕ,
    ((l.filterMap fun b ↦ if u.testBit b then some (b + grain) else none).map (2 ^ ·)).sum =
      (l.map fun b ↦ if u.testBit b then 2 ^ (b + grain) else 0).sum
  | [] => rfl
  | b :: l => by
    rw [List.filterMap_cons, List.map_cons, List.sum_cons]
    split_ifs with h <;> simp [sum_filterMap u grain l]

/-- **They sum to `units · 2^grain`.** -/
theorem T_prefixSizes {count grain : ℕ} (hu : units count grain < 2 ^ 64) :
    T (prefixSizes count grain) = units count grain * 2 ^ grain := by
  unfold T
  rw [prefixSizes_eq, sum_filterMap, List.map_reverse, List.sum_reverse, list_sum_range]
  have e : ∀ b ∈ range 64, (if (units count grain).testBit b then 2 ^ (b + grain) else 0) =
      (if (units count grain).testBit b then 2 ^ b else 0) * 2 ^ grain := by
    intro b _; split_ifs <;> ring
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul, sum_bits 64 _ hu]

theorem count_le_units (count grain : ℕ) : count ≤ units count grain * 2 ^ grain := by
  unfold units
  have hpos : 0 < 2 ^ grain := by positivity
  have := Nat.div_add_mod (max count 1 + 2 ^ grain - 1) (2 ^ grain)
  have := Nat.mod_lt (max count 1 + 2 ^ grain - 1) hpos
  rw [mul_comm]
  omega

theorem units_le (count grain : ℕ) : units count grain * 2 ^ grain ≤ max count 1 + 2 ^ grain := by
  unfold units
  rw [mul_comm]
  exact (Nat.mul_div_le _ _).trans (Nat.sub_le _ _)

/-- The last exponent of a strictly decreasing list is the least. -/
theorem getLast_le : ∀ (L : List ℕ), L.Pairwise (· > ·) → ∀ e ∈ L, L.getLast?.getD 0 ≤ e
  | [], _, e, he => by simp at he
  | [a], _, e, he => by simp at he; subst he; simp
  | a :: b :: L, hd, e, he => by
    rw [List.pairwise_cons] at hd
    have ih := getLast_le (b :: L) hd.2
    rw [List.getLast?_cons_cons]
    rcases List.mem_cons.mp he with rfl | he'
    · have := ih b (by simp)
      have := hd.1 b (by simp)
      omega
    · exact ih e he'

theorem dvd_T {L : List ℕ} {g : ℕ} (h : ∀ e ∈ L, g ≤ e) : 2 ^ g ∣ T L := by
  unfold T
  exact List.dvd_sum fun x hx ↦ by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact Nat.pow_dvd_pow 2 (h e he)

/-! ## `prefixQuotient` -/

/-- **`prefixQuotient` on a numerator vanishing on `V_d`** (`d ≤ r`, the pieces divided by `w_d`): the quotient is `Q`
with `N = Q · w_d`, `Q`'s coefficients `q` zero from `count` on; its check holds and it fits. -/
theorem prefixQuotient_exact {r d count : ℕ} {piece : ℕ → ℕ → Array E} {N : E[X]} (hr : r ≤ 32) (hd : d ≤ r)
    (hc : count + 2 ^ r ≤ 2 ^ 32) (hvan : ∀ j < 2 ^ d, N.eval (ofK (point j)) = 0)
    (hdeg : N.natDegree < count + 2 ^ d)
    (hpiece : ∀ first p, p ≤ r → 2 ^ p ∣ first → 2 ^ r ≤ first → first + 2 ^ p ≤ 2 ^ basisSize →
      (piece first p).size = 2 ^ p ∧ ∀ i < 2 ^ p,
        (piece first p).getD i 0 = N.eval (ofK (point (first + i))) * wInv d (first + i)) :
    ∃ q : ℕ → E, (∀ a, count ≤ a → q a = 0) ∧ N = nov 0 basisSize q * digitPoly d ∧
      (prefixQuotient r count piece).novel =
        Array.ofFn (n := T (prefixSizes count (r - 2))) (fun a ↦ q a.val) ∧
      (prefixQuotient r count piece).holds = true ∧ (prefixQuotient r count piece).fits = true := by
  have h36 : basisSize = 36 := rfl
  have h32 : (2 : ℕ) ^ 32 < 2 ^ basisSize := by rw [h36]; norm_num
  have hdr : 2 ^ d ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hd
  obtain ⟨Q, hNQ, hQ⟩ := div_of_vanishing (by omega) hvan hdeg
  obtain ⟨q, hq, hqz⟩ := exists_nov basisSize Q (by
    rcases hQ with h | h
    · have hc' : count ≤ 2 ^ 32 := le_trans (Nat.le_add_right _ _) hc
      exact lt_of_lt_of_le h (hc'.trans h32.le)
    · rw [h, natDegree_zero]; positivity)
  have hqc : ∀ a, count ≤ a → q a = 0 := by
    intro a ha
    by_cases hlt : a < 2 ^ basisSize
    · exact nov_coeff_zero basisSize q count (by rw [hq]; exact hQ) a hlt ha
    · exact hqz a (by omega)
  refine ⟨q, hqc, by rw [hq]; exact hNQ, ?_⟩
  have hu1 := count_le_units count (r - 2)
  have hu2 := units_le count (r - 2)
  have hpow : 2 ^ (r - 2) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hu : units count (r - 2) < 2 ^ 64 := by
    have : 1 ≤ 2 ^ (r - 2) := Nat.one_le_two_pow
    have : units count (r - 2) ≤ units count (r - 2) * 2 ^ (r - 2) := Nat.le_mul_of_pos_right _ (by omega)
    have : (2 : ℕ) ^ 32 < 2 ^ 64 := by norm_num
    have : max count 1 ≤ count + 1 := by omega
    omega
  have hT := T_prefixSizes hu
  have hTle : T (prefixSizes count (r - 2)) ≤ 2 ^ 32 + 1 := by
    rw [hT]; have : max count 1 ≤ count + 1 := by omega
    omega
  have hcount : count ≤ T (prefixSizes count (r - 2)) := by rw [hT]; exact hu1
  have hd := prefixSizes_desc count (r - 2)
  have hex32 : ∀ j < (prefixSizes count (r - 2)).length, ex (prefixSizes count (r - 2)) j ≤ 32 := by
    intro j hj
    by_contra hc'
    have := S_le_T (prefixSizes count (r - 2)) (j + 1)
    have := S_succ (prefixSizes count (r - 2)) hj
    have : 2 ^ 33 ≤ 2 ^ ex (prefixSizes count (r - 2)) j := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hgle : ∀ e ∈ prefixSizes count (r - 2),
      min (min ((prefixSizes count (r - 2)).getLast?.getD 0) r) 6 ≤ e :=
    fun e he ↦ (min_le_left _ _).trans ((min_le_left _ _).trans (getLast_le _ hd e he))
  have hhead : (prefixSizes count (r - 2)).headD 0 = ex (prefixSizes count (r - 2)) 0 := by
    unfold ex; cases prefixSizes count (r - 2) <;> rfl
  have hbase_le : 2 ^ max r ((prefixSizes count (r - 2)).headD 0 + 1) ≤ 2 ^ 33 := by
    apply Nat.pow_le_pow_right (by norm_num)
    rcases Nat.eq_zero_or_pos (prefixSizes count (r - 2)).length with h0 | hpos
    · rw [hhead]; unfold ex
      rw [List.length_eq_zero_iff] at h0; rw [h0]; simp; omega
    · rw [hhead]; have := hex32 0 hpos; omega
  have hbase_ge : 2 ^ r ≤ 2 ^ max r ((prefixSizes count (r - 2)).headD 0 + 1) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have hg6 : 2 ^ min (min ((prefixSizes count (r - 2)).getLast?.getD 0) r) 6 ≤ 64 :=
    (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)).trans (by norm_num)
  have hfit : 2 ^ max r ((prefixSizes count (r - 2)).headD 0 + 1) + T (prefixSizes count (r - 2)) +
      2 ^ min (min ((prefixSizes count (r - 2)).getLast?.getD 0) r) 6 ≤ 2 ^ basisSize := by
    have : (2 : ℕ) ^ 33 + (2 ^ 32 + 1) + 64 ≤ 2 ^ basisSize := by rw [h36]; norm_num
    omega
  exact quotientOn_exact (cap := r) hd
    (fun j hj ↦ by have := hex32 j hj; rw [h36]; omega)
    (by rw [← hhead]; exact Nat.pow_dvd_pow 2 (le_max_right _ _))
    (Nat.dvd_add (Nat.pow_dvd_pow 2 (((min_le_left _ _).trans (min_le_right _ _)).trans (le_max_left _ _)))
      (dvd_T hgle))
    hfit hcount hqc ((min_le_left _ _).trans (min_le_right _ _))
    (fun first p h0 h1 h2 h3 ↦ by
      obtain ⟨hs, hg⟩ := hpiece first p h0 h1 (by omega) (by omega)
      refine ⟨hs, fun i hi ↦ ?_⟩
      rw [hg i hi, hq, piece_of_div (by omega) (by omega) (by omega) hNQ])

end Pi1.Complete.Core.Quot

end

/-- info: 'Pi1.Complete.Core.Quot.prefixQuotient_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.prefixQuotient_exact

/-- info: 'Pi1.Complete.Core.Quot.T_prefixSizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.T_prefixSizes
