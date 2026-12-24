-- New here: the lincheck's folds of the top variables, as sums.
module

public import Pi1.Complete.Core.Flock.Algebra

/-!
# Folding the top variables

`new.foldl foldTop t` folds `t`'s top `new.length` variables at `new` (the first folds the top one): entry `i` is
`Σ_w eq(new.reverse, w) t(i + 2^a w)` (`foldTops_getD`), `a` the variables left.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.FlockProver Finset UniSound

/-- On the low half, adding a coordinate `r` multiplies `cubeEq` by `1 + r`. -/
theorem cubeEq_snoc_low (ps : List E) (r : E) {x : ℕ} (hx : x < 2 ^ ps.length) :
    cubeEq (ps ++ [r]) (ps.length + 1) x = cubeEq ps ps.length x * (1 + r) := by
  rw [FlockSound.Uni.tx_cubeEq_snoc, Nat.testBit_lt_two_pow hx]
  simp

/-- On the high half, adding a coordinate `r` multiplies `cubeEq` by `r`. -/
theorem cubeEq_snoc_high (ps : List E) (r : E) {x : ℕ} (hx : x < 2 ^ ps.length) :
    cubeEq (ps ++ [r]) (ps.length + 1) (2 ^ ps.length + x) = cubeEq ps ps.length x * r := by
  rw [FlockSound.Uni.tx_cubeEq_snoc, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx,
    FlockSound.Uni.tx_cubeEq_two_pow_add]
  simp only [Bool.not_false, ↓reduceIte]
  linear_combination (cubeEq ps ps.length x) * FlockSound.Uni.two_eq_zero_E

/-- **The folds of the top variables**: entry `i` of `t` folded at `new` is `Σ_w eq(new.reverse, w) t(i + 2^a w)`. -/
theorem foldTops_getD : ∀ (new : List E) (a : ℕ) (t : Array E), t.size = 2 ^ (a + new.length) →
    ∀ i < 2 ^ a, (new.foldl foldTop t).getD i 0 =
      ∑ w ∈ range (2 ^ new.length), cubeEq new.reverse new.length w * t.getD (i + 2 ^ a * w) 0
  | [], a, t, _, i, _ => by simp [cubeEq]
  | r :: rest, a, t, ht, i, hi => by
    have hhalf : t.size / 2 = 2 ^ (a + rest.length) := by
      rw [ht, List.length_cons, ← add_assoc, pow_succ]; omega
    rw [List.foldl_cons, foldTops_getD rest a (foldTop t r) (by rw [foldTop_size, hhalf]) i hi,
      List.reverse_cons, List.length_cons, pow_succ, mul_two, sum_range_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Finset.mem_range] at hw
    have hlen : rest.reverse.length = rest.length := List.length_reverse
    have hj : i + 2 ^ a * w < t.size / 2 := by
      rw [hhalf, pow_add]
      have : 2 ^ a * w + 2 ^ a ≤ 2 ^ a * 2 ^ rest.length := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hw
      omega
    rw [foldTop_getD t r hj, ← hlen, cubeEq_snoc_low _ r (by rw [hlen]; exact hw),
      cubeEq_snoc_high _ r (by rw [hlen]; exact hw), hlen, hhalf,
      show i + 2 ^ a * (2 ^ rest.length + w) = 2 ^ (a + rest.length) + (i + 2 ^ a * w) by ring]
    ring

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.foldTops_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.foldTops_getD
