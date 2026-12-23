-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Rate.Fresh
public import Pi1.Sound.Rate.Count

/-!
# Fresh wide draws

`freshRate_le` with bad sets of challenge tuples (`card_chals_le`): **`freshChals_le`**: in a recorded game of at most
`Q` calls, a message gets its first rate answer whose `1 ≤ count ≤ 5` challenges fall in a set of at most `c` tuples
(of the rate evaluations before and the message) with probability at most `Q · c / 2^192 + Q² / 2^508`.
-/

@[expose] public section

/- The enumerations of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

namespace Pi1.Sound.Rate

open LeanVM LeanVM.Parameters LeanVM.Protocol.Compile LeanPcs

/-- **The bad rate answers of bad challenge tuples**: the answer's `count H m` challenges are in `S H m`. -/
def chalsBad (count : RateEvals → Bytes → ℕ) (S : RateEvals → Bytes → Finset (List E)) : RateBadSet :=
  fun H m a ↦ chalsOf (count H m) a ∈ S H m

set_option exponentiation.threshold 1024 in
open Classical in
/-- **Fresh wide draws, in the random-permutation model.** -/
theorem freshChals_le {α : Type} (G : Rpm.Comp α) {Q : ℕ}
    (hG : G.QueryCostAtMost Rpm.permutationCallCost Q)
    (count : RateEvals → Bytes → ℕ) (hcount : ∀ H m, 1 ≤ count H m ∧ count H m ≤ 5)
    (S : RateEvals → Bytes → Finset (List E)) {c : ℕ} (hc : ∀ H m, (S H m).card ≤ c) :
    Rpm.Pr (Rpm.run (Security.Frame.recorded G)) (fun p ↦ FreshRateBad (chalsBad count S) (commitQueries p.2)) ≤
      (Q : ℚ) * c / 2 ^ 192 + (Q : ℚ) ^ 2 / 2 ^ 508 := by
  have hb : ∀ (L : RateEvals) m, L.length < Q → Fintype.card {a // chalsBad count S L m a} ≤ c * 2 ^ 896 := by
    intro L m _
    rw [Fintype.card_subtype]
    refine (Finset.card_le_card fun a ha ↦ ?_).trans ((card_chals_le (hcount L m).2 (S L m)).trans
      (Nat.mul_le_mul (hc L m) (Nat.pow_le_pow_right Nat.two_pos ?_)))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha
    have := (hcount L m).1
    omega
  refine (freshRate_le G hG _ hb).trans (le_of_eq ?_)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show (2 : ℚ) ^ 1088 = 2 ^ 192 * 2 ^ 896 by rw [← pow_add],
    ← mul_assoc, mul_div_mul_right _ _ (by positivity)]

end Pi1.Sound.Rate

/-- info: 'Pi1.Sound.Rate.freshChals_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Rate.freshChals_le

end
