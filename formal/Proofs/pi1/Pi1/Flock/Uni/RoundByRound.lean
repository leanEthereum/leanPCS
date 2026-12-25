-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Rounds.Prob
public import Pi1.Flock.Core.Leanvm
import Pi1.Rounds.PiopSound

@[expose] public section

/-!
# A round's bad challenges, counted

A round of `ns + 1` challenges, the `i`-th with a bad set of at most `d i` elements, a function of the challenges
before it, hits one with probability at most `Σ_{i ≤ ns} d i / |E|` (`card_head_mem`, `card_hit_le`, `prob_hit_le`).
-/

namespace FlockSound.Uni

open UniSound LeanVM.Parameters LeanVM.Semantics UniStatement Finset
open scoped ENNReal

variable {κ : ℕ}

/-! ## Counting the bad challenges of a round -/

open Classical in
/-- **Tuples whose first challenge is in `A`**: at most `|A| · |E|^n` of the `|E|^(n+1)`. -/
theorem card_head_mem (n : ℕ) (A : Finset E) :
    (univ.filter fun v : Fin (n + 1) → E ↦ v 0 ∈ A).card ≤ A.card * Fintype.card E ^ n := by
  have : (univ.filter fun v : Fin (n + 1) → E ↦ v 0 ∈ A) =
      (univ.filter fun v : Fin (n + 1) → E ↦ (Fin.consEquiv (fun _ ↦ E)).symm v ∈
        A ×ˢ (univ : Finset (Fin n → E))) := by
    ext v
    simp [Fin.consEquiv]
  rw [this]
  refine (card_le_card_of_injOn (t := A ×ˢ (univ : Finset (Fin n → E)))
    (Fin.consEquiv (fun _ ↦ E)).symm (fun v hv ↦ ?_)
    (fun v _ w _ h ↦ (Fin.consEquiv (fun _ ↦ E)).symm.injective h)).trans ?_
  · simp only [coe_filter, mem_univ, true_and] at hv
    exact hv
  · rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin]

open Classical in
/-- **`n + 1` challenges, one bad set each** (a function of the challenges before it, of size at
most `d i`): at most `Σ_{i ≤ n} d i · |E|^n` of the `|E|^(n+1)` tuples hit one. -/
theorem card_hit_le : ∀ (n : ℕ) (B' : List E → Finset E) (d : ℕ → ℕ),
    (∀ pre, (B' pre).card ≤ d pre.length) →
    (univ.filter fun v : Fin (n + 1) → E ↦
      ∃ i < (List.ofFn v).length, (List.ofFn v).getD i 0 ∈ B' ((List.ofFn v).take i)).card ≤
      (∑ i ∈ range (n + 1), d i) * Fintype.card E ^ n
  | 0, B', d, hB => by
    simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one]
    refine (card_le_card_of_injOn (fun v ↦ v 0) (fun v hv ↦ ?_) (fun v _ w _ h ↦ ?_)).trans
      ((hB []).trans (le_refl _))
    · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hv
      obtain ⟨i, hi, hv⟩ := hv
      simp only [List.length_ofFn] at hi
      have : i = 0 := by omega
      subst this
      simpa [List.ofFn_succ] using hv
    · funext k
      have : k = 0 := Fin.ext (by have := k.isLt; omega)
      subst this
      exact h
  | n + 1, B', d, hB => by
    -- Split off the first challenge: hit there, or hit later in the tail's family.
    have hsplit : (univ.filter fun v : Fin (n + 2) → E ↦
        ∃ i < (List.ofFn v).length, (List.ofFn v).getD i 0 ∈ B' ((List.ofFn v).take i)) ⊆
        (univ.filter fun v : Fin (n + 2) → E ↦ v 0 ∈ B' []) ∪
          (univ.filter fun v : Fin (n + 2) → E ↦
            ∃ i < (List.ofFn (Fin.tail v)).length, (List.ofFn (Fin.tail v)).getD i 0 ∈
              B' (v 0 :: (List.ofFn (Fin.tail v)).take i)) := by
      intro v hv
      simp only [mem_filter, mem_univ, true_and, mem_union] at hv ⊢
      obtain ⟨i, hi, hv⟩ := hv
      rw [List.ofFn_succ] at hv hi
      rcases i with _ | i
      · left
        simpa using hv
      · right
        refine ⟨i, by simpa using hi, ?_⟩
        simpa [Fin.tail] using hv
    refine (card_le_card hsplit).trans ((card_union_le _ _).trans ?_)
    -- The first: `|B' []| · |E|^(n+1)`.
    have h1 : (univ.filter fun v : Fin (n + 2) → E ↦ v 0 ∈ B' []).card ≤
        d 0 * Fintype.card E ^ (n + 1) :=
      (card_head_mem (n + 1) (B' [])).trans (Nat.mul_le_mul_right _ (hB []))
    -- The second: for each first challenge, the tail's count.
    have h2 : (univ.filter fun v : Fin (n + 2) → E ↦
        ∃ i < (List.ofFn (Fin.tail v)).length, (List.ofFn (Fin.tail v)).getD i 0 ∈
          B' (v 0 :: (List.ofFn (Fin.tail v)).take i)).card ≤
        (∑ i ∈ range (n + 1), d (i + 1)) * Fintype.card E ^ (n + 1) := by
      have hcount : ∀ a : E, (univ.filter fun w : Fin (n + 1) → E ↦
          ∃ i < (List.ofFn w).length, (List.ofFn w).getD i 0 ∈ B' (a :: (List.ofFn w).take i)).card ≤
          (∑ i ∈ range (n + 1), d (i + 1)) * Fintype.card E ^ n :=
        fun a ↦ card_hit_le n (fun pre ↦ B' (a :: pre)) (fun i ↦ d (i + 1))
          fun pre ↦ by simpa using hB (a :: pre)
      calc _ = ∑ a : E, (univ.filter fun w : Fin (n + 1) → E ↦
            ∃ i < (List.ofFn w).length, (List.ofFn w).getD i 0 ∈
              B' (a :: (List.ofFn w).take i)).card := by
            rw [card_filter, ← Fintype.sum_equiv (Fin.consEquiv (fun _ ↦ E))
              (fun p ↦ if (∃ i < (List.ofFn p.2).length, (List.ofFn p.2).getD i 0 ∈
                B' (p.1 :: (List.ofFn p.2).take i)) then 1 else 0) _ (fun p ↦ by
                  simp [Fin.consEquiv, Fin.tail_cons, Fin.cons_zero])]
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun a _ ↦ (card_filter _ _).symm
        _ ≤ ∑ _a : E, (∑ i ∈ range (n + 1), d (i + 1)) * Fintype.card E ^ n :=
            Finset.sum_le_sum fun a _ ↦ hcount a
        _ = (∑ i ∈ range (n + 1), d (i + 1)) * Fintype.card E ^ (n + 1) := by
            rw [sum_const, card_univ, smul_eq_mul, pow_succ]
            ring
    calc _ ≤ d 0 * Fintype.card E ^ (n + 1) +
          (∑ i ∈ range (n + 1), d (i + 1)) * Fintype.card E ^ (n + 1) := add_le_add h1 h2
      _ = (∑ i ∈ range (n + 2), d i) * Fintype.card E ^ (n + 1) := by
        rw [sum_range_succ' (fun i ↦ d i) (n + 1)]
        ring

open Classical in
/-- **A round's error**: `ns + 1` challenges, each bad with its own family, hit one with
probability at most `Σ_{i ≤ ns} d i / |E|`. -/
theorem prob_hit_le (ns : ℕ) (B' : List E → Finset E) (d : ℕ → ℕ)
    (hB : ∀ pre, (B' pre).card ≤ d pre.length) :
    Pr{let c ← Compose.draws E (ns + 1)}[∃ i < c.length, c.getD i 0 ∈ B' (c.take i)] ≤
      ((∑ i ∈ range (ns + 1), d i : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) :=
  prEvent_draws_le_of_card ns _ _ (card_hit_le ns B' d hB)

end FlockSound.Uni

end

/-- info: 'FlockSound.Uni.card_hit_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FlockSound.Uni.card_hit_le

/-- info: 'FlockSound.Uni.prob_hit_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FlockSound.Uni.prob_hit_le
