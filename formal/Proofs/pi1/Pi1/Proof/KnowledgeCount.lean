module

public import Pi1.Proof.KnowledgeErrors
public import Pi1.Proof.KnowledgeProg
import Common.FieldLaws
public import Pi1.Proof.FiatShamir.Verifier

/-!
# π1's counts for the chain

The chain counts rate answers. A round whose challenges turn a lost state into a won one with probability at most
`e / |E|` has at most `e · 2^896` such answers (`ncard_turn_le`). Only rounds `0` and `1` name a commitment, so two
candidates each bound their words (`listBound`), and the chain's sum over rounds is at most four times the sum of the
rounds' counts (`chainSum_le`). The rounds' errors add up to `pi1Error` (`sum_roundError`).
-/

@[expose] public section

namespace Pi1.Proof.Knowledge

open LeanVM.Parameters Spec.Pi1 Pi1.Statement Finset Pi2.Rounds Pi2.Chain PcsUse.Rate Pi1.Proof.FiatShamir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open scoped ENNReal

/-- The candidates of the words at round `k`, two under the commitments of rounds `0` and `1`, one after. -/
def listsOf (k : ℕ) : ℕ := if k < 2 then 2 else 1

/-- The shapes of the commitments, `C1` in round `0` and `C2` in round `1`. -/
def shapesOf (L : Layout) (k : ℕ) : Option Spec.LeanPcs.Shape :=
  if k = 0 then some (stackShape L c1) else if k = 1 then some (stackShape L c2) else none

theorem listBound (rounds : List RoundSpec) (L : Layout) :
    ListBound (specOf rounds chainLayout (shapesOf L) labelOf) listsOf := by
  refine ⟨fun k ↦ by unfold listsOf; split_ifs <;> omega, fun k chunk sh cm h ↦ ?_⟩
  simp only [specOf, shapesOf] at h
  unfold listsOf
  split_ifs at h with h0 h1 <;> simp_all

theorem prod_listsOf_le (j : ℕ) : ((List.range (j + 1)).map listsOf).prod ≤ 4 := by
  have h : ∀ j, ((List.range (j + 1)).map listsOf).prod = if j = 0 then 2 else 4 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      unfold listsOf
      split_ifs <;> simp_all
  rw [h]
  split_ifs <;> omega

/-- **The chain's sum over rounds** is at most four times the sum of the counts. -/
theorem chainSum_le (B : ℕ → ℕ) (n : ℕ) : chainSum listsOf B n ≤ 4 * ∑ j ∈ range n, B j := by
  rw [chainSum, mul_sum]
  exact sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (prod_listsOf_le j)

open Classical in
/-- **A round's error as a count.** An error of at most `e / |E|` over `n ≤ 5` uniform challenges is at most
`e · 2^896` rate answers. -/
theorem ncard_turn_le {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 5) (P : List E → Prop) {e : ℕ}
    (h : Pr{let x ← Pi1.Rounds.draws E n}[P x] ≤ (e : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞)) :
    {a : RateAns | P (chalsOf n a)}.ncard ≤ e * 2 ^ 896 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hc : (univ.filter fun v : Fin (k + 1) → E ↦ P (List.ofFn v)).card ≤ e * (2 ^ 192) ^ k := by
    rw [Pi1.Rounds.prEvent_draws_card] at h
    have hE : (Fintype.card E : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hE' : (Fintype.card E : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have h2 := mul_le_mul_left h ((Fintype.card E : ℝ≥0∞) ^ (k + 1))
    rw [ENNReal.div_mul_cancel (pow_ne_zero _ hE) (ENNReal.pow_ne_top hE'), pow_succ,
      mul_comm _ (Fintype.card E : ℝ≥0∞), ← mul_assoc, ENNReal.div_mul_cancel hE hE', E.card] at h2
    exact_mod_cast h2
  have key := ncard_chals_le hn P hc
  rwa [mul_assoc, ← pow_mul, ← pow_add, show 192 * k + (1088 - 192 * (k + 1)) = 896 by omega] at key

/-- The tail's errors add up to `3` for each bus round, `4` for `ρ`, `3` for each cubic round and each cover, `2`
for each slot round. -/
theorem sum_tailError (d sl : ℕ) :
    ∑ k ∈ range (7 + d + sl), tailError d k = 22 + 3 * d + 2 * sl := by
  rw [sum_range_add, sum_range_add]
  have h7 : ∑ k ∈ range 7, tailError d k = 22 := by
    simp only [sum_range_succ, sum_range_zero, tailError]
    norm_num
  rw [h7, sum_congr rfl fun k hk ↦ show tailError d (7 + k) = 3 by
      unfold tailError; rw [mem_range] at hk; split_ifs <;> omega,
    sum_congr rfl fun k _ ↦ show tailError d (7 + d + k) = 2 by unfold tailError; split_ifs <;> omega]
  simp only [sum_const, card_range, smul_eq_mul]
  ring

/-- **The rounds' errors add up to `pi1Error`.** -/
theorem sum_roundError (s : Setup) :
    ∑ j ∈ range (9 + s.layout.rows + s.layout.packs.tables.length + s.layout.slots), roundError s j =
      pi1Error s := by
  rw [show 9 + s.layout.rows + s.layout.packs.tables.length + s.layout.slots =
      2 + (7 + (s.layout.rows + s.layout.packs.tables.length) + s.layout.slots) by omega, sum_range_add,
    sum_congr rfl fun k _ ↦ show roundError s (2 + k) = tailError (s.layout.rows + s.layout.packs.tables.length) k by
      unfold roundError; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; rw [Nat.add_sub_cancel_left],
    sum_tailError]
  simp only [sum_range_succ, sum_range_zero, roundError, ↓reduceIte, zero_add, one_ne_zero, pi1Error,
    frontError, identityError, Layout.rows, show Spec.Pi1.Keccak.folds.length = 6 from rfl]
  ring

end Pi1.Proof.Knowledge

end
