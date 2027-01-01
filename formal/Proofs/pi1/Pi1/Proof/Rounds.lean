module

public import Pi1.Proof.Parts.Phases
public import Pi1.Rounds.BadChallenges
import Mathlib.Algebra.CharP.Two

/-!
# The rounds, one challenge at a time

* **`prob_won_le`** says that a predicate on the challenges drawn so far, false before the first, that each
  challenge turns from false to true at `bound i` values at most, is true after `n + 1` uniform challenges with
  probability at most `Σ_i bound i / |E|`. A prover's messages are functions of the challenges before them, so this
  is round-by-round soundness against an adaptive prover.
* **`card_round_le`** says that a round of `n = 2, 3` sent coefficients is a polynomial of degree `n` whose values at
  `0` and `1` add to the claim (`roundPoly`). From a false claim at most `n` challenges make it the true round
  polynomial's value. **`round_honest`** says that with the true polynomial's coefficients it is that polynomial.
* **`card_cover_le`** says that the cover's check `δ + ξ e_0 + ξ² e_1 + ξ³ e_2` is a nonzero cubic when anything is
  false.
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1.Keccak Pi1.Statement Finset Polynomial
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open scoped ENNReal

/-! ## Round-by-round soundness -/

/-- A predicate false on `[]` and true on `l` turns true at some challenge of `l`. -/
theorem exists_flip (S : List E → Prop) (l : List E) (h0 : ¬ S []) (hl : S l) :
    ∃ i < l.length, ¬ S (l.take i) ∧ S (l.take i ++ [l.getD i 0]) := by
  classical
  have hex : ∃ i, S (l.take i) := ⟨l.length, by rwa [List.take_length]⟩
  have hpos : Nat.find hex ≠ 0 := fun h ↦ h0 (by simpa [h] using Nat.find_spec hex)
  have hle : Nat.find hex ≤ l.length := Nat.find_min' hex (by rwa [List.take_length])
  refine ⟨Nat.find hex - 1, by omega, Nat.find_min hex (by omega), ?_⟩
  have hlt : Nat.find hex - 1 < l.length := by omega
  rw [List.getD_eq_getElem _ _ hlt, List.take_concat_get' _ _ hlt, Nat.sub_add_cancel (by omega)]
  exact Nat.find_spec hex

open Classical in
/-- **Round-by-round soundness.** A predicate on the challenges so far, false at the start, that each challenge
turns true at `bound i` values at most, holds after `n + 1` challenges with probability at most `Σ_i bound i / |E|`. -/
theorem prob_won_le (n : ℕ) (Won : List E → Prop) (bound : ℕ → ℕ) (h0 : ¬ Won [])
    (hstep : ∀ pre : List E, pre.length ≤ n → ¬ Won pre →
      (univ.filter fun x : E ↦ Won (pre ++ [x])).card ≤ bound pre.length) :
    Pr{let ch ← Pi1.Rounds.draws E (n + 1)}[Won ch] ≤
      ((∑ i ∈ range (n + 1), bound i : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) := by
  classical
  let bad : List E → Finset E := fun pre ↦
    if pre.length ≤ n ∧ ¬ Won pre then univ.filter fun x ↦ Won (pre ++ [x]) else ∅
  have hbad : ∀ pre, (bad pre).card ≤ bound pre.length := by
    intro pre
    by_cases h : pre.length ≤ n ∧ ¬ Won pre
    · simp only [bad, h]
      exact hstep pre h.1 h.2
    · simp [bad, h]
  refine (Pi1.Rounds.prEvent_draws_le_of_card n Won _ ?_)
  refine (card_le_card fun v hv ↦ ?_).trans (Pi1.Flock.Uni.card_hit_le n bad bound hbad)
  simp only [mem_filter, mem_univ, true_and] at hv ⊢
  obtain ⟨i, hi, hn, hs⟩ := exists_flip Won _ h0 hv
  refine ⟨i, hi, ?_⟩
  have hlen : ((List.ofFn v).take i).length ≤ n := by simp at hi ⊢; omega
  simp only [bad, hlen, hn, not_false_eq_true, and_self, ↓reduceIte, mem_filter, mem_univ, true_and]
  exact hs

/-! ## A sumcheck round -/

/-- **The round polynomial** of the sent `c_0, c_2, c_3` is `c_0 + (claim + c_2 + c_3) X + c_2 X² + c_3 X³`, and the
same without `c_3` for two sent values. -/
noncomputable def roundPoly (claim : E) (sent : List E) : Polynomial E :=
  C (sent.getD 0 0) + C (claim + sent.getD 1 0 + sent.getD 2 0) * X + C (sent.getD 1 0) * X ^ 2 +
    C (sent.getD 2 0) * X ^ 3

private theorem two_eq_zero : (2 : E) = 0 := CharTwo.two_eq_zero

/-- The `n` words that a round of degree `n` reads from its message. -/
def read (message : List E) (n : ℕ) : List E := (List.range n).map fun i ↦ message.getD i 0

theorem read_length (message : List E) (n : ℕ) : (read message n).length = n := by simp [read]

/-- `round` is the round polynomial's value, at degree two or three. -/
theorem round_eq (claim : E) (message : List E) {n : ℕ} (hn : n = 2 ∨ n = 3) (x : E) :
    round claim message n x = (roundPoly claim (read message n)).eval x := by
  rcases hn with rfl | rfl <;> simp [Spec.Pi1.Keccak.round, roundPoly, read, List.range_succ] <;> ring

/-- The round polynomial's values at `0` and `1` add to the claim. -/
theorem roundPoly_sum (claim : E) (sent : List E) :
    (roundPoly claim sent).eval 0 + (roundPoly claim sent).eval 1 = claim := by
  simp only [roundPoly, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  linear_combination (sent.getD 0 0 + sent.getD 1 0 + sent.getD 2 0) * two_eq_zero

private theorem natDegree_C_mul_X_le' (a : E) : (C a * X).natDegree ≤ 1 := by
  simpa using natDegree_C_mul_X_pow_le a 1

theorem natDegree_roundPoly_le (claim : E) (sent : List E) : (roundPoly claim sent).natDegree ≤ 3 := by
  unfold roundPoly
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_
  · simp
  · exact (natDegree_C_mul_X_le' _).trans (by omega)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · exact natDegree_C_mul_X_pow_le _ _

/-- With two sent values the round polynomial has degree at most `2`. -/
theorem natDegree_roundPoly_two (claim : E) (sent : List E) (hs : sent.length = 2) :
    (roundPoly claim sent).natDegree ≤ 2 := by
  have h2 : sent.getD 2 0 = 0 := by simp [List.getD_eq_getElem?_getD, hs]
  unfold roundPoly
  rw [h2, map_zero, zero_mul, add_zero]
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
  · simp
  · exact (natDegree_C_mul_X_le' _).trans (by omega)
  · exact natDegree_C_mul_X_pow_le _ _

/-- **A round is sound.** From a claim that is not `H(0) + H(1)`, at most `n` challenges make the round's value
`H(x)`, `n` the sent values and the degree bound. -/
theorem card_round_le (claim : E) (message : List E) (H : Polynomial E) (n : ℕ) (hn : n = 2 ∨ n = 3)
    (hH : H.natDegree ≤ n) (hfalse : claim ≠ H.eval 0 + H.eval 1) :
    (univ.filter fun x : E ↦ round claim message n x = H.eval x).card ≤ n := by
  set D := roundPoly claim (read message n) - H
  have hD : D ≠ 0 := by
    intro h
    apply hfalse
    have h0 := congrArg (eval 0) h
    have h1 := congrArg (eval 1) h
    simp only [D, eval_sub, eval_zero, sub_eq_zero] at h0 h1
    rw [← h0, ← h1, roundPoly_sum]
  have hdeg : D.natDegree ≤ n := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ hH)
    rcases hn with rfl | rfl
    · exact natDegree_roundPoly_two claim _ (read_length message 2)
    · exact natDegree_roundPoly_le claim _
  refine le_trans (card_le_card fun x hx ↦ ?_) ((Pi1.Rounds.card_roots_le D hD).trans hdeg)
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  rw [round_eq claim message hn x] at hx
  simp [D, hx]

/-- The honest messages of a round of degree `n` are the true polynomial's `c_0, c_2` and, at `n = 3`, `c_3`. -/
noncomputable def honestSent (H : Polynomial E) (n : ℕ) : List E :=
  if n = 2 then [H.coeff 0, H.coeff 2] else [H.coeff 0, H.coeff 2, H.coeff 3]

/-- **The honest round.** From a true claim the honest messages give the true polynomial. -/
theorem round_honest (H : Polynomial E) (n : ℕ) (hn : n = 2 ∨ n = 3) (hH : H.natDegree ≤ n) (x : E) :
    round (H.eval 0 + H.eval 1) (honestSent H n) n x = H.eval x := by
  have e : ∀ y, H.eval y = H.coeff 0 + H.coeff 1 * y + H.coeff 2 * y ^ 2 + H.coeff 3 * y ^ 3 := fun y ↦ by
    rw [eval_eq_sum_range' (n := 4) (by omega)]
    simp [sum_range_succ]
  rcases hn with rfl | rfl
  · have h3 : H.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [honestSent, ↓reduceIte, e, h3]
    simp [Spec.Pi1.Keccak.round, List.range_succ]
    linear_combination (H.coeff 0 + H.coeff 2) * x * two_eq_zero
  · simp only [honestSent, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, e]
    simp [Spec.Pi1.Keccak.round, List.range_succ]
    linear_combination (H.coeff 0 + H.coeff 2 + H.coeff 3) * x * two_eq_zero

/-! ## The cover -/

/-- **The cover is sound.** A false claim or a false value leaves a nonzero cubic in `ξ`. -/
theorem card_cover_le (δ : E) (e : Fin 3 → E) (h : δ ≠ 0 ∨ ∃ i, e i ≠ 0) :
    (univ.filter fun ξ : E ↦ δ + ξ * e 0 + ξ ^ 2 * e 1 + ξ ^ 3 * e 2 = 0).card ≤ 3 := by
  set D : Polynomial E := C δ + C (e 0) * X + C (e 1) * X ^ 2 + C (e 2) * X ^ 3
  have hD : D ≠ 0 := by
    intro hz
    have c0 : D.coeff 0 = δ := by simp [D]
    have c1 : D.coeff 1 = e 0 := by simp [D]
    have c2 : D.coeff 2 = e 1 := by simp [D, coeff_X_pow]
    have c3 : D.coeff 3 = e 2 := by simp [D, coeff_X_pow]
    rw [hz, coeff_zero] at c0 c1 c2 c3
    rcases h with h | ⟨i, hi⟩
    · exact h c0.symm
    · fin_cases i
      exacts [hi c1.symm, hi c2.symm, hi c3.symm]
  have hdeg : D.natDegree ≤ 3 := by
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_
    · simp
    · exact (natDegree_C_mul_X_le' _).trans (by omega)
    · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · exact natDegree_C_mul_X_pow_le _ _
  refine le_trans (card_le_card fun x hx ↦ ?_) ((Pi1.Rounds.card_roots_le D hD).trans hdeg)
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  simp only [D, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  linear_combination hx

end Pi1.Proof

end
