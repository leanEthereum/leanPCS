-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Piop.Adapt
public import Pi1.Sound.Chain.Sound
public import Pi1.Rounds.Narrow

@[expose] public section

/-!
# A round's error as the chain's count

The chain theorem (`Pi1.Sound.Chain.Pr_lostWon_le`) counts, for each round `j`, the rate answers whose challenges turn
the round from lost to won. For a round of a round-by-round PIOP whose error is at most `X / |E|`:

* **`ncard_turn_le`**: its challenges a wide draw of `n ≤ 5` (a plain draw: `n = 1`) read off the rate
  (`Rate.chalsOf n`), at most `X · 2^896` answers (`ncard_turn_le_of_sound`: `X / |E| = X |E|^(n−1) / |E|^n`);
* **`ncard_narrow_turn_le`**: its one challenge narrowed (`narrowE` of the rate's first), at most `X · 2^896` answers
  when its state after the challenge reads it only narrowed (`post s p m [narrowE x] ↔ post s p m [x]`), as the
  batch's does (`BatchState3 … narrowE`).
-/

namespace Pi1.Piop

open LeanVM.Parameters UniSound Pi1.Sound.Rate
open scoped ENNReal

/-- `X / |E|` over `n ≥ 1` challenges. -/
theorem div_card_eq (X n : ℕ) (hn : 1 ≤ n) :
    (X : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) =
      ((X * 2 ^ (192 * (n - 1)) : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [LeanVM.Protocol.card_E, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    show ((2 : ℝ≥0∞) ^ 192) ^ (k + 1) = 2 ^ (192 * k) * 2 ^ 192 by rw [pow_succ (2 ^ 192 : ℝ≥0∞) k, ← pow_mul],
    mul_comm (X : ℝ≥0∞), ENNReal.mul_div_mul_left _ _ (by positivity)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

theorem pow_896 {n : ℕ} (h1 : 1 ≤ n) (h5 : n ≤ 5) (X : ℕ) :
    X * 2 ^ (192 * (n - 1)) * 2 ^ (1088 - 192 * n) = X * 2 ^ 896 := by
  rw [mul_assoc, ← pow_add]
  congr 2
  omega

variable {rounds : List Compose.RoundSpec} {St M : Type}

/-- **A round's count**, its challenges a wide draw of `n ≤ 5` read off the rate. -/
theorem ncard_turn_le (R : RbrPiop rounds St M) {j n X : ℕ} (hj : j < rounds.length)
    (hn : (rounds.getD j ⟨false, 0, 0⟩).ns + 1 = n) (hn5 : n ≤ 5)
    (herr : R.err j ≤ (X : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞)) (s : St) (p : Op M) (mm : Option M × List E)
    (hp : p.length = j) :
    {a : RateAns | ¬ R.pre s p mm ∧ R.post s p mm (chalsOf n a)}.ncard ≤ X * 2 ^ 896 := by
  have h := (R.sound j s p mm hj hp).trans herr
  rw [hn, div_card_eq X n (by omega)] at h
  exact (Pi1.Sound.Chain.ncard_turn_le_of_sound hn5 (fun c ↦ ¬ R.pre s p mm ∧ R.post s p mm c) h).trans
    (le_of_eq (pow_896 (by omega) hn5 X))

theorem chalsOf_one (a : RateAns) : chalsOf 1 a = [(chalsOf 1 a).headD 0] := rfl

/-- **A narrow round's count**: its one challenge the narrow cut of the rate's first, read only narrowed. -/
theorem ncard_narrow_turn_le (R : RbrPiop rounds St M) {j X : ℕ} (hj : j < rounds.length)
    (hn : (rounds.getD j ⟨false, 0, 0⟩).ns = 0)
    (herr : R.err j ≤ (X : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞)) (s : St) (p : Op M) (mm : Option M × List E)
    (hp : p.length = j) (hnar : ∀ x, R.post s p mm [UniStatement.narrowE x] ↔ R.post s p mm [x]) :
    {a : RateAns | ¬ R.pre s p mm ∧ R.post s p mm [UniStatement.narrowE ((chalsOf 1 a).headD 0)]}.ncard ≤
      X * 2 ^ 896 := by
  have he : {a : RateAns | ¬ R.pre s p mm ∧ R.post s p mm [UniStatement.narrowE ((chalsOf 1 a).headD 0)]} =
      {a : RateAns | ¬ R.pre s p mm ∧ R.post s p mm (chalsOf 1 a)} := by
    ext a
    simp only [Set.mem_ofPred_eq]
    rw [hnar, ← chalsOf_one]
  rw [he]
  exact ncard_turn_le R hj (by rw [hn]) (by norm_num) herr s p mm hp

/-- **A narrow cut twice is one.** -/
theorem narrowE_narrowE (x : E) : UniStatement.narrowE (UniStatement.narrowE x) = UniStatement.narrowE x := by
  show UniStatement.eNew ((UniStatement.narrowE x).limb 0).lane ((UniStatement.narrowE x).limb 1).lane
    (((UniStatement.narrowE x).limb 2).lane &&& 0xFFFFFFFF) = UniStatement.narrowE x
  rw [UniSound.narrowE_limb0, UniSound.narrowE_limb1, UniSound.narrowE_limb2, UniSound.K_lane_ofLane,
    UInt64.and_assoc, UInt64.and_self]
  rfl

end Pi1.Piop

end
