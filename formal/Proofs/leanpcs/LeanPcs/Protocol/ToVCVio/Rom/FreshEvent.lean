/-
  LeanPcs.Protocol.ToVCVio.Rom.FreshEvent

  Events of fresh entries of a logged random oracle, bounded by the query budget. Candidate for
  VCVio.
-/

module

public import LeanPcs.Protocol.ToVCVio.Rom.LoggedOracle
import ToCslib.Probability.UniformOn

/-!
# Events of fresh entries

`BadAt bad ℓ` says some entry of the log `ℓ` is bad for the entries before it. If at most a `δ`
fraction of the answers to a fresh left query are bad and no right entry is, the indicator of
`BadAt bad` rises by at most `δ` in expectation at every fresh query (`logFreshStepBound_badAt`),
so the query budget pays for it (`LeanPcs.Protocol.ToVCVio.Rom.Potential`).
-/

namespace LeanPcs.Protocol
open LeanVM.Protocol

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Rom
open LeanVM.Protocol.Rom

/-! ## Events of fresh entries -/

section BadAt

variable {D₁ R₁ D₂ R₂ : Type}

/-- **Some entry of the log is bad** for the entries before it. -/
def BadAt (bad : List (LogEntry D₁ R₁ D₂ R₂) → LogEntry D₁ R₁ D₂ R₂ → Prop)
    (ℓ : List (LogEntry D₁ R₁ D₂ R₂)) : Prop :=
  ∃ (j : ℕ) (hj : j < ℓ.length), bad (ℓ.take j) ℓ[j]

variable {bad : List (LogEntry D₁ R₁ D₂ R₂) → LogEntry D₁ R₁ D₂ R₂ → Prop}

/-- A log with one more entry has a bad entry if the log has one or the new entry is bad. -/
theorem badAt_append {ℓ : List (LogEntry D₁ R₁ D₂ R₂)} {e : LogEntry D₁ R₁ D₂ R₂} :
    BadAt bad (ℓ ++ [e]) ↔ BadAt bad ℓ ∨ bad ℓ e := by
  constructor
  · rintro ⟨j, hj, hb⟩
    rcases Nat.lt_or_ge j ℓ.length with hjl | hjl
    · left
      refine ⟨j, hjl, ?_⟩
      rwa [List.take_append_of_le_length hjl.le, List.getElem_append_left hjl] at hb
    · right
      have hje : j = ℓ.length := by simp at hj; omega
      subst hje
      simpa using hb
  · rintro (⟨j, hj, hb⟩ | hb)
    · refine ⟨j, by simp; omega, ?_⟩
      rwa [List.take_append_of_le_length hj.le, List.getElem_append_left hj]
    · exact ⟨ℓ.length, by simp, by simpa using hb⟩

variable [Fintype R₁] [Fintype R₂] [Nonempty R₁] [Nonempty R₂]

/-- The average of a constant over a finite nonempty type. -/
theorem sum_const_div_card (R : Type) [Fintype R] [Nonempty R] (a : ℝ≥0∞) :
    (∑ _u : R, a) / Fintype.card R = a := by
  have hcard : (Fintype.card R : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
    ENNReal.mul_div_cancel_right hcard (ENNReal.natCast_ne_top _)]

omit [Fintype R₂] [Nonempty R₂] in
open Classical in
/-- **One more left entry**: the average, over its answer, of the indicator that the log has a
bad entry is at most that indicator before it and the fraction of the answers that are bad. -/
theorem avg_badAt_le (bad : List (LogEntry D₁ R₁ D₂ R₂) → LogEntry D₁ R₁ D₂ R₂ → Prop)
    (ℓ : List (LogEntry D₁ R₁ D₂ R₂)) (x : D₁) :
    (∑ u : R₁, if BadAt bad (ℓ ++ [.inl (x, u)]) then (1 : ℝ≥0∞) else 0) / Fintype.card R₁ ≤
      (if BadAt bad ℓ then 1 else 0) +
        ((Finset.univ.filter fun u : R₁ ↦ bad ℓ (.inl (x, u))).card : ℝ≥0∞) / Fintype.card R₁ := by
  have hle : ∀ u : R₁, (if BadAt bad (ℓ ++ [.inl (x, u)]) then (1 : ℝ≥0∞) else 0) ≤
      (if BadAt bad ℓ then 1 else 0) + if bad ℓ (.inl (x, u)) then 1 else 0 := by
    intro u
    by_cases h : BadAt bad (ℓ ++ [.inl (x, u)])
    · rw [ite_eq_left h]
      rcases badAt_append.mp h with h' | h'
      · rw [ite_eq_left h']
        exact le_self_add
      · rw [ite_eq_left h']
        exact le_add_self
    · rw [ite_eq_right h]
      exact zero_le
  refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ ↦ hle u) _).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ENNReal.add_div, sum_const_div_card, Finset.sum_boole]

variable [DecidableEq D₁] [DecidableEq D₂]

open Classical in
/-- **An event of fresh entries, paid by the budget.** If at most a `δ` fraction of the answers to
a fresh left query are bad and no right entry is, the indicator that the log has a bad entry rises
by at most `δ` in expectation at every fresh query. -/
theorem logFreshStepBound_badAt (bad : List (LogEntry D₁ R₁ D₂ R₂) → LogEntry D₁ R₁ D₂ R₂ → Prop)
    (δ : ℝ≥0∞) (hF : ∀ ℓ e, ¬ bad ℓ (.inr e))
    (hH : ∀ ℓ x, lookL ℓ x = none →
      ((Finset.univ.filter fun u : R₁ ↦ bad ℓ (.inl (x, u))).card : ℝ≥0∞) / Fintype.card R₁ ≤ δ) :
    LogFreshStepBound (fun ℓ ↦ if BadAt bad ℓ then 1 else 0) δ := by
  rw [logFreshStepBound_iff]
  refine ⟨fun ℓ x hx ↦ (avg_badAt_le bad ℓ x).trans ?_, fun ℓ s _ ↦ ?_⟩
  · gcongr
    exact hH ℓ x ((lookL_eq_none_iff ℓ x).mpr hx)
  · simp only [badAt_append, hF, or_false, sum_const_div_card]
    exact le_self_add

end BadAt

end Rom

end
end LeanPcs.Protocol
