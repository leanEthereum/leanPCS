-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Chain.Bound
public import Pi1.Rounds.Prob
public import Pi1.Rounds.RecStatement

/-!
# The rounds' counts from the round-by-round errors

`RbrPiop.sound` bounds each round's error over `ns + 1` uniform challenges (`Compose.draws E (ns + 1)`). For a round
whose challenges are a wide draw of `ns + 1 ≤ 5` read off the rate (`Rate.chalsOf`; a plain draw is the wide draw of
one: its challenge is the rate's bytes `8 … 32`), an error of at most `c / |E|^(ns+1)` is at most
`c · 2^(1088 − 192 (ns + 1))` rate answers (**`ncard_turn_le_of_sound`**), the chain theorem's count `B j`.
-/

@[expose] public section

namespace Pi1.Sound.Chain

open Spec LeanVM.Parameters LeanVM.Protocol LeanPcs Pi1.Sound.Rate UniSound
open scoped ENNReal

open Classical in
/-- **A set of challenge tuples, read off the rate.** -/
theorem ncard_chals_le {count : ℕ} (hc : count ≤ 5) (P : List E → Prop) {c : ℕ}
    (hP : (Finset.univ.filter fun v : Fin count → E ↦ P (List.ofFn v)).card ≤ c) :
    {a : RateAns | P (chalsOf count a)}.ncard ≤ c * 2 ^ (1088 - 192 * count) := by
  let S : Finset (List E) := (Finset.univ.filter fun v : Fin count → E ↦ P (List.ofFn v)).image List.ofFn
  have hS : S.card ≤ c := Finset.card_image_le.trans hP
  have hsub : {a : RateAns | P (chalsOf count a)} ⊆ ↑(Finset.univ.filter fun a : RateAns ↦ chalsOf count a ∈ S) := by
    intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    have he : List.ofFn (fun i : Fin count ↦ chalAtRate a i) = chalsOf count a := by
      refine List.ext_getElem (by simp [chalsOf]) fun i h1 h2 ↦ ?_
      simp [chalsOf, List.getElem_ofFn]
    refine Finset.mem_image.mpr ⟨fun i ↦ chalAtRate a i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
    rw [he]
    exact ha
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact (card_chals_le hc S).trans (Nat.mul_le_mul_right _ hS)

/-- **A round's error as a count**: an error of at most `c / |E|^(ns+1)` over `ns + 1 ≤ 5` uniform challenges is at
most `c · 2^(1088 − 192 (ns + 1))` rate answers of a wide draw. -/
theorem ncard_turn_le_of_sound {n : ℕ} (hn : n ≤ 5) (P : List E → Prop) {c : ℕ}
    (h : Pr{let x ← Compose.draws E n}[P x] ≤ (c : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) ^ n) :
    {a : RateAns | P (chalsOf n a)}.ncard ≤ c * 2 ^ (1088 - 192 * n) := by
  classical
  refine ncard_chals_le hn P ?_
  rw [prEvent_draws_card] at h
  have hE : (Fintype.card E : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  have hE' : (Fintype.card E : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have h2 := mul_le_mul_left h ((Fintype.card E : ℝ≥0∞) ^ n)
  rw [ENNReal.div_mul_cancel hE hE', ENNReal.div_mul_cancel hE hE'] at h2
  exact_mod_cast h2

end Pi1.Sound.Chain

/-- info: 'Pi1.Sound.Chain.ncard_turn_le_of_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Chain.ncard_turn_le_of_sound

end
