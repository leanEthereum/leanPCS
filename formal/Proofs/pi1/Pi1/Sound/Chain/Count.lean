-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Chain.Defs

/-!
# Counting the chain's bad answers

With round `k`'s commitment, if any, at a valid shape of level-0 list `listMax0` (`2 · listMax0 sh ≤ L k`, one
without a commitment) and at most `B j` rate answers turning round `j` from lost to won for every statement, prefix and
message:

* `card_badAt_le`: round `j`'s bad answers of a message are at most `(Π_(k ≤ j) L k) · B j` (the walk and the label
  are the message's; the words a union over the candidates, `card_forall₂_le`);
* `card_chainBad_le`: the chain's at most `chainSum L B n = Σ_(j < n) (Π_(k ≤ j) L k) · B j`;
* **`Pr_chainBad_le`**: in a recorded game of at most `Q` calls, a message gets its first rate answer in the chain's bad
  set with probability at most `Q · chainSum L B n / 2^1088 + Q² / 2^508` (`Rate.freshRate_le`).
-/

@[expose] public section

/- The enumerations of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

namespace Pi1.Sound.Chain

open Spec LeanVM.Parameters LeanVM.Protocol LeanPcs Pi1.Sound.Rate UniSound

variable {St : Type} (S : ChainSpec St) (R : RbrPiop S.rounds St Words)

/-- **The chain's count**: `Σ_(j < n) (Π_(k ≤ j) L k) · B j`. -/
def chainSum (L B : ℕ → ℕ) (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, ((List.range (j + 1)).map L).prod * B j

/-- **The lists' bounds**: round `k`'s commitment at a valid shape, twice its level-0 list at most `L k`. -/
def ListBound (L : ℕ → ℕ) : Prop :=
  (∀ k, 1 ≤ L k) ∧ ∀ k chunk sh cm, S.commit k chunk = some (sh, cm) → sh.Valid ∧ 2 * LeanPcs.listMax0 sh ≤ L k

theorem choices_facts {L : ℕ → ℕ} (hL : ListBound S L) (H : RateEvals) (k : ℕ) (chunk : Bytes) :
    (S.choices H k chunk).Finite ∧ (S.choices H k chunk).ncard ≤ L k := by
  unfold ChainSpec.choices
  rcases hc : S.commit k chunk with _ | ⟨sh, cm⟩
  · exact ⟨Set.finite_singleton _, by rw [Set.ncard_singleton]; exact hL.1 k⟩
  · obtain ⟨hv, hl⟩ := hL.2 k chunk sh cm hc
    obtain ⟨hf, hn⟩ := candsOf_facts hv H cm.root
    exact ⟨hf.image _, (Set.ncard_image_le hf).trans (hn.trans hl)⟩

theorem forall₂_choiceList {L : ℕ → ℕ} (hL : ListBound S L) (H : RateEvals) (xs : List Bytes) :
    List.Forall₂ (fun C n ↦ C.Finite ∧ C.ncard ≤ n) (S.choiceList H xs) ((List.range xs.length).map L) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [ChainSpec.choiceList], fun i h1 h2 ↦ ?_⟩
  simp only [ChainSpec.choiceList, List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx, List.getElem_range,
    Nat.zero_add]
  exact choices_facts S hL H i _

open Classical in
/-- **Round `j`'s bad answers.** -/
theorem card_badAt_le {L B : ℕ → ℕ} (hL : ListBound S L)
    (hB : ∀ j < S.rounds.length, ∀ s p mm, p.length = j →
      (Finset.univ.filter fun a : RateAns ↦ ¬ R.pre s p mm ∧ R.post s p mm (S.chals j a)).card ≤ B j)
    {j : ℕ} (hj : j < S.rounds.length) (H : RateEvals) (m : Bytes) :
    (Finset.univ.filter (BadAt S R j H m)).card ≤ ((List.range (j + 1)).map L).prod * B j := by
  rcases hw : walk H j m.dropLast with _ | ⟨lab, prev⟩
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ ⟨_, lab', prev', hw', _⟩ ↦ by
      rw [hw] at hw'; cases hw')]
    exact Nat.zero_le _
  rcases hs : S.label lab with _ | s
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ ⟨_, lab', prev', hw', s', hs', _⟩ ↦ by
      rw [hw] at hw'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw')
      rw [hs] at hs'; cases hs')]
    exact Nat.zero_le _
  have hlen : (prev.map Prod.fst ++ [m.dropLast]).length = j + 1 := by
    rw [List.length_append, List.length_map, length_walk hw]
    rfl
  refine (Finset.card_le_card fun a ha ↦ ?_).trans (hlen ▸ card_forall₂_le _ _ (forall₂_choiceList S hL H _)
    (fun ws a ↦ ¬ R.pre s (S.opened ws prev) (S.openedAt ws j m.dropLast) ∧
      R.post s (S.opened ws prev) (S.openedAt ws j m.dropLast) (S.chals j a)) fun ws ↦ by
      convert hB j hj s (S.opened ws prev) (S.openedAt ws j m.dropLast) (by
        simp [ChainSpec.opened, length_walk hw]))
  obtain ⟨_, lab', prev', hw', s', hs', ws, hws, hpre, hpost⟩ := (Finset.mem_filter.mp ha).2
  rw [hw] at hw'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw')
  rw [hs] at hs'
  cases hs'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ws, hws, hpre, hpost⟩

open Classical in
/-- **The chain's bad answers.** -/
theorem card_chainBad_le {L B : ℕ → ℕ} (hL : ListBound S L)
    (hB : ∀ j < S.rounds.length, ∀ s p mm, p.length = j →
      (Finset.univ.filter fun a : RateAns ↦ ¬ R.pre s p mm ∧ R.post s p mm (S.chals j a)).card ≤ B j)
    (H : RateEvals) (m : Bytes) :
    (Finset.univ.filter (chainBad S R H m)).card ≤ chainSum L B S.rounds.length := by
  calc _ ≤ ((Finset.range S.rounds.length).biUnion fun j ↦ Finset.univ.filter (BadAt S R j H m)).card :=
        Finset.card_le_card fun a ha ↦ by
          obtain ⟨j, hj, hb⟩ := (Finset.mem_filter.mp ha).2
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    _ ≤ ∑ j ∈ Finset.range S.rounds.length, (Finset.univ.filter (BadAt S R j H m)).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun j hj ↦ card_badAt_le S R hL hB (Finset.mem_range.mp hj) H m

open Classical in
/-- **The chain's bad answers are fresh**: a recorded game of at most `Q` calls gives a message its first rate
answer in the chain's bad set with probability at most `Q · chainSum L B n / 2^1088 + Q² / 2^508`. -/
theorem Pr_chainBad_le {α : Type} (G : Rpm.Comp α) {Q : ℕ} (hG : G.QueryCostAtMost Rpm.permutationCallCost Q)
    {L B : ℕ → ℕ} (hL : ListBound S L)
    (hB : ∀ j < S.rounds.length, ∀ s p mm, p.length = j →
      (Finset.univ.filter fun a : RateAns ↦ ¬ R.pre s p mm ∧ R.post s p mm (S.chals j a)).card ≤ B j) :
    Rpm.Pr (Rpm.run (Security.Frame.recorded G)) (fun p ↦ FreshRateBad (chainBad S R) (commitQueries p.2)) ≤
      (Q : ℚ) * (chainSum L B S.rounds.length : ℕ) / 2 ^ 1088 + (Q : ℚ) ^ 2 / 2 ^ 508 :=
  freshRate_le G hG _ fun H m _ ↦ by
    rw [Fintype.card_subtype]
    exact card_chainBad_le S R hL hB H m

end Pi1.Sound.Chain

/-- info: 'Pi1.Sound.Chain.card_chainBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Chain.card_chainBad_le

/-- info: 'Pi1.Sound.Chain.Pr_chainBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Chain.Pr_chainBad_le

end
