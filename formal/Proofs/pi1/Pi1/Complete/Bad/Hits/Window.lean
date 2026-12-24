-- New here: the permutation's outputs whose wide-draw challenges fall in a set, counted.
module

public import Pi1.Complete.Bad.Hits.Engine
public import Pi1.Sound.Rate.Count
public import Pi1.Sound.Rate.Run

/-!
# Outputs with bad challenges, counted

A wide draw of `count ≤ 5` challenges reads them off the rate of the permutation's output `y`
(`Spec.Pi1.challengeAt (Spec.rateBytes y) k`, bytes `8 + 24k … 32 + 24k`). **`cardLe_chals`**: the outputs whose
challenges fall in a set of `c` tuples are at most `c · 2^(1600 − 192 count)` (the soundness side's count of rate
blocks, `Pi1.Sound.Rate.card_chals_le`, times the `2^512` capacities).
-/

@[expose] public section

/- The enumerations of the byte vectors must never be unfolded by unification. -/
attribute [local irreducible] instFintypeVector

namespace Pi1.Complete.Bad

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanPcs Pi1.Sound.Rate

/-- **The challenges of a wide draw of `count`** read off an output of the permutation. -/
def chalsOfState (count : ℕ) (y : KeccakState) : List E :=
  (List.range count).map (Spec.Pi1.challengeAt (Spec.rateBytes y))

/-- They are the challenges of its rate block on the kit's lanes. -/
theorem chalsOfState_eq (count : ℕ) (y : KeccakState) :
    chalsOfState count y = chalsOf count (pcsKit.state y).1 := by
  unfold chalsOfState chalsOf
  refine List.map_congr_left fun k _ ↦ ?_
  have h := challengeAt_rateOf (pcsKit.state y) k
  rwa [Equiv.symm_apply_apply] at h

open Classical in
/-- **The outputs whose `count ≤ 5` challenges fall in a set of `c` tuples are at most `c · 2^(1600 − 192 count)`.** -/
theorem cardLe_chals {count : ℕ} (hc : count ≤ 5) (S : Finset (List E)) :
    CardLe (fun y ↦ chalsOfState count y ∈ S) (S.card * 2 ^ (1600 - 192 * count)) := by
  intro s hs
  have hsub : s.map pcsKit.state.toEmbedding ⊆
      (Finset.univ.filter fun a : RateAns ↦ chalsOf count a ∈ S) ×ˢ (Finset.univ : Finset Common.KCap) := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp ht
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    have h : chalsOfState count y ∈ S := hs y hy
    rw [chalsOfState_eq] at h
    exact h
  calc s.card = (s.map pcsKit.state.toEmbedding).card := (Finset.card_map _).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ = (Finset.univ.filter fun a : RateAns ↦ chalsOf count a ∈ S).card * 2 ^ 512 := by
        rw [Finset.card_product, Finset.card_univ, Common.card_kCap]
    _ ≤ S.card * 2 ^ (1088 - 192 * count) * 2 ^ 512 := Nat.mul_le_mul_right _ (card_chals_le hc S)
    _ = S.card * 2 ^ (1600 - 192 * count) := by
        rw [mul_assoc, ← pow_add, show 1088 - 192 * count + 512 = 1600 - 192 * count by omega]

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.cardLe_chals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.cardLe_chals
