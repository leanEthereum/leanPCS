module

public import Middle.Proof.Parts.Identities
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The shuffle is sound

In characteristic 2 the zero constant term at a shuffle tag `s x` makes the count of `y` with `ord y = s x` odd, so
at least 1 (`one_le_card_tag`). The counts at the `2^m` distinct tags add to at most `2^m`, so each count is 1 and
each `ord y` is a tag. **`shuffleSound`** takes `π y` as the record with the tag `ord y`.
-/

@[expose] public section

namespace Middle.Proof

open Middle.Statement Finset

variable {F : Type} [DecidableEq F] {m : ℕ} {s : ℕ → F}

/-- Under an injective `s` the only record with the tag `s x` is `x`. -/
theorem filter_tag_eq (hs : Set.InjOn s (range (2 ^ m))) {x : ℕ} (hx : x < 2 ^ m) :
    ((range (2 ^ m)).filter fun x' ↦ s x' = s x) = {x} := by
  ext x'
  simp only [mem_filter, mem_range, mem_singleton]
  exact ⟨fun h ↦ hs (mem_coe.mpr (mem_range.mpr h.1)) (mem_coe.mpr (mem_range.mpr hx)) h.2,
    fun h ↦ by subst h; exact ⟨hx, rfl⟩⟩

/-- At a shuffle tag the zero constant term leaves an odd count of `y` with `ord y = s x`, so at least 1. -/
theorem one_le_card_tag [Field F] [CharP F 2] (hs : Set.InjOn s (range (2 ^ m))) {ord : ℕ → F} {c : F → F} {x : ℕ}
    (hx : x < 2 ^ m) (hc : c (s x) = 0)
    (hconst : c (s x) + ((range (2 ^ m)).filter fun x' ↦ s x' = s x).card +
      ((range (2 ^ m)).filter fun y ↦ ord y = s x).card = 0) :
    1 ≤ ((range (2 ^ m)).filter fun y ↦ ord y = s x).card := by
  rw [hc, filter_tag_eq hs hx, card_singleton, zero_add, ← Nat.cast_add, CharP.cast_eq_zero_iff F 2] at hconst
  omega

/-- **The shuffle is sound.** -/
theorem shuffleSound (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] : ShuffleSound F := by
  intro m s ord a b c hs hc hconst hfield
  have hle : ∀ y ∈ range (2 ^ m), ((range (2 ^ m)).filter fun x ↦ ord y = s x).card ≤ 1 := fun y _ ↦
    card_le_one.mpr fun x₁ h₁ x₂ h₂ ↦ by
      simp only [mem_filter] at h₁ h₂
      exact hs (mem_coe.mpr h₁.1) (mem_coe.mpr h₂.1) (h₁.2.symm.trans h₂.2)
  have hge : ∀ x ∈ range (2 ^ m), 1 ≤ ((range (2 ^ m)).filter fun y ↦ ord y = s x).card := fun x hx ↦
    one_le_card_tag hs (mem_range.mp hx) (hc x (mem_range.mp hx)) (hconst (s x))
  have hcomm : ∑ x ∈ range (2 ^ m), ((range (2 ^ m)).filter fun y ↦ ord y = s x).card =
      ∑ y ∈ range (2 ^ m), ((range (2 ^ m)).filter fun x ↦ ord y = s x).card := by
    simp only [card_filter]
    exact sum_comm
  have hle' := sum_le_sum hle
  have hge' := sum_le_sum hge
  have hone : ∀ x ∈ range (2 ^ m), 1 = ((range (2 ^ m)).filter fun y ↦ ord y = s x).card :=
    (sum_eq_sum_iff_of_le hge).mp (by omega)
  have htag : ∀ y ∈ range (2 ^ m), ((range (2 ^ m)).filter fun x ↦ ord y = s x).card = 1 :=
    (sum_eq_sum_iff_of_le hle).mp (by omega)
  have hex : ∀ y, ∃ x, y < 2 ^ m → x < 2 ^ m ∧ ord y = s x := fun y ↦ by
    by_cases hy : y < 2 ^ m
    · obtain ⟨x, hx⟩ := one_le_card.mp (htag y (mem_range.mpr hy)).ge
      simp only [mem_filter, mem_range] at hx
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨0, fun h ↦ absurd h hy⟩
  choose π hπ using hex
  have hsingle : ∀ y < 2 ^ m, ((range (2 ^ m)).filter fun y' ↦ ord y' = s (π y)) = {y} := fun y hy ↦ by
    obtain ⟨z, hz⟩ := card_eq_one.mp (hone (π y) (mem_range.mpr (hπ y hy).1)).symm
    have hmem : y ∈ (range (2 ^ m)).filter fun y' ↦ ord y' = s (π y) :=
      mem_filter.mpr ⟨mem_range.mpr hy, (hπ y hy).2⟩
    rw [hz, mem_singleton] at hmem
    rw [hz, hmem]
  refine ⟨⟨π, fun y₁ h₁ y₂ h₂ h ↦ ?_, fun y hy ↦ ⟨(hπ y hy).1, (hπ y hy).2, funext fun i ↦ ?_⟩⟩, fun q ↦ ?_⟩
  · have h₁₂ := hsingle y₁ (mem_range.mp (mem_coe.mp h₁))
    rw [h, hsingle y₂ (mem_range.mp (mem_coe.mp h₂))] at h₁₂
    exact (singleton_inj.mp h₁₂).symm
  · have h := hfield (s (π y)) i
    rw [filter_tag_eq hs (hπ y hy).1, hsingle y hy, sum_singleton, sum_singleton, CharTwo.add_eq_zero] at h
    exact h.symm
  · by_cases hq : ∃ x < 2 ^ m, s x = q
    · obtain ⟨x, hx, rfl⟩ := hq
      exact hc x hx
    · push Not at hq
      have hs₀ : ((range (2 ^ m)).filter fun x ↦ s x = q) = ∅ :=
        filter_false_of_mem fun x hx ↦ hq x (mem_range.mp hx)
      have hord₀ : ((range (2 ^ m)).filter fun y ↦ ord y = q) = ∅ := filter_false_of_mem fun y hy ↦ by
        rw [(hπ y (mem_range.mp hy)).2]
        exact hq _ (hπ y (mem_range.mp hy)).1
      simpa [hs₀, hord₀] using hconst q

end Middle.Proof

end
