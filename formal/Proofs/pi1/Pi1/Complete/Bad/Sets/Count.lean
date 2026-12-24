-- New here: counting the bad points of an edge's end.
module

public import Pi1.Complete.Bad.Engine

/-!
# Counting bad points by fibres

A set of Keccak states each of which has its value `p` in a set `W ρ` of at most `n` values, `ρ` its other lanes
`r` (the pair `(p, r)` determining the state), has at most `|R| · n` members (`card_le_of_fibers`). The other
lanes are `22` words: `2^1408` values (`card_rest`). Two bad sets of `b₁` and `b₂` points have together at most
`b₁ + b₂` (`sparse_or`).
-/

@[expose] public section

namespace Pi1.Complete.Bad

open LeanVM.Semantics

/-- **A finite set counted by its fibres**: `(p, r)` injective on `s`, and each fibre of `r` mapped by `p` into a set
of at most `n` values. -/
theorem card_le_of_fibers {S R A : Type} [DecidableEq S] [Fintype R] [DecidableEq R] [DecidableEq A]
    (s : Finset S) (p : S → A) (r : S → R)
    (hinj : ∀ y ∈ s, ∀ y' ∈ s, p y = p y' → r y = r y' → y = y') (n : ℕ)
    (hW : ∀ ρ, ∃ W : Finset A, W.card ≤ n ∧ ∀ y ∈ s, r y = ρ → p y ∈ W) :
    s.card ≤ Fintype.card R * n := by
  rw [Finset.card_eq_sum_card_fiberwise (f := r) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  rw [← Finset.card_univ, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ n fun ρ _ ↦ ?_
  obtain ⟨W, hWn, hWs⟩ := hW ρ
  refine le_trans (Finset.card_le_card_of_injOn p ?_ ?_) hWn
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_filter] at hy
    exact hWs y hy.1 hy.2
  · intro y hy y' hy' h
    rw [Finset.mem_coe, Finset.mem_filter] at hy hy'
    exact hinj y hy.1 y' hy'.1 h (hy.2.trans hy'.2.symm)

/-- `22` words: `2^1408` values. -/
theorem card_rest : Fintype.card (Fin 22 → UInt64) = 2 ^ 1408 := by
  rw [Fintype.card_fun, Fintype.card_fin, LeanVM.Protocol.Compile.Rom.card_uint64, ← pow_mul]

/-- A bound below a larger one. -/
theorem CardLe.mono {S : KeccakState → Prop} {b b' : ℕ} (h : CardLe S b) (hb : b ≤ b') : CardLe S b' :=
  fun s hs ↦ (h s hs).trans hb

/-- A smaller set's bound. -/
theorem CardLe.of_imp {S T : KeccakState → Prop} {b : ℕ} (h : CardLe T b) (hST : ∀ y, S y → T y) : CardLe S b :=
  fun s hs ↦ h s fun y hy ↦ hST y (hs y hy)

/-- **Two bad sets together.** -/
theorem cardLe_or {S T : KeccakState → Prop} {b c : ℕ} (hS : CardLe S b) (hT : CardLe T c) :
    CardLe (fun y ↦ S y ∨ T y) (b + c) := by
  intro s hs
  classical
  have hsub : s ⊆ s.filter S ∪ s.filter T := by
    intro y hy
    rcases hs y hy with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, h⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · exact hS _ fun y hy ↦ (Finset.mem_filter.mp hy).2
  · exact hT _ fun y hy ↦ (Finset.mem_filter.mp hy).2

/-- **The union of two sparse bad sets** is sparse, their counts added. -/
theorem sparse_or {B₁ B₂ : EdgeBad} {b₁ b₂ : ℕ} (h₁ : Sparse B₁ b₁) (h₂ : Sparse B₂ b₂) :
    Sparse (fun E x y ↦ B₁ E x y ∨ B₂ E x y) (b₁ + b₂) :=
  ⟨fun E x ↦ cardLe_or (h₁.1 E x) (h₂.1 E x), fun E y ↦ cardLe_or (h₁.2 E y) (h₂.2 E y)⟩

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.card_le_of_fibers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.card_le_of_fibers

/-- info: 'Pi1.Complete.Bad.sparse_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.sparse_or
