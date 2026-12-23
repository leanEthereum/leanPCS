module

public import Pi2.Piop.Copy
public import Pi2.Piop.Pole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The round of `α`, then `γ`, drawn one after the other

The verifier draws `α`, then `γ` (`Spec.Pi2.reduceAnyWith`). `Pi2.Piop.card_lcOK_le` counts the pairs `(α, γ)` reaching
the state after them; for the Fiat–Shamir argument each draw needs its own bad set. Away from the poles `LCOK` at `α`
is the pole sum of the residues vanishing (`lcOK_iff_poleSum`), and the residues are polynomials in `γ` of degree at
most `d` (`Pi2.Piop.residueG`, `d = maxGamma`), so the pole sum is one in `γ` too (`poleG`):

* **`α`** (`card_lcOK_all_le`): if some residue polynomial is not zero, at most `2|T| − 1` values of `α` reach the state
  at every `γ`: the poles, and the zeros of the pole sum of one nonzero coefficient;
* **`γ`** (`card_lcOK_gamma_le`): at any other `α`, at most `d` values of `γ` reach it.

`Pi2.Sound.Rel` takes them to a circuit.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi2.Sound

open Finset Polynomial Pi2.Piop

section Generic

variable {F : Type} [Field F] [CharP F 2] {ω : ℕ → F} {n J : ℕ} {σ τ : ℕ → ℕ}

/-- **Away from the poles, the state after `α` is the residues' pole sum vanishing.** -/
theorem lcOK_iff_poleSum (hσ : ∀ i < n, σ i ∈ tags n J τ) {w P pub : ℕ → F} {α : F}
    (hα : ∀ k ∈ tags n J τ, α + ω k ≠ 0) :
    LCOK ω n σ J τ w P pub α ↔ ∑ k ∈ tags n J τ, residue n σ J τ w P pub k / (α + ω k) = 0 := by
  constructor
  · rintro (h | ⟨k, hk, he⟩)
    · rw [← lcSum_add_cOf ω hσ, lcSum_eq_of_ok hσ hα h]
      exact CharTwo.add_self_eq_zero _
    · exact absurd (by rw [he]; exact CharTwo.add_self_eq_zero _) (hα k hk)
  · intro h
    left
    refine ⟨fun i ↦ w i / (α + ω i) + P i / (α + ω (σ i)), fun i hi ↦ ?_, ?_⟩
    · have h1 := hα i (mem_union_left _ (mem_range.mpr hi))
      have h2 := hα _ (hσ i hi)
      field_simp
    · have e := lcSum_add_cOf ω hσ w P pub α
      rw [h] at e
      exact CharTwo.add_eq_zero.mp e

/-- The pole sum of residue polynomials, as a polynomial in `γ`. -/
noncomputable def poleG (T : Finset ℕ) (ω : ℕ → F) (rG : ℕ → F[X]) (α : F) : F[X] :=
  ∑ k ∈ T, C (α + ω k)⁻¹ * rG k

theorem eval_poleG (T : Finset ℕ) (rG : ℕ → F[X]) (α γ : F) :
    (poleG T ω rG α).eval γ = ∑ k ∈ T, (rG k).eval γ / (α + ω k) := by
  unfold poleG
  rw [eval_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, div_eq_inv_mul]

theorem natDegree_poleG_le (T : Finset ℕ) (rG : ℕ → F[X]) (α : F) {d : ℕ}
    (hdeg : ∀ k ∈ T, (rG k).natDegree ≤ d) : (poleG T ω rG α).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun k hk ↦ (natDegree_C_mul_le _ _).trans (hdeg k hk)

theorem coeff_poleG (T : Finset ℕ) (rG : ℕ → F[X]) (α : F) (j : ℕ) :
    (poleG T ω rG α).coeff j = ∑ k ∈ T, (rG k).coeff j / (α + ω k) := by
  unfold poleG
  rw [← lcoeff_apply, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [lcoeff_apply, coeff_C_mul, div_eq_inv_mul]

variable [Fintype F] [DecidableEq F]

/-- A pole: `α` is a tag's point. -/
theorem pole_iff {α : F} : (∃ k ∈ tags n J τ, α = ω k) ↔ ¬ ∀ k ∈ tags n J τ, α + ω k ≠ 0 := by
  constructor
  · rintro ⟨k, hk, rfl⟩ h
    exact h k hk (CharTwo.add_self_eq_zero _)
  · intro h
    push Not at h
    obtain ⟨k, hk, he⟩ := h
    exact ⟨k, hk, CharTwo.add_eq_zero.mp he⟩

variable (w : ℕ → F) (P pub : F → ℕ → F) (rG : ℕ → F[X]) (d : ℕ)

open Classical in
/-- **The round of `α`**: if the residues are polynomials in `γ` of degree at most `d < |F|`, one of them nonzero, at
most `2|T| − 1` values of `α` reach the state after `α` at every `γ`. -/
theorem card_lcOK_all_le (hσ : ∀ i < n, σ i ∈ tags n J τ) (hω : Set.InjOn ω (tags n J τ : Set ℕ))
    (hrG : ∀ k ∈ tags n J τ, ∀ γ, (rG k).eval γ = residue n σ J τ w (P γ) (pub γ) k)
    (hdeg : ∀ k ∈ tags n J τ, (rG k).natDegree ≤ d) (hd : d < Fintype.card F)
    (hne : ∃ k ∈ tags n J τ, rG k ≠ 0) :
    (univ.filter fun α : F ↦ ∀ γ, LCOK ω n σ J τ w (P γ) (pub γ) α).card ≤ 2 * (tags n J τ).card - 1 := by
  set T := tags n J τ
  obtain ⟨k₀, hk₀, hr₀⟩ := hne
  obtain ⟨j₀, hj₀⟩ : ∃ j, (rG k₀).coeff j ≠ 0 := by
    by_contra h
    push Not at h
    exact hr₀ (by ext j; rw [h j, coeff_zero])
  set S1 := univ.filter fun α : F ↦ ∃ k ∈ T, α = ω k
  set S2 := univ.filter fun α : F ↦ (∀ k ∈ T, α + ω k ≠ 0) ∧ ∑ k ∈ T, (rG k).coeff j₀ / (α + ω k) = 0
  have hsub : (univ.filter fun α : F ↦ ∀ γ, LCOK ω n σ J τ w (P γ) (pub γ) α) ⊆ S1 ∪ S2 := by
    intro α hα
    have hall := (mem_filter.mp hα).2
    rw [mem_union]
    by_cases hp : ∃ k ∈ T, α = ω k
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hp⟩)
    right
    have hα' : ∀ k ∈ T, α + ω k ≠ 0 := by
      by_contra h
      exact hp (pole_iff.mpr h)
    have hz : poleG T ω rG α = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ univ (fun γ _ ↦ ?_)
        (lt_of_le_of_lt (natDegree_poleG_le (ω := ω) T rG α hdeg) (by rwa [card_univ]))
      rw [eval_poleG]
      rw [← (lcOK_iff_poleSum hσ hα').mp (hall γ)]
      exact sum_congr rfl fun k hk ↦ by rw [hrG k hk]
    refine mem_filter.mpr ⟨mem_univ _, hα', ?_⟩
    rw [← coeff_poleG, hz, coeff_zero]
  have c1 : S1.card ≤ T.card := by
    refine (card_le_card fun α hα ↦ ?_).trans (card_image_le (s := T) (f := ω))
    obtain ⟨k, hk, rfl⟩ := (mem_filter.mp hα).2
    exact mem_image_of_mem ω hk
  have c2 : S2.card ≤ T.card - 1 :=
    card_poleSum_eq_zero_le T ω (fun k ↦ (rG k).coeff j₀) hω ⟨k₀, hk₀, hj₀⟩
  have hT : 1 ≤ T.card := card_pos.mpr ⟨k₀, hk₀⟩
  calc _ ≤ (S1 ∪ S2).card := card_le_card hsub
    _ ≤ S1.card + S2.card := card_union_le _ _
    _ ≤ T.card + (T.card - 1) := Nat.add_le_add c1 c2
    _ = 2 * T.card - 1 := by omega

open Classical in
/-- **The round of `γ`**: at an `α` that does not reach the state after `α` at every `γ`, at most `d` values of `γ`
reach it. -/
theorem card_lcOK_gamma_le (hσ : ∀ i < n, σ i ∈ tags n J τ)
    (hrG : ∀ k ∈ tags n J τ, ∀ γ, (rG k).eval γ = residue n σ J τ w (P γ) (pub γ) k)
    (hdeg : ∀ k ∈ tags n J τ, (rG k).natDegree ≤ d) {α : F}
    (hα : ¬ ∀ γ, LCOK ω n σ J τ w (P γ) (pub γ) α) :
    (univ.filter fun γ : F ↦ LCOK ω n σ J τ w (P γ) (pub γ) α).card ≤ d := by
  set T := tags n J τ
  have hα' : ∀ k ∈ T, α + ω k ≠ 0 := by
    by_contra h
    exact hα fun _ ↦ Or.inr (pole_iff.mpr h)
  have hev : ∀ γ, LCOK ω n σ J τ w (P γ) (pub γ) α ↔ (poleG T ω rG α).eval γ = 0 := fun γ ↦ by
    rw [lcOK_iff_poleSum hσ hα', eval_poleG]
    exact Eq.congr_left (sum_congr rfl fun k hk ↦ by rw [hrG k hk])
  have hne : poleG T ω rG α ≠ 0 := by
    intro h0
    exact hα fun γ ↦ (hev γ).mpr (by rw [h0, eval_zero])
  refine (card_le_card fun γ hγ ↦ ?_).trans
    (((Multiset.toFinset_card_le _).trans (card_roots' _)).trans (natDegree_poleG_le (ω := ω) T rG α hdeg))
  rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, ← hev]
  exact (mem_filter.mp hγ).2

end Generic

end Pi2.Sound

/-- info: 'Pi2.Sound.card_lcOK_all_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.card_lcOK_all_le

/-- info: 'Pi2.Sound.card_lcOK_gamma_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.card_lcOK_gamma_le

end
