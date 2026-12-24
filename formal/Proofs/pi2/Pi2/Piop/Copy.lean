module

public import Pi2.Piop.Pole
import Mathlib.Tactic.LinearCombination

/-!
# The linear copy argument with virtual pushes

`docs/recursion.md` §6 (`crates/leanvm/rec/src/pi2/{circuit,verifier}.rs`). Position `i < n` pulls its value `w i` at
its own tag `i` and pushes `P i` to the tag `σ i`; the public side's term `j < J` gives `pub j` at the outside tag
`τ j`. Tags are naturals, their points `ω`. As rational functions of `α`,

`lcSum + cOf = Σ_(k ∈ T) residue k / (α + ω_k)`   (`lcSum_add_cOf`, any `σ` into the tags `T = [0, n) ∪ τ[0, J)`),

the residue at a tag the sum of what is pulled and pushed there. **Balanced** (every residue zero) is the circuit's
relation; for a valid copy (`CopyValid`: `σ` injective into the tags, `τ` injective and outside) it reads **every pull
equals the push meant for it, every position no push reaches is zero, every public tag's push is its public value**
(`balanced_iff`).

**The state after `α, γ`** (`LCOK`): some `h` with `h D = w (α + ω_σ) + P (α + ω)` at every position and
`Σ h = c(α)`, or `α` a pole; the values depend on `γ` (the ports' fingerprints, the public side). `Pi2.Sound.Bad`
counts the `α` and the `γ` that reach it.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi2.Piop

open Finset Polynomial

variable {F : Type} [Field F] [CharP F 2]

/-! ## The sums and the residues -/

/-- The tags: the positions and the public terms' tags. -/
def tags (n J : ℕ) (τ : ℕ → ℕ) : Finset ℕ := range n ∪ (range J).image τ

/-- **The positions' sum** `Σ_i (w_i / (α + ω_i) + P_i / (α + ω_(σ i)))`. -/
def lcSum (ω : ℕ → F) (n : ℕ) (σ : ℕ → ℕ) (w P : ℕ → F) (α : F) : F :=
  ∑ i ∈ range n, (w i / (α + ω i) + P i / (α + ω (σ i)))

/-- **The public side's sum** `c(α) = Σ_j pub_j / (α + ω_(τ j))`. -/
def cOf (ω : ℕ → F) (J : ℕ) (τ : ℕ → ℕ) (pub : ℕ → F) (α : F) : F :=
  ∑ j ∈ range J, pub j / (α + ω (τ j))

/-- **The residue at tag `k`**: the pull there, the pushes there, the public value there. -/
def residue (n : ℕ) (σ : ℕ → ℕ) (J : ℕ) (τ : ℕ → ℕ) (w P pub : ℕ → F) (k : ℕ) : F :=
  (if k < n then w k else 0) + ∑ i ∈ range n, (if σ i = k then P i else 0) +
    ∑ j ∈ range J, (if τ j = k then pub j else 0)

/-- **Balanced**: every residue zero, the relation of the copy argument. -/
def Balanced (n : ℕ) (σ : ℕ → ℕ) (J : ℕ) (τ : ℕ → ℕ) (w P pub : ℕ → F) : Prop :=
  ∀ k ∈ tags n J τ, residue n σ J τ w P pub k = 0

/-- A sum regrouped by where `g` sends each term, inside a set that holds every image. -/
theorem sum_regroup {S I : Finset ℕ} (g : ℕ → ℕ) (hg : ∀ i ∈ I, g i ∈ S) (f : ℕ → F) (d : ℕ → F) :
    ∑ k ∈ S, (∑ i ∈ I, if g i = k then f i else 0) / d k = ∑ i ∈ I, f i / d (g i) := by
  simp only [Finset.sum_div, ite_div, zero_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_ite_eq S (g i) (fun k ↦ f i / d k), ite_eq_left (hg i hi)]

/-- **The regrouping**: the two sums are one sum over the tags, of the residues. -/
theorem lcSum_add_cOf (ω : ℕ → F) {n J : ℕ} {σ τ : ℕ → ℕ} (hσ : ∀ i < n, σ i ∈ tags n J τ) (w P pub : ℕ → F)
    (α : F) :
    lcSum ω n σ w P α + cOf ω J τ pub α =
      ∑ k ∈ tags n J τ, residue n σ J τ w P pub k / (α + ω k) := by
  unfold residue lcSum cOf
  simp only [add_div, Finset.sum_add_distrib]
  have hA : ∑ k ∈ tags n J τ, (if k < n then w k else 0) / (α + ω k) = ∑ i ∈ range n, w i / (α + ω i) := by
    have := sum_regroup (S := tags n J τ) (I := range n) id (fun i hi ↦ Finset.mem_union_left _ hi) w
      (fun k ↦ α + ω k)
    simp only [id] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_ite_eq' (range n) k w]
    simp only [Finset.mem_range]
  have hB := sum_regroup (S := tags n J τ) (I := range n) σ (fun i hi ↦ hσ i (Finset.mem_range.mp hi)) P
    (fun k ↦ α + ω k)
  have hC := sum_regroup (S := tags n J τ) (I := range J) τ
    (fun j hj ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem τ hj)) pub (fun k ↦ α + ω k)
  rw [hA, hB, hC]

/-! ## A valid copy: the relation, concretely -/

/-- **A valid copy** (`Circuit::validate`): `σ` injective, into the positions or the public tags; `τ` injective, its
tags outside the positions, each pushed to. -/
structure CopyValid (n : ℕ) (σ : ℕ → ℕ) (J : ℕ) (τ : ℕ → ℕ) : Prop where
  sigma_inj : ∀ i < n, ∀ i' < n, σ i = σ i' → i = i'
  sigma_mem : ∀ i < n, σ i < n ∨ ∃ j < J, σ i = τ j
  tau_inj : ∀ j < J, ∀ j' < J, τ j = τ j' → j = j'
  tau_out : ∀ j < J, n ≤ τ j
  tau_hit : ∀ j < J, ∃ i < n, σ i = τ j

theorem CopyValid.sigma_tags {n J : ℕ} {σ τ : ℕ → ℕ} (hV : CopyValid n σ J τ) {i : ℕ} (hi : i < n) :
    σ i ∈ tags n J τ := by
  rcases hV.sigma_mem i hi with h | ⟨j, hj, h⟩
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, h.symm⟩)

/-- There are at most `n + J` tags. -/
theorem card_tags_le (n J : ℕ) (τ : ℕ → ℕ) : (tags n J τ).card ≤ n + J :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_range n).le
    (Finset.card_image_le.trans (Finset.card_range J).le))

section Valid

variable {n J : ℕ} {σ τ : ℕ → ℕ} (w P pub : ℕ → F)

/-- The pushes at a tag: the one position pushing there, if any. -/
theorem sum_push_eq (hV : CopyValid n σ J τ) {k : ℕ} {i : ℕ} (hi : i < n) (hk : σ i = k) :
    ∑ i' ∈ range n, (if σ i' = k then P i' else 0) = P i := by
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left hk]
  · intro i' hi' hne
    rw [ite_eq_right]
    exact fun h ↦ hne (hV.sigma_inj i' (Finset.mem_range.mp hi') i hi (h.trans hk.symm))
  · exact fun h ↦ absurd (Finset.mem_range.mpr hi) h

theorem sum_push_eq_zero {k : ℕ} (hk : ∀ i < n, σ i ≠ k) :
    ∑ i ∈ range n, (if σ i = k then P i else 0) = 0 :=
  Finset.sum_eq_zero fun i hi ↦ by rw [ite_eq_right (hk i (Finset.mem_range.mp hi))]

theorem sum_pub_eq_zero (hV : CopyValid n σ J τ) {k : ℕ} (hk : k < n) : ∑ j ∈ range J, (if τ j = k then pub j else 0) = 0 :=
  Finset.sum_eq_zero fun j hj ↦ by
    rw [ite_eq_right]
    have := hV.tau_out j (Finset.mem_range.mp hj)
    omega

theorem sum_pub_eq (hV : CopyValid n σ J τ) {j : ℕ} (hj : j < J) : ∑ j' ∈ range J, (if τ j' = τ j then pub j' else 0) = pub j := by
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl]
  · intro j' hj' hne
    rw [ite_eq_right]
    exact fun h ↦ hne (hV.tau_inj j' (Finset.mem_range.mp hj') j hj h)
  · exact fun h ↦ absurd (Finset.mem_range.mpr hj) h

/-- **The relation, concretely**: balanced iff every pull inside is the push meant for it, every position no push
reaches is zero, and every push to a public tag is its public value. -/
theorem balanced_iff (hV : CopyValid n σ J τ) :
    Balanced n σ J τ w P pub ↔
      (∀ i < n, σ i < n → w (σ i) = P i) ∧ (∀ k < n, (∀ i < n, σ i ≠ k) → w k = 0) ∧
        ∀ i < n, ∀ j < J, σ i = τ j → P i = pub j := by
  constructor
  · intro h
    refine ⟨fun i hi hs ↦ ?_, fun k hk hno ↦ ?_, fun i hi j hj he ↦ ?_⟩
    · have := h (σ i) (hV.sigma_tags hi)
      unfold residue at this
      rw [ite_eq_left hs, sum_push_eq P hV hi rfl, sum_pub_eq_zero pub hV hs, add_zero] at this
      exact CharTwo.add_eq_zero.mp this
    · have := h k (Finset.mem_union_left _ (Finset.mem_range.mpr hk))
      unfold residue at this
      rwa [ite_eq_left hk, sum_push_eq_zero P hno, sum_pub_eq_zero pub hV hk, add_zero, add_zero] at this
    · have := h (τ j) (Finset.mem_union_right _ (Finset.mem_image_of_mem τ (Finset.mem_range.mpr hj)))
      unfold residue at this
      rw [ite_eq_right (by have := hV.tau_out j hj; omega), sum_push_eq P hV hi he, sum_pub_eq pub hV hj, zero_add] at this
      exact CharTwo.add_eq_zero.mp this
  · rintro ⟨h1, h2, h3⟩ k hk
    unfold residue
    by_cases hkn : k < n
    · rw [ite_eq_left hkn, sum_pub_eq_zero pub hV hkn, add_zero]
      by_cases hex : ∃ i < n, σ i = k
      · obtain ⟨i, hi, rfl⟩ := hex
        rw [sum_push_eq P hV hi rfl, h1 i hi hkn]
        exact CharTwo.add_self_eq_zero _
      · push Not at hex
        rw [sum_push_eq_zero P hex, h2 k hkn hex, add_zero]
    · rw [ite_eq_right hkn, zero_add]
      obtain ⟨j, hj, rfl⟩ : ∃ j < J, τ j = k := by
        rcases Finset.mem_union.mp hk with h | h
        · exact absurd (Finset.mem_range.mp h) hkn
        · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
          exact ⟨j, Finset.mem_range.mp hj, he⟩
      rw [sum_pub_eq pub hV hj]
      obtain ⟨i, hi, he⟩ := hV.tau_hit j hj
      rw [sum_push_eq P hV hi he, h3 i hi j hj he]
      exact CharTwo.add_self_eq_zero _

end Valid

/-! ## The round of `α, γ` -/

/-- **The state after `α, γ`**: some `h` on the positions meets `h (α + ω_i)(α + ω_(σ i)) = w_i (α + ω_(σ i)) +
P_i (α + ω_i)` and sums to the public side's `c(α)`, or `α` is a pole (a tag's point). -/
def LCOK (ω : ℕ → F) (n : ℕ) (σ : ℕ → ℕ) (J : ℕ) (τ : ℕ → ℕ) (w P pub : ℕ → F) (α : F) : Prop :=
  (∃ h : ℕ → F, (∀ i < n, h i * ((α + ω i) * (α + ω (σ i))) = w i * (α + ω (σ i)) + P i * (α + ω i)) ∧
      ∑ i ∈ range n, h i = cOf ω J τ pub α) ∨ ∃ k ∈ tags n J τ, α = ω k

/-- Away from the poles, the state's `h` gives `lcSum = c(α)`. -/
theorem lcSum_eq_of_ok {ω : ℕ → F} {n J : ℕ} {σ τ : ℕ → ℕ} (hσ : ∀ i < n, σ i ∈ tags n J τ) {w P pub : ℕ → F}
    {α : F} (hα : ∀ k ∈ tags n J τ, α + ω k ≠ 0)
    (h : ∃ h : ℕ → F, (∀ i < n, h i * ((α + ω i) * (α + ω (σ i))) = w i * (α + ω (σ i)) + P i * (α + ω i)) ∧
      ∑ i ∈ range n, h i = cOf ω J τ pub α) :
    lcSum ω n σ w P α = cOf ω J τ pub α := by
  obtain ⟨h, hid, hsum⟩ := h
  rw [← hsum]
  unfold lcSum
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have h1 := hα i (Finset.mem_union_left _ hi)
  have h2 := hα _ (hσ i hi')
  rw [div_add_div _ _ h1 h2, div_eq_iff (mul_ne_zero h1 h2)]
  linear_combination (-1 : F) * hid i hi'

/-- info: 'Pi2.Piop.balanced_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.balanced_iff
