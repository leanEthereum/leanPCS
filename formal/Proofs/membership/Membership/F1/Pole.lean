-- Ported from b928045d:formal/legacy/Kc5/Kc5/Pole.lean: leanVM module style, namespaces `V5zCore.Kc5`, `Kc5` as `Membership.F1`, declarations unchanged.
-- Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: the Lean port of `docs/membership/V5Z_POLES.md` §2–3 (the residue equations and the peeling step) and
-- §1's count, in the style of `formal/Kc3/Pole.lean` but with multiplicities, by cleared numerators and their
-- derivative at a label (`docs/LEAN_V5Z_PLAN.md`, risk R2). Generic in the cells, the terms and their owned cells;
-- `Kc5.Core` instantiates it on `V5zCore.Kc5`'s wiring.
module

public import Membership.F1.Numerators

@[expose] public section

/-!
# The residue equations and the peeling step, generically

Terms `τ` own the edges `c → σ c` of their cells `own t`; term `t` has a pole of order `mu σ own t x ∈ {0, 1, 2}` at
the label of `x`. Over the common denominator `Π (X + a)²`, at the root `−a x₀`:

* **`residue_eq₂`** (order 2, `V5Z_POLES.md` (R2)): `numB = Σ_{μ_t(x₀) = 2} ε_t ρ_t`;
* **`residue_eq₁`** (order 1, (R1), (R1′)): the derivative is `Σ_{μ_t(x₀) = 1} ε_t ρ_t + Σ_{μ_t(x₀) = 2} ε_t ρ'_t`;
  every `ρ_t ≠ 0` (`eval_rest_ne_zero`, the labels distinct).
* **`err_step`**: if `B`'s numerator is zero and every other term with a pole at `x₀` has no error, neither has
  `t`. The peeling's induction (`Kc5.Core`) is this step.
* **`card_round1_generic`**: unless `w` is constant on `σ`'s cycles and every error is zero (`hzero`), at most
  `n + d` values `α ∈ E`, none a root of a label's factor, make `A(α) + Y³ B(α)` vanish; `d` the cells where a term
  has a double pole (`dCount`). With the `n` labels themselves, `(2n + d)/|E|`.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Membership.F1

section Residues

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {τ : Type*} [Fintype τ]

/-- Term `t` owns an edge at `x`: the edge out of `x` (`x ∈ own t`) or into `x` (`σ⁻¹ x ∈ own t`). -/
def OwnsAt (σ : Equiv.Perm ι) (own : τ → Finset ι) (t : τ) (x : ι) : Prop :=
  x ∈ own t ∨ σ.symm x ∈ own t

theorem mu_pos_iff (σ : Equiv.Perm ι) (own : τ → Finset ι) (t : τ) (x : ι) :
    0 < mu σ own t x ↔ OwnsAt σ own t x := by
  unfold mu OwnsAt
  split_ifs with h1 h2 h2 <;> simp_all

/-- **The order-2 residue equation**: only the terms with a double pole at `x₀` are seen. -/
theorem residue_eq₂ (a : ι → F) (σ : Equiv.Perm ι) (own : τ → Finset ι) (e : τ → F) (x₀ : ι) :
    (numB a (fun _ => 2) σ own e).eval (-a x₀) =
      ∑ t ∈ univ.filter (fun t => mu σ own t x₀ = 2),
        e t * (rest a (fun _ => 2) (mu σ own t) x₀).eval (-a x₀) := by
  classical
  unfold numB
  rw [eval_finsetSum, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  rw [eval_mul, eval_C]
  split_ifs with h
  · rw [eval_cof_of_eq a h]
  · rw [eval_cof_of_lt a (by have := mu_le_two σ own t x₀; omega), mul_zero]

/-- **The order-1 residue equation**: the derivative sees the simple poles at `x₀` with their residue
coefficients, and the double poles with another coefficient. -/
theorem residue_eq₁ (a : ι → F) (σ : Equiv.Perm ι) (own : τ → Finset ι) (e : τ → F) (x₀ : ι) :
    (derivative (numB a (fun _ => 2) σ own e)).eval (-a x₀) =
      ∑ t ∈ univ.filter (fun t => mu σ own t x₀ = 1),
          e t * (rest a (fun _ => 2) (mu σ own t) x₀).eval (-a x₀) +
        ∑ t ∈ univ.filter (fun t => mu σ own t x₀ = 2),
          e t * (derivative (cof a (fun _ => 2) (mu σ own t))).eval (-a x₀) := by
  classical
  unfold numB
  rw [derivative_sum, eval_finsetSum, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [derivative_C_mul, eval_mul, eval_C]
  have h2 := mu_le_two σ own t x₀
  split_ifs with h h'
  · omega
  · rw [eval_derivative_cof_of_succ a (by simp [h]), add_zero]
  · rw [zero_add]
  · rw [eval_derivative_cof_of_add_two_le a (by simp; omega), mul_zero, add_zero]

/-- **One peeling step**: if `B`'s numerator is zero and every other term with a pole at `x₀` has no error, then
`t`, which has a pole there, has no error. -/
theorem err_step {a : ι → F} (ha : Function.Injective a) {σ : Equiv.Perm ι} {own : τ → Finset ι} {e : τ → F}
    (hN : numB a (fun _ => 2) σ own e = 0) {t : τ} {x₀ : ι} (ht : OwnsAt σ own t x₀)
    (hz : ∀ s, s ≠ t → OwnsAt σ own s x₀ → e s = 0) : e t = 0 := by
  classical
  have hpos := (mu_pos_iff σ own t x₀).mpr ht
  have hρ := eval_rest_ne_zero ha (fun _ => 2) (mu σ own t) x₀
  have hother : ∀ s, s ≠ t → 0 < mu σ own s x₀ → e s = 0 := fun s hs h =>
    hz s hs ((mu_pos_iff σ own s x₀).mp h)
  by_cases h2 : mu σ own t x₀ = 2
  · have h0 := residue_eq₂ a σ own e x₀
    rw [hN, eval_zero, sum_eq_single t] at h0
    · exact (mul_eq_zero.mp h0.symm).resolve_right hρ
    · intro s hs hst
      rw [hother s hst (by rw [(mem_filter.mp hs).2]; omega), zero_mul]
    · intro h; exact absurd (mem_filter.mpr ⟨mem_univ t, h2⟩) h
  · have h1 : mu σ own t x₀ = 1 := by have := mu_le_two σ own t x₀; omega
    have h0 := residue_eq₁ a σ own e x₀
    rw [hN, derivative_zero, eval_zero, sum_eq_single t, sum_eq_zero, add_zero] at h0
    · exact (mul_eq_zero.mp h0.symm).resolve_right hρ
    · intro s hs
      have hs2 := (mem_filter.mp hs).2
      have hst : s ≠ t := fun h => h2 (h ▸ hs2)
      rw [hother s hst (by omega), zero_mul]
    · intro s hs hst
      rw [hother s hst (by rw [(mem_filter.mp hs).2]; omega), zero_mul]
    · intro h; exact absurd (mem_filter.mpr ⟨mem_univ t, h1⟩) h

end Residues

section Count

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {τ : Type*} [Fintype τ]

/-- The least common denominator's exponents: `2` where some term has a double pole, else `1`. -/
noncomputable def kmin (σ : Equiv.Perm ι) (own : τ → Finset ι) (x : ι) : ℕ :=
  by classical exact if ∃ t, mu σ own t x = 2 then 2 else 1

/-- `d`: the cells where some term has a double pole (`half::double_poles`). -/
noncomputable def dCount (σ : Equiv.Perm ι) (own : τ → Finset ι) : ℕ :=
  by classical exact (univ.filter fun x => ∃ t, mu σ own t x = 2).card

theorem one_le_kmin (σ : Equiv.Perm ι) (own : τ → Finset ι) (x : ι) : 1 ≤ kmin σ own x := by
  unfold kmin; split_ifs <;> omega

theorem kmin_le_two (σ : Equiv.Perm ι) (own : τ → Finset ι) (x : ι) : kmin σ own x ≤ 2 := by
  unfold kmin; split_ifs <;> omega

theorem mu_le_kmin (σ : Equiv.Perm ι) (own : τ → Finset ι) (t : τ) (x : ι) :
    mu σ own t x ≤ kmin σ own x := by
  unfold kmin
  split_ifs with h
  · exact mu_le_two σ own t x
  · push Not at h
    have := mu_le_two σ own t x
    have := h t
    omega

theorem sum_kmin (σ : Equiv.Perm ι) (own : τ → Finset ι) :
    ∑ x, kmin σ own x = Fintype.card ι + dCount σ own := by
  classical
  unfold kmin dCount
  have : ∀ x, (if ∃ t, mu σ own t x = 2 then 2 else 1) =
      1 + (if ∃ t, mu σ own t x = 2 then 1 else 0) := fun x => by split_ifs <;> rfl
  simp only [this, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [sum_boole]
  simp

theorem dCount_le (σ : Equiv.Perm ι) (own : τ → Finset ι) : dCount σ own ≤ Fintype.card ι := by
  classical
  unfold dCount
  exact card_le_univ _

/-- On `E`, where no label's factor vanishes, the merged numerator is the denominator times `A + Y³ B`. -/
theorem eval_merged (ℓ : ι → K) (k : ι → ℕ) (hk1 : ∀ x, 1 ≤ k x) (σ : Equiv.Perm ι) (own : τ → Finset ι)
    (hk : ∀ t x, mu σ own t x ≤ k x) (w : ι → K) (ε : τ → K) (Y3 α : E)
    (hα : ∀ x, α + algebraMap K E (ℓ x) ≠ 0) :
    ((numA ℓ k σ w).map (algebraMap K E) + C Y3 * (numB ℓ k σ own ε).map (algebraMap K E)).eval α =
      (denom (fun x => algebraMap K E (ℓ x)) k).eval α *
        (copySum (fun x => algebraMap K E (ℓ x)) σ (fun x => algebraMap K E (w x)) α +
          Y3 * errSum (fun x => algebraMap K E (ℓ x)) σ own (fun t => algebraMap K E (ε t)) α) := by
  rw [eval_add, eval_mul, eval_C, map_numA, map_numB, eval_numA _ hk1 σ _ hα, eval_numB _ σ own hk _ hα]
  ring

/-- **The first challenge's count, generically** (`V5Z_POLES.md` §1): `Y³ ∉ K`; `hzero` says that the cleared
numerators' vanishing over `Π (X + ℓ)²` forces the copies and every error (`linearCopy_residues`, the peeling).
Unless the copies hold and every error is zero, at most `n + d` values `α ∈ E` with no vanishing factor make
`A(α) + Y³ B(α)` vanish. -/
theorem card_round1_generic [Fintype E] [DecidableEq E] (ℓ : ι → K) (σ : Equiv.Perm ι) (own : τ → Finset ι)
    (w : ι → K) (ε : τ → K) {Y3 : E} (hY : Y3 ∉ Set.range (algebraMap K E))
    (hzero : numA ℓ (fun _ => 2) σ w = 0 → numB ℓ (fun _ => 2) σ own ε = 0 →
      (∀ c, w (σ c) = w c) ∧ ∀ t, ε t = 0)
    (hbad : ¬ ((∀ c, w (σ c) = w c) ∧ ∀ t, ε t = 0)) :
    (univ.filter fun α : E => (∀ x, α + algebraMap K E (ℓ x) ≠ 0) ∧
        copySum (fun x => algebraMap K E (ℓ x)) σ (fun x => algebraMap K E (w x)) α +
          Y3 * errSum (fun x => algebraMap K E (ℓ x)) σ own (fun t => algebraMap K E (ε t)) α = 0).card ≤
      Fintype.card ι + dCount σ own := by
  set k := kmin σ own
  have hk1 : ∀ x, 1 ≤ k x := one_le_kmin σ own
  have hk : ∀ t x, mu σ own t x ≤ k x := mu_le_kmin σ own
  have hk2 : ∀ x, k x ≤ (fun _ => 2) x := kmin_le_two σ own
  have hpq : ¬ (numA ℓ k σ w = 0 ∧ numB ℓ k σ own ε = 0) := by
    rintro ⟨hA, hB⟩
    refine hbad (hzero ?_ ?_)
    · rw [numA_mono ℓ hk1 hk2 σ w, hA, zero_mul]
    · rw [numB_mono ℓ σ own hk hk2 ε, hB, zero_mul]
  rw [← sum_kmin σ own]
  refine card_merge_le hY hpq (natDegree_numA_le ℓ k σ w) (natDegree_numB_le ℓ k σ own ε) _ fun α hα => ?_
  obtain ⟨hlab, hsum⟩ := (mem_filter.mp hα).2
  rw [eval_merged ℓ k hk1 σ own hk w ε Y3 α hlab, hsum, mul_zero]

end Count

end Membership.F1

end
