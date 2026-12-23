-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-N; `docs/membership/V5Z_HIDING.md` §3, Lemmas A and B).
import Zk5Reveal.Quad

/-!
# Lemmas A and B: `e ↦ Σ_i e_i g(i)/(σ + τ_i)` is onto unless a quadratic relation holds

`V5Z_HIDING.md` §3, the direction the theorem uses: for `σ ∉ K`, `τ : ι → K` and `g : κ → ι → K`, the
`K`-linear map

  `Φ(e) = (Σ_i e_i g_k(i)/(σ + τ_i))_k ∈ E^κ`

is onto **unless** there are quadratics `ℓ_k ∈ K[τ]_{≤ 2}`, not all zero, with `Σ_k g_k(i) ℓ_k(τ_i) = 0` at every
`i` (`NoRel`). (With `g_0 = 1` this is Lemma B's `Σ_j ℓ_j(τ_i) g_j(i) = r(τ_i)`, `r = ℓ_0`, and `Φ` is the note's
`Φ^+`.)

*Proof.* A `K`-linear form vanishing on the image is `y ↦ Σ_k trK (θ_k y_k)` (`ZkAlg.dual_pi_repr`), so
`Σ_k g_k(i) trK (θ_k/(σ + τ_i)) = 0` at every `i`. By `factor`, `1/(σ + τ) = (τ² + Q₁ τ + Q₀)/ν(τ)`, `ν(τ) ∈ K`
nonzero: multiplying by `ν(τ_i)`, `Σ_k g_k(i) ℓ_k(τ_i) = 0` with `ℓ_k = (trK (θ_k Q₀), trK (θ_k Q₁), trK θ_k)`. So
every `ℓ_k` is zero, so every `θ_k` (`factor`'s last part), so the form. This replaces the note's windows of four
rows (Lemma A (ii)) by the trace duality of `ZkAlg`; the condition reached is Lemma B's.
-/

set_option linter.unusedSectionVars false

namespace Zk5Reveal

open ZkAlg V5zCore

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E] [CubicOver K E]

/-- A quadratic `ℓ₀ + ℓ₁ τ + ℓ₂ τ²` over `K`, by its coefficients. -/
def q3 (ℓ : Fin 3 → K) (τ : K) : K := ℓ 0 + ℓ 1 * τ + ℓ 2 * τ ^ 2

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **No quadratic relation** (Lemma B's condition): `Σ_k g_k(i) ℓ_k(τ_i) = 0` at every `i` only for `ℓ = 0`. -/
def NoRel (τ : ι → K) (g : κ → ι → K) : Prop :=
  ∀ ℓ : κ → Fin 3 → K, (∀ i, ∑ k, g k i * q3 (ℓ k) (τ i) = 0) → ℓ = 0

/-- The weights `g_k(i)/(σ + τ_i)`. -/
noncomputable def recipW (σ : E) (τ : ι → K) (g : κ → ι → K) : κ → ι → E :=
  fun k i ↦ algebraMap K E (g k i) / (σ + algebraMap K E (τ i))

/-- **Lemmas A and B** (the direction used): off a quadratic relation, `Φ` is onto `E^κ`. -/
theorem recip_surjective [CharP E 2] {σ : E} (hσ : σ ∉ Set.range (algebraMap K E)) (τ : ι → K)
    (g : κ → ι → K) (h : NoRel τ g) : Function.Surjective (combo (K := K) (recipW σ τ g)) := by
  by_contra hns
  have hlt : LinearMap.range (combo (K := K) (recipW σ τ g)) < ⊤ :=
    lt_top_iff_ne_top.2 fun htop ↦ hns (LinearMap.range_eq_top.1 htop)
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  obtain ⟨θ, hθ⟩ := dual_pi_repr f
  -- `f` vanishes on the image of every basis vector.
  have hvan : ∀ i, ∑ k, trK (K := K) (θ k * recipW σ τ g k i) = 0 := by
    intro i
    have : f (combo (K := K) (recipW σ τ g) (Pi.single i 1)) = 0 := by
      have h' : f (combo (K := K) (recipW σ τ g) (Pi.single i 1)) ∈
          Submodule.map f (LinearMap.range (combo (recipW σ τ g))) := ⟨_, ⟨_, rfl⟩, rfl⟩
      rw [hf] at h'; exact h'
    rw [hθ] at this
    convert this using 2 with k
    congr 1
    rw [combo_apply, Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  obtain ⟨Q₀, Q₁, ν, hfac, hν, hdet⟩ := factor (K := K) hσ
  -- the quadratics `ℓ_k`
  let ℓ : κ → Fin 3 → K := fun k ↦ ![trK (K := K) (θ k * Q₀), trK (K := K) (θ k * Q₁), trK (K := K) (θ k)]
  -- one term, times `ν(τ_i)`
  have hterm : ∀ k i, trK (K := K) (θ k * recipW σ τ g k i) * ν (τ i) = g k i * q3 (ℓ k) (τ i) := by
    intro k i
    have hne : σ + algebraMap K E (τ i) ≠ 0 := by
      intro h0
      exact hσ ⟨-τ i, by rw [map_neg]; linear_combination -h0⟩
    have hw : θ k * recipW σ τ g k i * algebraMap K E (ν (τ i)) =
        algebraMap K E (g k i) * (algebraMap K E (τ i) ^ 2 * θ k + algebraMap K E (τ i) * (θ k * Q₁) +
          θ k * Q₀) := by
      rw [← hfac, recipW]
      field_simp
    rw [mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_comm (algebraMap K E _), hw,
      trK_algebraMap_mul, map_add, map_add, ← map_pow, trK_algebraMap_mul, trK_algebraMap_mul]
    simp only [q3, ℓ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hrel : ∀ i, ∑ k, g k i * q3 (ℓ k) (τ i) = 0 := by
    intro i
    have := congrArg (· * ν (τ i)) (hvan i)
    simp only [Finset.sum_mul, zero_mul, hterm] at this
    exact this
  have hℓ := h ℓ hrel
  have hθ0 : ∀ k, θ k = 0 := by
    intro k
    have hk := congrFun hℓ k
    apply hdet
    · exact congrFun hk 2
    · exact congrFun hk 1
    · exact congrFun hk 0
  apply hf0
  refine LinearMap.ext fun y ↦ ?_
  rw [hθ]
  simp [hθ0]

end Zk5Reveal
