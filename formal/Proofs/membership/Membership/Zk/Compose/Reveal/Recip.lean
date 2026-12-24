-- Ported from b928045d:formal/legacy/Zk5Reveal/Zk5Reveal/Recip.lean: leanVM module style; at `Spec.Field`'s `K ⊂ E`, with the
-- vendored `LeanPcs.ZkAlg`'s `combo` and `dual_pi_repr`.
module

public import Membership.Zk.Compose.Reveal.Quad
import Mathlib.Tactic

/-!
# `e ↦ Σ_i e_i g(i)/(σ + τ_i)` is onto unless a quadratic relation holds

`docs/membership/V5Z_HIDING.md` §3, Lemmas A and B, the direction used: for `σ ∉ K`, `τ : ι → K` and
`g : κ → ι → K`, the `K`-linear map `Φ(e) = (Σ_i e_i g_k(i)/(σ + τ_i))_k ∈ E^κ` (`combo (recipW σ τ g)`) is onto
**unless** there are quadratics `ℓ_k ∈ K[τ]_{≤ 2}`, not all zero, with `Σ_k g_k(i) ℓ_k(τ_i) = 0` at every `i`
(`NoRel`).

*Proof.* A `K`-linear form vanishing on the image is `y ↦ Σ_k trK (θ_k y_k)` (`dual_pi_repr`), so
`Σ_k g_k(i) trK (θ_k/(σ + τ_i)) = 0` at every `i`. By `factor`, `1/(σ + τ) = (τ² + Q₁ τ + Q₀)/ν(τ)`, `ν(τ) ∈ K`
nonzero: multiplying by `ν(τ_i)`, `Σ_k g_k(i) ℓ_k(τ_i) = 0` with `ℓ_k = (trK (θ_k Q₀), trK (θ_k Q₁), trK θ_k)`. So
every `ℓ_k` is zero, so every `θ_k` (`factor`'s last part), so the form.
-/

@[expose] public section

namespace Membership.Zk.Compose

open LeanVM.Parameters
open LeanPcs.ZkAlg (trK combo combo_apply dual_pi_repr)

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
theorem recip_surjective {σ : E} (hσ : σ ∉ Set.range (algebraMap K E)) (τ : ι → K)
    (g : κ → ι → K) (h : NoRel τ g) : Function.Surjective (combo (recipW σ τ g)) := by
  by_contra hns
  have hlt : LinearMap.range (combo (recipW σ τ g)) < ⊤ :=
    lt_top_iff_ne_top.2 fun htop ↦ hns (LinearMap.range_eq_top.1 htop)
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  obtain ⟨θ, hθ⟩ := dual_pi_repr f
  -- `f` vanishes on the image of every basis vector.
  have hvan : ∀ i, ∑ k, trK (θ k * recipW σ τ g k i) = 0 := by
    intro i
    have : f (combo (recipW σ τ g) (Pi.single i 1)) = 0 := by
      have h' : f (combo (recipW σ τ g) (Pi.single i 1)) ∈
          Submodule.map f (LinearMap.range (combo (recipW σ τ g))) := ⟨_, ⟨_, rfl⟩, rfl⟩
      rw [hf] at h'; exact h'
    have hc : combo (recipW σ τ g) (Pi.single i 1) = fun k ↦ recipW σ τ g k i := by
      funext k
      rw [combo_apply, Finset.sum_eq_single i (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same, map_one, one_mul]
    rw [hc, hθ] at this
    exact this
  obtain ⟨Q₀, Q₁, ν, hfac, hν, hdet⟩ := factor hσ
  -- the quadratics `ℓ_k`
  let ℓ : κ → Fin 3 → K := fun k ↦ ![trK (θ k * Q₀), trK (θ k * Q₁), trK (θ k)]
  -- one term, times `ν(τ_i)`
  have hterm : ∀ k i, trK (θ k * recipW σ τ g k i) * ν (τ i) = g k i * q3 (ℓ k) (τ i) := by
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

end Membership.Zk.Compose

end
