-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-F). The probability laws are VCVio's (pinned by leanerVM `mumbai`
-- 6175f1a0, Apache-2.0).
import Coupling.Basic

/-!
# A block the view does not see is uniform given the view (`block_uniform`)

`ZK_PLAIN_WHIR.md` §3, "(V5)": fix a view `x` and a block map `blk` (an unopened leaf's first absorbed block, `17`
words of `K`). If every shift `τ` of the block is made by a mask shift `ρ` that keeps the view `x`
(`construction_block`, `BlockFree`), then given the view the block is uniform: every value `β` is taken by the same
number of masks, `1/|B|` of those giving `x`.

* `card_block`: the counting form, `#{r | v r = x ∧ blk r = β} · |B| = #{r | v r = x}`.
* `prEvent_block`: under a uniform mask, `Pr[v r = x ∧ blk r = β] = Pr[v r = x] / |B|`.
-/

open OracleComp
open scoped ENNReal

namespace V5z.Coupling

section Count

variable {R V B : Type} [Fintype R] [AddCommGroup R] [AddCommGroup B] [DecidableEq V] [DecidableEq B]

/-- A fiber of the block among the masks giving the view `x`. -/
def fiber (v : R → V) (blk : R → B) (x : V) (β : B) : Finset R :=
  Finset.univ.filter fun r ↦ v r = x ∧ blk r = β

theorem card_fiber_le (v : R → V) (blk : R → B) (x : V)
    (h : ∀ τ, ∃ ρ : R, ∀ r, v r = x → v (r + ρ) = x ∧ blk (r + ρ) = blk r + τ) (β β' : B) :
    (fiber v blk x β).card ≤ (fiber v blk x β').card := by
  obtain ⟨ρ, hρ⟩ := h (β' - β)
  refine Finset.card_le_card_of_injOn (fun r ↦ r + ρ) ?_ ?_
  · intro r hr
    simp only [fiber, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
    obtain ⟨h₁, h₂⟩ := hρ r hr.1
    refine ⟨h₁, ?_⟩
    rw [h₂, hr.2]
    abel
  · intro r₁ _ r₂ _ he
    exact add_right_cancel he

/-- **The block is uniform given the view**, counting. -/
theorem card_block [Fintype B] (v : R → V) (blk : R → B) (x : V)
    (h : ∀ τ, ∃ ρ : R, ∀ r, v r = x → v (r + ρ) = x ∧ blk (r + ρ) = blk r + τ) (β : B) :
    (fiber v blk x β).card * Fintype.card B = (Finset.univ.filter fun r ↦ v r = x).card := by
  have hall : ∀ β', (fiber v blk x β').card = (fiber v blk x β).card := fun β' ↦
    le_antisymm (card_fiber_le v blk x h β' β) (card_fiber_le v blk x h β β')
  have hs := Finset.card_eq_sum_card_fiberwise (f := blk) (s := Finset.univ.filter fun r ↦ v r = x)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [hs]
  have hf : ∀ β', ((Finset.univ.filter fun r ↦ v r = x).filter fun r ↦ blk r = β') = fiber v blk x β' := by
    intro β'
    ext r
    simp [fiber]
  simp only [hf, hall, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact mul_comm _ _

end Count

section Prob

variable {R V B : Type} [Fintype R] [AddCommGroup R] [SampleableType R] [Fintype B] [AddCommGroup B]

/-- **`block_uniform`**: under a uniform mask, the block takes each value with probability `1/|B|` given the
view. -/
theorem prEvent_block (v : R → V) (blk : R → B) (x : V)
    (h : ∀ τ, ∃ ρ : R, ∀ r, v r = x → v (r + ρ) = x ∧ blk (r + ρ) = blk r + τ) (β : B) :
    Pr{let r ← $ᵗ R}[v r = x ∧ blk r = β] = Pr{let r ← $ᵗ R}[v r = x] * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  classical
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample, ← card_block v blk x h β]
  have hB : (Fintype.card B : ℝ≥0∞) ≠ 0 := by
    have := Fintype.card_pos (α := B)
    exact_mod_cast this.ne'
  have hfib : (Finset.univ.filter fun r ↦ v r = x ∧ blk r = β) = fiber v blk x β := by
    ext r; simp [fiber]
  rw [hfib, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv]
  set a : ℝ≥0∞ := ((fiber v blk x β).card : ℝ≥0∞)
  set b : ℝ≥0∞ := (Fintype.card B : ℝ≥0∞)
  set c : ℝ≥0∞ := (Fintype.card R : ℝ≥0∞)
  rw [show a * b * c⁻¹ * b⁻¹ = a * c⁻¹ * (b * b⁻¹) by ring,
    ENNReal.mul_inv_cancel hB (ENNReal.natCast_ne_top _), mul_one]

end Prob

end V5z.Coupling
