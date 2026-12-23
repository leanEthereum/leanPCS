-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-H). Functional closeness (`CloseF`) is `ZK/PcsFresh.lean`'s; the
-- simulation lemmas are VCVio's (`simulateQ`), the style leanerVM's (`mumbai`, 6175f1a0, `common/Common/Prob.lean`).
import ZK.PcsFresh
import Common.Prob

/-!
# Closeness of two simulations, step by step, and its cost averaged over a secret

* `expCost impl ε oa s`: the costs `ε t s` of `oa`'s queries, expected along the run of `oa` against `impl`.
* **`close_simulateQ`**: if every step of `impl₁` is within `ε t s` of `impl₂`'s (`CloseF`), the whole runs are
  within `expCost impl₂ ε oa s` (the costs expected along the second run). `PcsFresh.close`, for any computation.
* **`avg_expCost`**: a family `impl θ` indexed by a secret `θ` with weights `μ`, whose steps depend on `θ` only
  through what they leak (`leak θ t s`) on a reachable set of secrets (`Reach H s`, kept by the refinement of `H` by
  each step's leak): if on every reachable set the costs average to at most `w t · β`, the expected costs of a
  computation of total weight `Q` average to at most `Q · β`.
-/

open OracleComp OracleSpec Common
open scoped ENNReal

namespace MerkleHide

open PcsQuotient.EndToEnd (CloseF)

/-- A common map keeps closeness. -/
theorem CloseF.map {γ δ : Type} {A B : ProbComp γ} {ε : ℝ≥0∞} (h : CloseF A B ε) (f : γ → δ) :
    CloseF (f <$> A) (f <$> B) ε := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact h.bind_right _

section Cost

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α β : Type}

/-- **The expected cost of a computation**: each query `t` at state `s` costs `ε t s`, expected along the run of
`oa` against `impl` from `s`. -/
noncomputable def expCost (impl : QueryImpl spec (StateT σ ProbComp)) (ε : ι → σ → ℝ≥0∞)
    (oa : OracleComp spec α) : σ → ℝ≥0∞ :=
  OracleComp.construct (C := fun _ ↦ σ → ℝ≥0∞) (fun _ _ ↦ 0)
    (fun t _ rec s ↦ ε t s + ∑' p, Pr{let y ← (impl t).run s}[y = p] * rec p.1 p.2) oa

variable (impl : QueryImpl spec (StateT σ ProbComp)) (ε : ι → σ → ℝ≥0∞)

@[simp] theorem expCost_pure (a : α) (s : σ) : expCost impl ε (pure a : OracleComp spec α) s = 0 := rfl

theorem expCost_query_bind (t : ι) (k : spec.Range t → OracleComp spec α) (s : σ) :
    expCost impl ε ((liftM (spec.query t) : OracleComp spec (spec.Range t)) >>= k) s =
      ε t s + ∑' p, Pr{let y ← (impl t).run s}[y = p] * expCost impl ε (k p.1) p.2 := rfl

theorem run_query_bind (t : ι) (k : spec.Range t → OracleComp spec α) (s : σ) :
    (simulateQ impl ((liftM (spec.query t) : OracleComp spec (spec.Range t)) >>= k)).run s =
      (impl t).run s >>= fun p ↦ (simulateQ impl (k p.1)).run p.2 := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

/-- **Two simulations close step by step are close**, within the costs expected along the second. -/
theorem close_simulateQ (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)) (ε : ι → σ → ℝ≥0∞)
    (h : ∀ t s, CloseF ((impl₁ t).run s) ((impl₂ t).run s) (ε t s)) (oa : OracleComp spec α) (s : σ) :
    CloseF ((simulateQ impl₁ oa).run s) ((simulateQ impl₂ oa).run s) (expCost impl₂ ε oa s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simpa using CloseF.refl _
  | query_bind t k ih =>
    rw [run_query_bind, run_query_bind, expCost_query_bind]
    exact ((h t s).bind_right _).trans
      (CloseF.bind_left ((impl₂ t).run s) (fun p ↦ expCost impl₂ ε (k p.1) p.2) fun p ↦ ih p.1 p.2)

/-- **The expected cost of a bind**: the first part's, then the second's expected along the first's run. -/
theorem expCost_bind (oa : OracleComp spec α) (f : α → OracleComp spec β) (s : σ) :
    expCost impl ε (oa >>= f) s = expCost impl ε oa s +
      ∑' p, Pr{let y ← (simulateQ impl oa).run s}[y = p] * expCost impl ε (f p.1) p.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [pure_bind, expCost_pure, zero_add, simulateQ_pure, StateT.run_pure]
    rw [tsum_eq_single (a, s) fun p hp ↦ by simp [Ne.symm hp]]
    simp
  | query_bind t k ih =>
    rw [bind_assoc, expCost_query_bind, expCost_query_bind, run_query_bind]
    simp_rw [ih, mul_add, ENNReal.tsum_add, add_assoc]
    congr 1
    rw [tsum_prEvent_bind_mul]

end Cost

section Average

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α : Type} {Θ Λ : Type} [DecidableEq Λ]

/-- **The costs, averaged over a secret.** `impl θ`'s steps depend on `θ ∈ H` only through their leak, the
reachable sets are kept by refining by a step's leak, and on a reachable set the costs average to at most
`w t · β`. Then a computation of total weight `Q` has expected costs averaging to at most `Q · β`. -/
theorem avg_expCost (impl : Θ → QueryImpl spec (StateT σ ProbComp)) (ε : Θ → ι → σ → ℝ≥0∞)
    (μ : Θ → ℝ≥0∞) (leak : Θ → ι → σ → Λ) (Reach : Finset Θ → σ → Prop) (w : ι → ℕ) (β : ℝ≥0∞)
    (hdep : ∀ H s, Reach H s → ∀ t, ∀ θ ∈ H, ∀ θ' ∈ H, leak θ t s = leak θ' t s →
      (impl θ t).run s = (impl θ' t).run s)
    (hreach : ∀ H s, Reach H s → ∀ t, ∀ θ ∈ H, ∀ p ∈ support ((impl θ t).run s),
      Reach (H.filter fun θ' ↦ leak θ' t s = leak θ t s) p.2)
    (hε : ∀ H s, Reach H s → ∀ t, ∑ θ ∈ H, μ θ * ε θ t s ≤ w t * β * ∑ θ ∈ H, μ θ)
    (oa : OracleComp spec α) (Q : ℕ) (hQ : QueryCostAtMost oa w Q) (H : Finset Θ) (s : σ)
    (hR : Reach H s) :
    ∑ θ ∈ H, μ θ * expCost (impl θ) (ε θ) oa s ≤ Q * β * ∑ θ ∈ H, μ θ := by
  classical
  induction oa using OracleComp.inductionOn generalizing Q H s with
  | pure a => simp
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at hQ
    obtain ⟨hwt, hk⟩ := hQ
    simp_rw [expCost_query_bind, mul_add, Finset.sum_add_distrib]
    -- the continuations, fibre by fibre of the leak
    have hfib : ∀ l ∈ H.image (leak · t s),
        ∑ θ ∈ H with leak θ t s = l, μ θ *
            ∑' p, Pr{let y ← (impl θ t).run s}[y = p] * expCost (impl θ) (ε θ) (k p.1) p.2 ≤
          (Q - w t : ℕ) * β * ∑ θ ∈ H with leak θ t s = l, μ θ := by
      intro l hl
      obtain ⟨θ₀, hθ₀, rfl⟩ := Finset.mem_image.1 hl
      have hsame : ∀ θ ∈ H.filter (leak · t s = leak θ₀ t s), (impl θ t).run s = (impl θ₀ t).run s :=
        fun θ hθ ↦ hdep H s hR t θ (Finset.mem_filter.1 hθ).1 θ₀ hθ₀ (Finset.mem_filter.1 hθ).2
      calc ∑ θ ∈ H with leak θ t s = leak θ₀ t s, μ θ *
              ∑' p, Pr{let y ← (impl θ t).run s}[y = p] * expCost (impl θ) (ε θ) (k p.1) p.2
          = ∑' p, Pr{let y ← (impl θ₀ t).run s}[y = p] *
              ∑ θ ∈ H with leak θ t s = leak θ₀ t s, μ θ * expCost (impl θ) (ε θ) (k p.1) p.2 := by
            rw [Finset.sum_congr rfl fun θ hθ ↦ by rw [hsame θ hθ, ← ENNReal.tsum_mul_left],
              ← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
            refine tsum_congr fun p ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun θ _ ↦ by ring
        _ ≤ ∑' p, Pr{let y ← (impl θ₀ t).run s}[y = p] *
              ((Q - w t : ℕ) * β * ∑ θ ∈ H with leak θ t s = leak θ₀ t s, μ θ) := by
            refine ENNReal.tsum_le_tsum fun p ↦ ?_
            by_cases hp : p ∈ support ((impl θ₀ t).run s)
            · gcongr
              exact ih p.1 (Q - w t) (hk p.1) _ p.2 (hreach H s hR t θ₀ hθ₀ p hp)
            · rw [(prEvent_eq_zero_iff _ _).2 fun z hz (h : z = p) ↦ hp (h ▸ hz), zero_mul, zero_mul]
        _ ≤ (Q - w t : ℕ) * β * ∑ θ ∈ H with leak θ t s = leak θ₀ t s, μ θ := by
            rw [ENNReal.tsum_mul_right]
            exact mul_le_of_le_one_left' (tsum_prEvent_eq_one _).le
    calc ∑ θ ∈ H, μ θ * ε θ t s + ∑ θ ∈ H, μ θ *
            ∑' p, Pr{let y ← (impl θ t).run s}[y = p] * expCost (impl θ) (ε θ) (k p.1) p.2
        ≤ w t * β * ∑ θ ∈ H, μ θ + (Q - w t : ℕ) * β * ∑ θ ∈ H, μ θ := by
          gcongr
          · exact hε H s hR t
          · rw [← Finset.sum_fiberwise_of_maps_to (fun θ hθ ↦ Finset.mem_image_of_mem (leak · t s) hθ),
              ← Finset.sum_fiberwise_of_maps_to (g := (leak · t s)) (t := H.image (leak · t s))
                (fun θ hθ ↦ Finset.mem_image_of_mem (leak · t s) hθ) μ, Finset.mul_sum]
            exact Finset.sum_le_sum hfib
      _ = Q * β * ∑ θ ∈ H, μ θ := by
          rw [← add_mul, ← add_mul]
          congr 2
          exact_mod_cast Nat.add_sub_cancel' hwt

end Average

end MerkleHide
