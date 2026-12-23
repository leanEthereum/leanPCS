-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-H; `docs/ZK_PLAIN_WHIR.md` §3, "(V5)").
import MerkleHide.Bound

/-!
# The ideal game against the hybrid

**`ideal_close_hyb`**: for a game making at most `Q` calls of `π`, `π⁻¹` (the honest opening's and the
distinguisher's together), the ideal experiment is within `Q · β` of the hybrid, `β = βin + βout`,
`βin = N (p + L/|S|)`, `βout = N (L/|S| + 1/F)`: `close_simulateQ` with `step_close`, the costs averaged by
`avg_expCost` over the secret and the answers, on the reachable sets `hybReach`.
-/

open OracleComp OracleSpec Common
open scoped ENNReal

namespace MerkleHide

open PcsQuotient.EndToEnd (CloseF)

variable {S Ω DS DQ DA Row Dg : Type} {N L : ℕ}

/-- **The cost that counts the calls of `π` and `π⁻¹`**, coins and data free. -/
def permCost : (GSpec S DQ DA).Domain → ℕ
  | .inl (.inr _) => 1
  | _ => 0

/-- **The hybrid's bound per call of `π`, `π⁻¹`.** -/
noncomputable def hybBeta (S : Type) [Fintype S] (N L : ℕ) (p : ℝ≥0∞) (F : ℕ) : ℝ≥0∞ :=
  N * (p + L * (Fintype.card S : ℝ≥0∞)⁻¹) + N * (L * (Fintype.card S : ℝ≥0∞)⁻¹ + (F : ℝ≥0∞)⁻¹)

open Classical in
/-- An expected indicator, summed with weights, bounded pointwise. -/
theorem sum_mul_prEvent_le {Θ : Type} (H : Finset Θ) (μ : Θ → ℝ≥0∞) (P₀ : ProbComp S) (P : Θ → S → Prop)
    (b : ℝ≥0∞) (h : ∀ z, ∑ θ ∈ H with P θ z, μ θ ≤ b * ∑ θ ∈ H, μ θ) :
    ∑ θ ∈ H, μ θ * Pr{let z ← P₀}[P θ z] ≤ b * ∑ θ ∈ H, μ θ := by
  rw [Finset.sum_congr rfl fun θ _ ↦ by rw [prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left],
    ← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
  calc ∑' z, ∑ θ ∈ H, μ θ * (if P θ z then Pr{let y ← P₀}[y = z] else 0)
      = ∑' z, Pr{let y ← P₀}[y = z] * ∑ θ ∈ H with P θ z, μ θ := by
        refine tsum_congr fun z ↦ ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun θ _ ↦ by split_ifs <;> simp [mul_comm]
    _ ≤ ∑' z, Pr{let y ← P₀}[y = z] * (b * ∑ θ ∈ H, μ θ) :=
        ENNReal.tsum_le_tsum fun z ↦ by gcongr; exact h z
    _ ≤ b * ∑ θ ∈ H, μ θ := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' (tsum_prEvent_eq_one _).le

variable [DecidableEq S] [Fintype S] [SampleableType S] [DecidableEq Dg] [DecidableEq DA] [DecidableEq DS]
  (X : Setup S Ω DS DQ DA Row Dg N L) (E₀ : PermutationEdges S) {μΩ : Ω → ℝ≥0∞} {p : ℝ≥0∞}
  (HF : HistFamily X μΩ p)

open Classical in
/-- **A step of the hybrid costs on average at most `β`** per call of `π`, `π⁻¹`, on a reachable set. -/
theorem avg_hybCost (hnext : ∀ k r, Function.Injective fun y ↦ X.chain.next k y r) (F : ℕ) (hF : 0 < F)
    (hfib : ∀ d, (Finset.univ.filter fun y ↦ X.chain.out y = d).card = F) (w : ℝ≥0∞)
    (H : Finset (Ω × Ys N L S)) (s : PermutationEdges S × DS) (hR : hybReach X HF H s)
    (t : (GSpec S DQ DA).Domain) :
    ∑ θ ∈ H, μΩ θ.1 * w * hybCost X E₀ θ.1 θ.2 t s ≤
      permCost t * hybBeta S N L p F * ∑ θ ∈ H, μΩ θ.1 * w := by
  have : Nonempty S := SampleableType.nonempty S
  obtain ⟨HΩ, dg, yr, hH, rfl⟩ := hR
  change ∑ θ ∈ HΩ ×ˢ ysSet X.chain dg (X.data.revealed s.2) yr, _ ≤
    _ * ∑ θ ∈ HΩ ×ˢ ysSet X.chain dg (X.data.revealed s.2) yr, _
  -- the revealed chains are the same for every secret and answers of the set
  have hchains : ∀ θ ∈ HΩ ×ˢ ysSet X.chain dg (X.data.revealed s.2) yr, ∀ ω₀ ∈ HΩ,
      X.chain.chains (X.row θ.1) θ.2 (X.data.revealed s.2) = X.chain.chains (X.row ω₀) yr (X.data.revealed s.2) := by
    intro θ hθ ω₀ hω₀
    rw [Finset.mem_product] at hθ
    have hθ2 := hθ.2
    simp only [ysSet, Finset.mem_filter, Finset.mem_univ, true_and] at hθ2
    exact Chain.chains_congr _ _ _ _ _ _ fun i hi ↦ ⟨HF.rows HΩ s.2 hH i hi θ.1 hθ.1 ω₀ hω₀, hθ2.2 i hi⟩
  rcases HΩ.eq_empty_or_nonempty with hE | ⟨ω₀, hω₀⟩
  · subst hE
    simp only [Finset.empty_product, Finset.sum_empty, mul_zero, le_refl]
  rcases t with (n | q) | d
  · have h0 : ∀ θ : Ω × Ys N L S, hybCost X E₀ θ.1 θ.2 (.inl (.inl n)) s = 0 := fun _ ↦ rfl
    simp only [h0, mul_zero, Finset.sum_const_zero, zero_le]
  · have hb : ∀ (A B : (Ω × Ys N L S) → ℝ≥0∞) (bA bB : ℝ≥0∞),
        ∑ θ ∈ HΩ ×ˢ ysSet X.chain dg (X.data.revealed s.2) yr, μΩ θ.1 * w * A θ ≤ bA * ∑ θ ∈ HΩ ×ˢ ysSet X.chain dg (X.data.revealed s.2) yr, μΩ θ.1 * w →
        ∑ θ ∈ HΩ ×ˢ ysSet X.chain dg (X.data.revealed s.2) yr, μΩ θ.1 * w * B θ ≤ bB * ∑ θ ∈ HΩ ×ˢ ysSet X.chain dg (X.data.revealed s.2) yr, μΩ θ.1 * w →
        ∑ θ ∈ HΩ ×ˢ ysSet X.chain dg (X.data.revealed s.2) yr, μΩ θ.1 * w * (A θ + B θ) ≤
          (bA + bB) * ∑ θ ∈ HΩ ×ˢ ysSet X.chain dg (X.data.revealed s.2) yr, μΩ θ.1 * w := by
      intro A B bA bB hA hB
      simp_rw [mul_add, Finset.sum_add_distrib, add_mul]
      exact add_le_add hA hB
    have hβ : permCost (S := S) (DQ := DQ) (DA := DA) (.inl (.inr q)) * hybBeta S N L p F =
        N * (p + L * (Fintype.card S : ℝ≥0∞)⁻¹) + N * (L * (Fintype.card S : ℝ≥0∞)⁻¹ + (F : ℝ≥0∞)⁻¹) := by
      simp [permCost, hybBeta]
    rcases q with x | y
    · have e : ∀ θ : Ω × Ys N L S, hybCost X E₀ θ.1 θ.2 (.inl (.inr (.forward x))) s =
          (if hidIn X.chain (X.row θ.1) θ.2 (X.data.revealed s.2) x then 1 else 0) +
            Pr{let z ← uniformAvoiding ((s.1 ++ (X.chain.chains (X.row θ.1) θ.2 (X.data.revealed s.2) ++ E₀)).map Prod.snd)}[
              hidOut θ.2 (X.data.revealed s.2) z] := fun _ ↦ rfl
      simp only [e]
      rw [hβ]
      refine hb (fun θ ↦ if hidIn X.chain (X.row θ.1) θ.2 (X.data.revealed s.2) x then 1 else 0)
        (fun θ ↦ Pr{let z ← uniformAvoiding ((s.1 ++ (X.chain.chains (X.row θ.1) θ.2 (X.data.revealed s.2) ++ E₀)).map Prod.snd)}[
              hidOut θ.2 (X.data.revealed s.2) z]) _ _ ?_ ?_
      · simp only [mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        exact sum_hidIn_le X HF hnext F hF hfib w HΩ s.2 hH dg yr x
      · have hcongr : ∑ θ ∈ HΩ ×ˢ ysSet X.chain dg (X.data.revealed s.2) yr, μΩ θ.1 * w *
              Pr{let z ← uniformAvoiding ((s.1 ++ (X.chain.chains (X.row θ.1) θ.2 (X.data.revealed s.2) ++ E₀)).map Prod.snd)}[
                hidOut θ.2 (X.data.revealed s.2) z] =
            ∑ θ ∈ HΩ ×ˢ ysSet X.chain dg (X.data.revealed s.2) yr, μΩ θ.1 * w *
              Pr{let z ← uniformAvoiding ((s.1 ++ (X.chain.chains (X.row ω₀) yr (X.data.revealed s.2) ++ E₀)).map Prod.snd)}[
                hidOut θ.2 (X.data.revealed s.2) z] :=
          Finset.sum_congr rfl fun θ hθ ↦ by rw [hchains θ hθ ω₀ hω₀]
        rw [hcongr]
        exact sum_mul_prEvent_le (HΩ ×ˢ ysSet X.chain dg (X.data.revealed s.2) yr) (fun θ ↦ μΩ θ.1 * w)
          (uniformAvoiding ((s.1 ++ (X.chain.chains (X.row ω₀) yr (X.data.revealed s.2) ++ E₀)).map Prod.snd))
          (fun θ z ↦ hidOut θ.2 (X.data.revealed s.2) z) _ fun z ↦ sum_hidOut_le X.chain F hF hfib μΩ w HΩ dg (X.data.revealed s.2) yr z
    · have e : ∀ θ : Ω × Ys N L S, hybCost X E₀ θ.1 θ.2 (.inl (.inr (.inverse y))) s =
          (if hidOut θ.2 (X.data.revealed s.2) y then 1 else 0) +
            Pr{let z ← uniformAvoiding ((s.1 ++ (X.chain.chains (X.row θ.1) θ.2 (X.data.revealed s.2) ++ E₀)).map Prod.fst)}[
              hidIn X.chain (X.row θ.1) θ.2 (X.data.revealed s.2) z] := fun _ ↦ rfl
      simp only [e]
      rw [hβ, add_comm (N * (p + _))]
      refine hb (fun θ ↦ if hidOut θ.2 (X.data.revealed s.2) y then 1 else 0)
        (fun θ ↦ Pr{let z ← uniformAvoiding ((s.1 ++ (X.chain.chains (X.row θ.1) θ.2 (X.data.revealed s.2) ++ E₀)).map Prod.fst)}[
              hidIn X.chain (X.row θ.1) θ.2 (X.data.revealed s.2) z]) _ _ ?_ ?_
      · simp only [mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        exact sum_hidOut_le X.chain F hF hfib μΩ w HΩ dg (X.data.revealed s.2) yr y
      · have hcongr : ∑ θ ∈ HΩ ×ˢ ysSet X.chain dg (X.data.revealed s.2) yr, μΩ θ.1 * w *
              Pr{let z ← uniformAvoiding ((s.1 ++ (X.chain.chains (X.row θ.1) θ.2 (X.data.revealed s.2) ++ E₀)).map Prod.fst)}[
                hidIn X.chain (X.row θ.1) θ.2 (X.data.revealed s.2) z] =
            ∑ θ ∈ HΩ ×ˢ ysSet X.chain dg (X.data.revealed s.2) yr, μΩ θ.1 * w *
              Pr{let z ← uniformAvoiding ((s.1 ++ (X.chain.chains (X.row ω₀) yr (X.data.revealed s.2) ++ E₀)).map Prod.fst)}[
                hidIn X.chain (X.row θ.1) θ.2 (X.data.revealed s.2) z] :=
          Finset.sum_congr rfl fun θ hθ ↦ by rw [hchains θ hθ ω₀ hω₀]
        rw [hcongr]
        exact sum_mul_prEvent_le (HΩ ×ˢ ysSet X.chain dg (X.data.revealed s.2) yr) (fun θ ↦ μΩ θ.1 * w)
          (uniformAvoiding ((s.1 ++ (X.chain.chains (X.row ω₀) yr (X.data.revealed s.2) ++ E₀)).map Prod.fst))
          (fun θ z ↦ hidIn X.chain (X.row θ.1) θ.2 (X.data.revealed s.2) z) _ fun z ↦ sum_hidIn_le X HF hnext F hF hfib w HΩ s.2 hH dg yr z
  · have h0 : ∀ θ : Ω × Ys N L S, hybCost X E₀ θ.1 θ.2 (.inr d) s = 0 := fun _ ↦ rfl
    simp only [h0, mul_zero, Finset.sum_const_zero, zero_le]

end MerkleHide
