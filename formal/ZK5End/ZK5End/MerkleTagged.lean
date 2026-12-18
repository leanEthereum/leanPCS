-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `FlagStep`): WP-H's real-to-hybrid step (`formal/MerkleHide`: `real_close_ideal`,
-- `ideal_close_hyb`) with the secret kept in the output, so that the observation may read it.
import MerkleHide

/-!
# Level 0's Merkle hybrid, the secret kept in the output

WP-H's `real_close_hyb` compares the real and hybrid experiments on observations of the game's output. Its proof
is secret by secret (`CloseF.bind_left` over `samp`), the costs averaged over the secret only at the end, so the
same bound holds for the experiments that **return the secret with the output** (`realExpW`, `hybExpW`): an
observation may then read the secret, e.g. whether a claim the game chose after the commitment is the table's.

**`real_close_hybW`**: `CloseF (realExpW …) (hybExpW …) (E_ω[leafErr] + Q · β)`, under the hypotheses of
`real_close_hyb`.
-/

open OracleComp OracleSpec Common
open scoped ENNReal

namespace V5z.MerkleTagged

open MerkleHide
open PcsQuotient.EndToEnd (CloseF)

variable {S Ω DS DQ DA Row Dg : Type} {N L : ℕ}

section Games

variable [DecidableEq S] [Fintype S] [SampleableType S]
variable (X : Setup S Ω DS DQ DA Row Dg N L) {α : Type}
  (G : (Fin N → Dg) → OracleComp (GSpec S DQ DA) α) (E₀ : PermutationEdges S) (d₀ : DS)

/-- **The real experiment, the secret returned**: the secret drawn, the real game, the pair. -/
noncomputable def realExpW [Inhabited Dg] (samp : ProbComp Ω) : ProbComp (Ω × α) := do
  let ω ← samp
  (fun a ↦ (ω, a)) <$> realRun X G E₀ d₀ ω

/-- **The ideal experiment, the secret returned.** -/
noncomputable def idealExpW (samp : ProbComp Ω) : ProbComp (Ω × α) := do
  let ω ← samp
  let ys ← $ᵗ (Ys N L S)
  (fun a ↦ (ω, a)) <$> idealRun X G E₀ d₀ ω ys

/-- **The hybrid experiment, the secret returned.** -/
noncomputable def hybExpW (samp : ProbComp Ω) : ProbComp (Ω × α) := do
  let ω ← samp
  let ys ← $ᵗ (Ys N L S)
  (fun a ↦ (ω, a)) <$> hybRun X G E₀ d₀ ω ys

/-- **The real experiment, the secret and the data oracle's final state returned.** -/
noncomputable def realExpWS [Inhabited Dg] (samp : ProbComp Ω) : ProbComp (Ω × α × DS) := do
  let ω ← samp
  (fun p ↦ (ω, p.1, p.2.2)) <$>
    (simulateQ (worldImpl X.data ω fun _ ↦ []) (leaves X.chain (X.row ω) >>= G)).run (E₀, d₀)

/-- **The ideal experiment, the secret and the data oracle's final state returned.** -/
noncomputable def idealExpWS (samp : ProbComp Ω) : ProbComp (Ω × α × DS) := do
  let ω ← samp
  let ys ← $ᵗ (Ys N L S)
  (fun p ↦ (ω, p.1, p.2.2)) <$> (simulateQ (idealImpl X E₀ ω ys) (G (X.chain.digests ys))).run ([], d₀)

/-- **The hybrid experiment, the secret and the data oracle's final state returned** (e.g. a flag the oracle
records). -/
noncomputable def hybExpWS (samp : ProbComp Ω) : ProbComp (Ω × α × DS) := do
  let ω ← samp
  let ys ← $ᵗ (Ys N L S)
  (fun p ↦ (ω, p.1, p.2.2)) <$> (simulateQ (hybImpl X E₀ ω ys) (G (X.chain.digests ys))).run ([], d₀)

end Games

variable [DecidableEq S] [Fintype S] [SampleableType S] [DecidableEq Dg] [DecidableEq DA] [DecidableEq DS]

/-- **The real experiment is close to the ideal one**, the secret returned. -/
theorem real_close_idealW [Inhabited Dg] (X : Setup S Ω DS DQ DA Row Dg N L)
    (hnext : ∀ k r, Function.Injective fun y ↦ X.chain.next k y r) {α : Type}
    (G : (Fin N → Dg) → OracleComp (GSpec S DQ DA) α) (E₀ : PermutationEdges S) (d₀ : DS)
    (samp : ProbComp Ω) :
    CloseF (realExpW X G E₀ d₀ samp) (idealExpW X G E₀ d₀ samp)
      (∑' ω, Pr{let w ← samp}[w = ω] * leafErr X.chain (X.row ω) E₀) := by
  refine CloseF.bind_left samp _ fun ω ↦ ?_
  have h1 : realRun X G E₀ d₀ ω =
      (simulateQ (worldImpl X.data ω fun _ ↦ []) (leaves X.chain (X.row ω))).run (E₀, d₀) >>=
        fun p ↦ (simulateQ (worldImpl X.data ω fun _ ↦ []) (G p.1)).run' p.2 := by
    simp only [realRun, StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind]
  have h2 : (($ᵗ (Ys N L S) : ProbComp (Ys N L S)) >>= fun ys ↦
        (fun a ↦ (ω, a)) <$> idealRun X G E₀ d₀ ω ys) =
      (fun a ↦ (ω, a)) <$> ((($ᵗ (Ys N L S) : ProbComp (Ys N L S)) >>= fun ys ↦
          pure (X.chain.digests ys, (X.chain.chains (X.row ω) ys Finset.univ ++ E₀, d₀))) >>=
        fun p ↦ (simulateQ (worldImpl X.data ω fun _ ↦ []) (G p.1)).run' p.2) := by
    simp only [bind_assoc, pure_bind, map_bind]
    refine bind_congr fun ys ↦ ?_
    rw [idealRun, MerkleHide.idealImpl, run'_worldImpl_proj]
    rfl
  rw [h1, h2]
  exact CloseF.map (CloseF.bind_right (leaves_close X.chain hnext (X.row ω) X.data ω E₀ d₀) _) _

set_option maxHeartbeats 1000000 in
/-- **The ideal experiment is within `Q · β` of the hybrid**, the secret returned. -/
theorem ideal_close_hybW [Fintype Ω] [Fintype Dg] (X : Setup S Ω DS DQ DA Row Dg N L) (E₀ : PermutationEdges S)
    (d₀ : DS) (samp : ProbComp Ω) {p : ℝ≥0∞} (HF : HistFamily X (fun ω ↦ Pr{let w ← samp}[w = ω]) p)
    (hH0 : HF.Hist Finset.univ d₀) (hrev0 : X.data.revealed d₀ = ∅)
    (hnext : ∀ k r, Function.Injective fun y ↦ X.chain.next k y r) (F : ℕ) (hF : 0 < F)
    (hfib : ∀ d, (Finset.univ.filter fun y ↦ X.chain.out y = d).card = F) {α : Type}
    (G : (Fin N → Dg) → OracleComp (GSpec S DQ DA) α) (Q : ℕ)
    (hQ : ∀ dg, QueryCostAtMost (G dg) (permCost (S := S) (DQ := DQ) (DA := DA)) Q) :
    CloseF (idealExpW X G E₀ d₀ samp) (hybExpW X G E₀ d₀ samp) (Q * hybBeta S N L p F) := by
  classical
  have hS : Nonempty S := SampleableType.nonempty S
  set c : ℝ≥0∞ := (Fintype.card (Ys N L S) : ℝ≥0∞)⁻¹ with hc
  let μΩ : Ω → ℝ≥0∞ := fun ω ↦ Pr{let w ← samp}[w = ω]
  let cost : Ω × Ys N L S → ℝ≥0∞ := fun θ ↦
    expCost (hybImpl X E₀ θ.1 θ.2) (hybCost X E₀ θ.1 θ.2) (G (X.chain.digests θ.2)) ([], d₀)
  have h1 : CloseF (idealExpW X G E₀ d₀ samp) (hybExpW X G E₀ d₀ samp)
      (∑' ω, μΩ ω * ∑' ys, Pr{let y ← ($ᵗ (Ys N L S) : ProbComp (Ys N L S))}[y = ys] * cost (ω, ys)) := by
    refine CloseF.bind_left samp _ fun ω ↦ CloseF.bind_left _ _ fun ys ↦ ?_
    simp only [idealRun, hybRun, StateT.run'_eq, Functor.map_map]
    exact CloseF.map (close_simulateQ _ _ _ (step_close X E₀ ω ys) _ _) _
  refine h1.mono ?_
  have hP : ∀ ys : Ys N L S, Pr{let y ← ($ᵗ (Ys N L S) : ProbComp (Ys N L S))}[y = ys] = c := fun ys ↦
    SampleableType.prEvent_uniformSample_eq_singleton ys
  simp_rw [hP, tsum_fintype]
  have hsum : ∑ ω, μΩ ω * ∑ ys, c * cost (ω, ys) = ∑ θ : Ω × Ys N L S, μΩ θ.1 * c * cost θ := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ys _ ↦ by ring
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun θ : Ω × Ys N L S ↦ X.chain.digests θ.2) fun _ _ ↦ Finset.mem_univ _]
  let yr : Ys N L S := fun _ _ ↦ Classical.arbitrary S
  have hfibre : ∀ dg : Fin N → Dg, (Finset.univ.filter fun θ : Ω × Ys N L S ↦ X.chain.digests θ.2 = dg) =
      Finset.univ ×ˢ ysSet X.chain dg (X.data.revealed (([] : PermutationEdges S), d₀).2) yr := by
    intro dg
    ext θ
    simp [ysSet, hrev0]
  have hbound : ∀ dg : Fin N → Dg,
      ∑ θ ∈ Finset.univ.filter (fun θ : Ω × Ys N L S ↦ X.chain.digests θ.2 = dg), μΩ θ.1 * c * cost θ ≤
        Q * hybBeta S N L p F *
          ∑ θ ∈ Finset.univ.filter (fun θ : Ω × Ys N L S ↦ X.chain.digests θ.2 = dg), μΩ θ.1 * c := by
    intro dg
    have hcost : ∀ θ ∈ Finset.univ.filter (fun θ : Ω × Ys N L S ↦ X.chain.digests θ.2 = dg),
        μΩ θ.1 * c * cost θ =
          μΩ θ.1 * c * expCost (hybImpl X E₀ θ.1 θ.2) (hybCost X E₀ θ.1 θ.2) (G dg) ([], d₀) := by
      intro θ hθ
      rw [Finset.mem_filter] at hθ
      simp only [cost, hθ.2]
    rw [Finset.sum_congr rfl hcost, hfibre dg]
    have hR : hybReach X HF (Finset.univ ×ˢ ysSet X.chain dg (X.data.revealed (([] : PermutationEdges S), d₀).2) yr)
        (([] : PermutationEdges S), d₀) := ⟨Finset.univ, dg, yr, hH0, rfl⟩
    exact avg_expCost (Λ := HLeak S DS DA N L) (σ := PermutationEdges S × DS)
      (fun θ : Ω × Ys N L S ↦ hybImpl X E₀ θ.1 θ.2) (fun θ ↦ hybCost X E₀ θ.1 θ.2) (fun θ ↦ μΩ θ.1 * c)
      (hybLeak X) (hybReach X HF) (permCost (S := S) (DQ := DQ) (DA := DA)) (hybBeta S N L p F)
      (fun H s hR t θ hθ θ' hθ' hl ↦ hyb_dep X E₀ HF H s hR t θ hθ θ' hθ' hl)
      (fun H s hR t θ hθ q hq ↦ hyb_reach X E₀ HF H s hR t θ hθ q hq)
      (fun H s hR t ↦ avg_hybCost X E₀ HF hnext F hF hfib c H s hR t)
      (G dg) Q (hQ dg) _ _ hR
  calc ∑ dg : Fin N → Dg, ∑ θ ∈ Finset.univ.filter (fun θ : Ω × Ys N L S ↦ X.chain.digests θ.2 = dg),
        μΩ θ.1 * c * cost θ
      ≤ ∑ dg : Fin N → Dg, Q * hybBeta S N L p F *
          ∑ θ ∈ Finset.univ.filter (fun θ : Ω × Ys N L S ↦ X.chain.digests θ.2 = dg), μΩ θ.1 * c :=
        Finset.sum_le_sum fun dg _ ↦ hbound dg
    _ = Q * hybBeta S N L p F * ∑ θ : Ω × Ys N L S, μΩ θ.1 * c := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to fun _ _ ↦ Finset.mem_univ _]
    _ ≤ Q * hybBeta S N L p F * 1 := by
        gcongr
        rw [← Finset.univ_product_univ, Finset.sum_product]
        calc ∑ ω, ∑ ys : Ys N L S, μΩ (ω, ys).1 * c = ∑ ω, μΩ ω * (Fintype.card (Ys N L S) * c) := by
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              dsimp only
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
          _ = ∑ ω, μΩ ω := by
              rw [hc, ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
                (ENNReal.natCast_ne_top _)]
              simp
          _ ≤ 1 := by
              rw [← tsum_fintype (L := SummationFilter.unconditional Ω)]
              exact (tsum_prEvent_eq_one samp).le
    _ = Q * hybBeta S N L p F := mul_one _


/-- **The real experiment is close to the ideal one**, the secret and the final data state returned. -/
theorem real_close_idealWS [Inhabited Dg] (X : Setup S Ω DS DQ DA Row Dg N L)
    (hnext : ∀ k r, Function.Injective fun y ↦ X.chain.next k y r) {α : Type}
    (G : (Fin N → Dg) → OracleComp (GSpec S DQ DA) α) (E₀ : PermutationEdges S) (d₀ : DS)
    (samp : ProbComp Ω) :
    CloseF (realExpWS X G E₀ d₀ samp) (idealExpWS X G E₀ d₀ samp)
      (∑' ω, Pr{let w ← samp}[w = ω] * leafErr X.chain (X.row ω) E₀) := by
  refine CloseF.bind_left samp _ fun ω ↦ ?_
  have h1 : (simulateQ (worldImpl X.data ω fun _ ↦ []) (leaves X.chain (X.row ω) >>= G)).run (E₀, d₀) =
      (simulateQ (worldImpl X.data ω fun _ ↦ []) (leaves X.chain (X.row ω))).run (E₀, d₀) >>=
        fun p ↦ (simulateQ (worldImpl X.data ω fun _ ↦ []) (G p.1)).run p.2 := by
    simp only [simulateQ_bind, StateT.run_bind]
  have h2 : (($ᵗ (Ys N L S) : ProbComp (Ys N L S)) >>= fun ys ↦
        (fun p ↦ (ω, p.1, p.2.2)) <$> (simulateQ (MerkleHide.idealImpl X E₀ ω ys) (G (X.chain.digests ys))).run
          ([], d₀)) =
      (fun p ↦ (ω, p.1, p.2.2)) <$> ((($ᵗ (Ys N L S) : ProbComp (Ys N L S)) >>= fun ys ↦
          pure (X.chain.digests ys, (X.chain.chains (X.row ω) ys Finset.univ ++ E₀, d₀))) >>=
        fun p ↦ (simulateQ (worldImpl X.data ω fun _ ↦ []) (G p.1)).run p.2) := by
    simp only [bind_assoc, pure_bind, map_bind]
    refine bind_congr fun ys ↦ ?_
    have hp := run_worldImpl_proj X.data ω (X.chain.chains (X.row ω) ys Finset.univ ++ E₀) []
      (G (X.chain.digests ys)) d₀
    rw [List.nil_append] at hp
    rw [MerkleHide.idealImpl, ← hp, Functor.map_map]
  rw [h1, h2]
  exact CloseF.map (CloseF.bind_right (leaves_close X.chain hnext (X.row ω) X.data ω E₀ d₀) _) _

set_option maxHeartbeats 1000000 in
/-- **The ideal experiment is within `Q · β` of the hybrid**, the secret and the final data state returned. -/
theorem ideal_close_hybWS [Fintype Ω] [Fintype Dg] (X : Setup S Ω DS DQ DA Row Dg N L) (E₀ : PermutationEdges S)
    (d₀ : DS) (samp : ProbComp Ω) {p : ℝ≥0∞} (HF : HistFamily X (fun ω ↦ Pr{let w ← samp}[w = ω]) p)
    (hH0 : HF.Hist Finset.univ d₀) (hrev0 : X.data.revealed d₀ = ∅)
    (hnext : ∀ k r, Function.Injective fun y ↦ X.chain.next k y r) (F : ℕ) (hF : 0 < F)
    (hfib : ∀ d, (Finset.univ.filter fun y ↦ X.chain.out y = d).card = F) {α : Type}
    (G : (Fin N → Dg) → OracleComp (GSpec S DQ DA) α) (Q : ℕ)
    (hQ : ∀ dg, QueryCostAtMost (G dg) (permCost (S := S) (DQ := DQ) (DA := DA)) Q) :
    CloseF (idealExpWS X G E₀ d₀ samp) (hybExpWS X G E₀ d₀ samp) (Q * hybBeta S N L p F) := by
  classical
  have hS : Nonempty S := SampleableType.nonempty S
  set c : ℝ≥0∞ := (Fintype.card (Ys N L S) : ℝ≥0∞)⁻¹ with hc
  let μΩ : Ω → ℝ≥0∞ := fun ω ↦ Pr{let w ← samp}[w = ω]
  let cost : Ω × Ys N L S → ℝ≥0∞ := fun θ ↦
    expCost (hybImpl X E₀ θ.1 θ.2) (hybCost X E₀ θ.1 θ.2) (G (X.chain.digests θ.2)) ([], d₀)
  have h1 : CloseF (idealExpWS X G E₀ d₀ samp) (hybExpWS X G E₀ d₀ samp)
      (∑' ω, μΩ ω * ∑' ys, Pr{let y ← ($ᵗ (Ys N L S) : ProbComp (Ys N L S))}[y = ys] * cost (ω, ys)) := by
    refine CloseF.bind_left samp _ fun ω ↦ CloseF.bind_left _ _ fun ys ↦ ?_
    exact CloseF.map (close_simulateQ _ _ _ (step_close X E₀ ω ys) _ _) _
  refine h1.mono ?_
  have hP : ∀ ys : Ys N L S, Pr{let y ← ($ᵗ (Ys N L S) : ProbComp (Ys N L S))}[y = ys] = c := fun ys ↦
    SampleableType.prEvent_uniformSample_eq_singleton ys
  simp_rw [hP, tsum_fintype]
  have hsum : ∑ ω, μΩ ω * ∑ ys, c * cost (ω, ys) = ∑ θ : Ω × Ys N L S, μΩ θ.1 * c * cost θ := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ys _ ↦ by ring
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun θ : Ω × Ys N L S ↦ X.chain.digests θ.2) fun _ _ ↦ Finset.mem_univ _]
  let yr : Ys N L S := fun _ _ ↦ Classical.arbitrary S
  have hfibre : ∀ dg : Fin N → Dg, (Finset.univ.filter fun θ : Ω × Ys N L S ↦ X.chain.digests θ.2 = dg) =
      Finset.univ ×ˢ ysSet X.chain dg (X.data.revealed (([] : PermutationEdges S), d₀).2) yr := by
    intro dg
    ext θ
    simp [ysSet, hrev0]
  have hbound : ∀ dg : Fin N → Dg,
      ∑ θ ∈ Finset.univ.filter (fun θ : Ω × Ys N L S ↦ X.chain.digests θ.2 = dg), μΩ θ.1 * c * cost θ ≤
        Q * hybBeta S N L p F *
          ∑ θ ∈ Finset.univ.filter (fun θ : Ω × Ys N L S ↦ X.chain.digests θ.2 = dg), μΩ θ.1 * c := by
    intro dg
    have hcost : ∀ θ ∈ Finset.univ.filter (fun θ : Ω × Ys N L S ↦ X.chain.digests θ.2 = dg),
        μΩ θ.1 * c * cost θ =
          μΩ θ.1 * c * expCost (hybImpl X E₀ θ.1 θ.2) (hybCost X E₀ θ.1 θ.2) (G dg) ([], d₀) := by
      intro θ hθ
      rw [Finset.mem_filter] at hθ
      simp only [cost, hθ.2]
    rw [Finset.sum_congr rfl hcost, hfibre dg]
    have hR : hybReach X HF (Finset.univ ×ˢ ysSet X.chain dg (X.data.revealed (([] : PermutationEdges S), d₀).2) yr)
        (([] : PermutationEdges S), d₀) := ⟨Finset.univ, dg, yr, hH0, rfl⟩
    exact avg_expCost (Λ := HLeak S DS DA N L) (σ := PermutationEdges S × DS)
      (fun θ : Ω × Ys N L S ↦ hybImpl X E₀ θ.1 θ.2) (fun θ ↦ hybCost X E₀ θ.1 θ.2) (fun θ ↦ μΩ θ.1 * c)
      (hybLeak X) (hybReach X HF) (permCost (S := S) (DQ := DQ) (DA := DA)) (hybBeta S N L p F)
      (fun H s hR t θ hθ θ' hθ' hl ↦ hyb_dep X E₀ HF H s hR t θ hθ θ' hθ' hl)
      (fun H s hR t θ hθ q hq ↦ hyb_reach X E₀ HF H s hR t θ hθ q hq)
      (fun H s hR t ↦ avg_hybCost X E₀ HF hnext F hF hfib c H s hR t)
      (G dg) Q (hQ dg) _ _ hR
  calc ∑ dg : Fin N → Dg, ∑ θ ∈ Finset.univ.filter (fun θ : Ω × Ys N L S ↦ X.chain.digests θ.2 = dg),
        μΩ θ.1 * c * cost θ
      ≤ ∑ dg : Fin N → Dg, Q * hybBeta S N L p F *
          ∑ θ ∈ Finset.univ.filter (fun θ : Ω × Ys N L S ↦ X.chain.digests θ.2 = dg), μΩ θ.1 * c :=
        Finset.sum_le_sum fun dg _ ↦ hbound dg
    _ = Q * hybBeta S N L p F * ∑ θ : Ω × Ys N L S, μΩ θ.1 * c := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to fun _ _ ↦ Finset.mem_univ _]
    _ ≤ Q * hybBeta S N L p F * 1 := by
        gcongr
        rw [← Finset.univ_product_univ, Finset.sum_product]
        calc ∑ ω, ∑ ys : Ys N L S, μΩ (ω, ys).1 * c = ∑ ω, μΩ ω * (Fintype.card (Ys N L S) * c) := by
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              dsimp only
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
          _ = ∑ ω, μΩ ω := by
              rw [hc, ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
                (ENNReal.natCast_ne_top _)]
              simp
          _ ≤ 1 := by
              rw [← tsum_fintype (L := SummationFilter.unconditional Ω)]
              exact (tsum_prEvent_eq_one samp).le
    _ = Q * hybBeta S N L p F := mul_one _

/-- **Level 0's Merkle data, real against the hybrid, the secret returned**: within the leaves' collisions
averaged over the secret plus `Q · β`. -/
theorem real_close_hybW [Fintype Ω] [Fintype Dg] [Inhabited Dg] (X : Setup S Ω DS DQ DA Row Dg N L)
    (E₀ : PermutationEdges S) (d₀ : DS) (samp : ProbComp Ω) {p : ℝ≥0∞}
    (HF : HistFamily X (fun ω ↦ Pr{let w ← samp}[w = ω]) p)
    (hH0 : HF.Hist Finset.univ d₀) (hrev0 : X.data.revealed d₀ = ∅)
    (hnext : ∀ k r, Function.Injective fun y ↦ X.chain.next k y r) (F : ℕ) (hF : 0 < F)
    (hfib : ∀ d, (Finset.univ.filter fun y ↦ X.chain.out y = d).card = F) {α : Type}
    (G : (Fin N → Dg) → OracleComp (GSpec S DQ DA) α) (Q : ℕ)
    (hQ : ∀ dg, QueryCostAtMost (G dg) (permCost (S := S) (DQ := DQ) (DA := DA)) Q) :
    CloseF (realExpW X G E₀ d₀ samp) (hybExpW X G E₀ d₀ samp)
      ((∑' ω, Pr{let w ← samp}[w = ω] * leafErr X.chain (X.row ω) E₀) + Q * hybBeta S N L p F) :=
  (real_close_idealW X hnext G E₀ d₀ samp).trans
    (ideal_close_hybW X E₀ d₀ samp HF hH0 hrev0 hnext F hF hfib G Q hQ)

/-- **Level 0's Merkle data, real against the hybrid, the secret and the data oracle's final state returned**:
the observation may read the oracle's state (e.g. a recorded bad step). -/
theorem real_close_hybWS [Fintype Ω] [Fintype Dg] [Inhabited Dg] (X : Setup S Ω DS DQ DA Row Dg N L)
    (E₀ : PermutationEdges S) (d₀ : DS) (samp : ProbComp Ω) {p : ℝ≥0∞}
    (HF : HistFamily X (fun ω ↦ Pr{let w ← samp}[w = ω]) p)
    (hH0 : HF.Hist Finset.univ d₀) (hrev0 : X.data.revealed d₀ = ∅)
    (hnext : ∀ k r, Function.Injective fun y ↦ X.chain.next k y r) (F : ℕ) (hF : 0 < F)
    (hfib : ∀ d, (Finset.univ.filter fun y ↦ X.chain.out y = d).card = F) {α : Type}
    (G : (Fin N → Dg) → OracleComp (GSpec S DQ DA) α) (Q : ℕ)
    (hQ : ∀ dg, QueryCostAtMost (G dg) (permCost (S := S) (DQ := DQ) (DA := DA)) Q) :
    CloseF (realExpWS X G E₀ d₀ samp) (hybExpWS X G E₀ d₀ samp)
      ((∑' ω, Pr{let w ← samp}[w = ω] * leafErr X.chain (X.row ω) E₀) + Q * hybBeta S N L p F) :=
  (real_close_idealWS X hnext G E₀ d₀ samp).trans
    (ideal_close_hybWS X E₀ d₀ samp HF hH0 hrev0 hnext F hF hfib G Q hQ)

end V5z.MerkleTagged

/-- info: 'V5z.MerkleTagged.real_close_hybWS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.MerkleTagged.real_close_hybWS

/-- info: 'V5z.MerkleTagged.real_close_hybW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.MerkleTagged.real_close_hybW
