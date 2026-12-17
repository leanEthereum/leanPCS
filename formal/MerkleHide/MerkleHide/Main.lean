-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-H; `docs/ZK_PLAIN_WHIR.md` §3, "(V5), Merkle in the random-permutation
-- model").
import MerkleHide.IdealHyb
import MerkleHide.Leaves

/-!
# Level 0's Merkle data hides the unopened leaves (WP-H)

**`ideal_close_hyb`**: the ideal experiment is within `Q · β` of the hybrid.
**`real_close_hyb`**: the real experiment (the leaves hashed by the lazily sampled permutation, then any game `G` of
at most `Q` calls of `π`, `π⁻¹`) is within `E_ω[leafErr] + Q · β` of the hybrid (the leaf digests fresh uniform,
the opened leaves' chains answered on reveal, the unopened ones absent), in both directions
(`real_close_hyb_symm`); `β = N (p + L/|S|) + N (L/|S| + 1/F)`, `p` the unpredictability of an unrevealed
leaf's first input given the data oracle's history (`HistFamily`).

**Using it (WP-I, reconciliation with WP-G).** The game `G ds` is the honest opening after level 0's leaf digests
`ds` (the tree from the digests, `WhirView.treeOfLeaves`; root and paths depend on the digests only,
`root_treeOfLeaves`, `opening_treeOfLeaves`), then the distinguisher, with the table reached only through the data
oracle: its state the coins so far, its answers the view's next part at them (`V5zCore.view`) and the opened rows,
`revealed` the opened leaves. `Hist` are the affine sets of masks with a given partial view; `unpred` with
`p = 2^-1088` is `BlockFree` (`ZK_PLAIN_WHIR.md` §3: the first block uniform given the view), at good coins (at bad
coins the data oracle may answer independently of the mask, which costs the bad coins' share, `BadBound`). The
hybrid depends on the mask only through the data oracle's answers and the opened rows, so Lemma 2's coupling
(`Coupling`) gives equal hybrids for data with equal claims; `leafErr` is the first blocks' collisions, again
`2^-1088` a pair by `BlockFree`. Real runs of `openExp` are over `RandomPermutationOracles`: `KeccakLeaf.run_liftComp_worldImpl`
carries them to `worldImpl`, `keccak256With_fwd` identifies `leaves` with leanerVM's leaf hashing. No programming of
the permutation and no lazy-to-eager step is needed: the hybrid's permutation is the lazily sampled one with the
opened leaves' chains behind its edges.
-/

open OracleComp OracleSpec Common
open scoped ENNReal

namespace MerkleHide

open PcsQuotient.EndToEnd (CloseF)

/-- **Closeness is symmetric** (both runs are distributions). -/
theorem CloseF.symm {γ : Type} {A B : ProbComp γ} {ε : ℝ≥0∞} (h : CloseF A B ε) : CloseF B A ε := by
  intro g hg
  have hsplit : ∀ Z : ProbComp γ,
      ∑' a, Pr{let y ← Z}[y = a] * g a + ∑' a, Pr{let y ← Z}[y = a] * (1 - g a) = 1 := fun Z ↦ by
    rw [← ENNReal.tsum_add]
    simp_rw [← mul_add, add_tsub_cancel_of_le (hg _), mul_one]
    exact tsum_prEvent_eq_one Z
  have h' := h (fun a ↦ 1 - g a) fun _ ↦ tsub_le_self
  have hfin : ∑' a, Pr{let y ← A}[y = a] * (1 - g a) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (CloseF.tsum_mul_le_one A _ fun _ ↦ tsub_le_self)
  refine (ENNReal.add_le_add_iff_right hfin).1 ?_
  calc ∑' a, Pr{let y ← B}[y = a] * g a + ∑' a, Pr{let y ← A}[y = a] * (1 - g a)
      ≤ ∑' a, Pr{let y ← B}[y = a] * g a + (∑' a, Pr{let y ← B}[y = a] * (1 - g a) + ε) := by gcongr
    _ = 1 + ε := by rw [← add_assoc, hsplit B]
    _ = (∑' a, Pr{let y ← A}[y = a] * g a + ∑' a, Pr{let y ← A}[y = a] * (1 - g a)) + ε := by rw [hsplit A]
    _ = ∑' a, Pr{let y ← A}[y = a] * g a + ε + ∑' a, Pr{let y ← A}[y = a] * (1 - g a) := by ring

variable {S Ω DS DQ DA Row Dg : Type} {N L : ℕ}
variable [DecidableEq S] [Fintype S] [SampleableType S] [DecidableEq Dg] [DecidableEq DA] [DecidableEq DS]

set_option maxHeartbeats 1000000 in
/-- **The ideal experiment is within `Q · β` of the hybrid**, for a game of at most `Q` calls of `π`, `π⁻¹`. -/
theorem ideal_close_hyb [Fintype Ω] [Fintype Dg] (X : Setup S Ω DS DQ DA Row Dg N L) (E₀ : PermutationEdges S)
    (d₀ : DS) (samp : ProbComp Ω) {p : ℝ≥0∞} (HF : HistFamily X (fun ω ↦ Pr{let w ← samp}[w = ω]) p)
    (hH0 : HF.Hist Finset.univ d₀) (hrev0 : X.data.revealed d₀ = ∅)
    (hnext : ∀ k r, Function.Injective fun y ↦ X.chain.next k y r) (F : ℕ) (hF : 0 < F)
    (hfib : ∀ d, (Finset.univ.filter fun y ↦ X.chain.out y = d).card = F) {α : Type}
    (G : (Fin N → Dg) → OracleComp (GSpec S DQ DA) α) (Q : ℕ)
    (hQ : ∀ dg, QueryCostAtMost (G dg) (permCost (S := S) (DQ := DQ) (DA := DA)) Q) :
    CloseF (idealExp X G E₀ d₀ samp) (hybExp X G E₀ d₀ samp) (Q * hybBeta S N L p F) := by
  classical
  have hS : Nonempty S := SampleableType.nonempty S
  set c : ℝ≥0∞ := (Fintype.card (Ys N L S) : ℝ≥0∞)⁻¹ with hc
  let μΩ : Ω → ℝ≥0∞ := fun ω ↦ Pr{let w ← samp}[w = ω]
  let cost : Ω × Ys N L S → ℝ≥0∞ := fun θ ↦
    expCost (hybImpl X E₀ θ.1 θ.2) (hybCost X E₀ θ.1 θ.2) (G (X.chain.digests θ.2)) ([], d₀)
  have h1 : CloseF (idealExp X G E₀ d₀ samp) (hybExp X G E₀ d₀ samp)
      (∑' ω, μΩ ω * ∑' ys, Pr{let y ← ($ᵗ (Ys N L S) : ProbComp (Ys N L S))}[y = ys] * cost (ω, ys)) := by
    refine CloseF.bind_left samp _ fun ω ↦ CloseF.bind_left _ _ fun ys ↦ ?_
    simp only [idealRun, hybRun, StateT.run'_eq]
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
    have key := avg_expCost (Λ := HLeak S DS DA N L) (σ := PermutationEdges S × DS)
      (fun θ : Ω × Ys N L S ↦ hybImpl X E₀ θ.1 θ.2) (fun θ ↦ hybCost X E₀ θ.1 θ.2) (fun θ ↦ μΩ θ.1 * c)
      (hybLeak X) (hybReach X HF) (permCost (S := S) (DQ := DQ) (DA := DA)) (hybBeta S N L p F)
      (fun H s hR t θ hθ θ' hθ' hl ↦ hyb_dep X E₀ HF H s hR t θ hθ θ' hθ' hl)
      (fun H s hR t θ hθ q hq ↦ hyb_reach X E₀ HF H s hR t θ hθ q hq)
      (fun H s hR t ↦ avg_hybCost X E₀ HF hnext F hF hfib c H s hR t)
      (G dg) Q (hQ dg) _ _ hR
    exact key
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

/-- **Level 0's Merkle data, real against the hybrid** (`ZK_PLAIN_WHIR.md` §3 "(V5)"): within the leaves'
collisions (`leafErr`, averaged over the secret) plus `Q · β`. -/
theorem real_close_hyb [Fintype Ω] [Fintype Dg] [Inhabited Dg] (X : Setup S Ω DS DQ DA Row Dg N L)
    (E₀ : PermutationEdges S) (d₀ : DS) (samp : ProbComp Ω) {p : ℝ≥0∞}
    (HF : HistFamily X (fun ω ↦ Pr{let w ← samp}[w = ω]) p)
    (hH0 : HF.Hist Finset.univ d₀) (hrev0 : X.data.revealed d₀ = ∅)
    (hnext : ∀ k r, Function.Injective fun y ↦ X.chain.next k y r) (F : ℕ) (hF : 0 < F)
    (hfib : ∀ d, (Finset.univ.filter fun y ↦ X.chain.out y = d).card = F) {α : Type}
    (G : (Fin N → Dg) → OracleComp (GSpec S DQ DA) α) (Q : ℕ)
    (hQ : ∀ dg, QueryCostAtMost (G dg) (permCost (S := S) (DQ := DQ) (DA := DA)) Q) :
    CloseF (realExp X G E₀ d₀ samp) (hybExp X G E₀ d₀ samp)
      ((∑' ω, Pr{let w ← samp}[w = ω] * leafErr X.chain (X.row ω) E₀) + Q * hybBeta S N L p F) :=
  (real_close_ideal X hnext G E₀ d₀ samp).trans
    (ideal_close_hyb X E₀ d₀ samp HF hH0 hrev0 hnext F hF hfib G Q hQ)

/-- `real_close_hyb` the other way. -/
theorem real_close_hyb_symm [Fintype Ω] [Fintype Dg] [Inhabited Dg] (X : Setup S Ω DS DQ DA Row Dg N L)
    (E₀ : PermutationEdges S) (d₀ : DS) (samp : ProbComp Ω) {p : ℝ≥0∞}
    (HF : HistFamily X (fun ω ↦ Pr{let w ← samp}[w = ω]) p)
    (hH0 : HF.Hist Finset.univ d₀) (hrev0 : X.data.revealed d₀ = ∅)
    (hnext : ∀ k r, Function.Injective fun y ↦ X.chain.next k y r) (F : ℕ) (hF : 0 < F)
    (hfib : ∀ d, (Finset.univ.filter fun y ↦ X.chain.out y = d).card = F) {α : Type}
    (G : (Fin N → Dg) → OracleComp (GSpec S DQ DA) α) (Q : ℕ)
    (hQ : ∀ dg, QueryCostAtMost (G dg) (permCost (S := S) (DQ := DQ) (DA := DA)) Q) :
    CloseF (hybExp X G E₀ d₀ samp) (realExp X G E₀ d₀ samp)
      ((∑' ω, Pr{let w ← samp}[w = ω] * leafErr X.chain (X.row ω) E₀) + Q * hybBeta S N L p F) :=
  CloseF.symm (real_close_hyb X E₀ d₀ samp HF hH0 hrev0 hnext F hF hfib G Q hQ)

end MerkleHide
