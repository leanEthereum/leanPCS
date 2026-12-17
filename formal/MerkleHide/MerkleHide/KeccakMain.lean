-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-H). Keccak-256 and its state are leanerVM's (`mumbai`, 6175f1a0, MIT OR
-- Apache-2.0: `Statement/Keccak.lean`).
import MerkleHide.Main
import MerkleHide.Keccak

/-!
# WP-H for Keccak-256 of 512-byte leaves

**`real_close_hyb_keccak`**: `real_close_hyb` at Keccak-f[1600]'s state (`|S| = 2^1600`), a leaf hashed by four
calls (`L = 3`, `keccakChain`), the digest's fibres of `2^1344` states: the real experiment is within
`E_ω[leafErr] + Q · N · (p + 6 · 2^-1600 + 2^-1344)` of the hybrid, `p` the unpredictability of an unrevealed leaf's
first block (17 words) given the data oracle's history.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics
open scoped ENNReal

namespace MerkleHide

open PcsQuotient.EndToEnd (CloseF)
open KeccakLeaf

variable {Ω DS DQ DA : Type} {N : ℕ} [DecidableEq DA] [DecidableEq DS]

theorem hybBeta_keccak (p : ℝ≥0∞) :
    hybBeta KeccakState N 3 p (2 ^ 1344) =
      N * (p + 3 * (2 ^ 1600 : ℝ≥0∞)⁻¹) + N * (3 * (2 ^ 1600 : ℝ≥0∞)⁻¹ + (2 ^ 1344 : ℝ≥0∞)⁻¹) := by
  unfold hybBeta
  rw [card_keccakState]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-- **Level 0's Merkle data for Keccak-256 leaves, real against the hybrid.** -/
theorem real_close_hyb_keccak [Fintype Ω] [Fintype Digest] (row : Ω → Fin N → List K)
    (data : DataOracle Ω DS DQ DA N) (E₀ : PermutationEdges KeccakState) (d₀ : DS) (samp : ProbComp Ω)
    {p : ℝ≥0∞} (HF : HistFamily ⟨keccakChain, row, data⟩ (fun ω ↦ Pr{let w ← samp}[w = ω]) p)
    (hH0 : HF.Hist Finset.univ d₀) (hrev0 : data.revealed d₀ = ∅) {α : Type}
    (G : (Fin N → Digest) → OracleComp (GSpec KeccakState DQ DA) α) (Q : ℕ)
    (hQ : ∀ dg, QueryCostAtMost (G dg) (permCost (S := KeccakState) (DQ := DQ) (DA := DA)) Q) :
    CloseF (realExp ⟨keccakChain, row, data⟩ G E₀ d₀ samp) (hybExp ⟨keccakChain, row, data⟩ G E₀ d₀ samp)
      ((∑' ω, Pr{let w ← samp}[w = ω] * leafErr keccakChain (row ω) E₀) +
        Q * (N * (p + 3 * (2 ^ 1600 : ℝ≥0∞)⁻¹) + N * (3 * (2 ^ 1600 : ℝ≥0∞)⁻¹ + (2 ^ 1344 : ℝ≥0∞)⁻¹))) := by
  rw [← hybBeta_keccak]
  exact real_close_hyb ⟨keccakChain, row, data⟩ E₀ d₀ samp HF hH0 hrev0 next_injective (2 ^ 1344)
    (by positivity) card_out_fibre G Q hQ

end MerkleHide
