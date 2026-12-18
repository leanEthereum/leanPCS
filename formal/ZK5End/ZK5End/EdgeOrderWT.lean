-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s hybrid C0 ≈ C1): the edge-order coupling (`ZK5End.EdgeOrder`) at `W` and `T`, the
-- error WP-H's leaves' collisions from `E₀` (`ZK5End.FlagStep.expect_leafErr_E₀`).
import ZK5End.EdgeOrder
import ZK5End.FlagStep
import PlainZkTable.Numbers

/-!
# The edge-order coupling at `W` and `T`

For a table of a layout `L` whose masks move every leaf's first block freely and whose leaves' first blocks
collide pairwise with probability `2^-1088` (`flagStep`'s hypotheses), at any data `D` and any data oracle `data`
on the masks (the setup `⟨keccakChain, rowOf L D, data⟩`), the mask uniform:

  `CloseF (hybExpWS …) (openExpWS …) (εcoll L |E₀|)` and back (also `hybExpW`, `openExpW`),

`εcoll L e = leafBound N + N e 2^-1088 + 8 N e / 2^1600` (`N` the leaves; `leafBound N ≤ 2^-1041` at `N ≤ 2^23`,
`leafBound_le`): the expected `leafErr` (`expect_leafErr_E₀`). **`edgeOrder_W`**, **`edgeOrder_T`**: at `wLayout`
and `tLayout`.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient V5zCore
open V5zCore.PlainZkTable (nLeaves rowOf PairShift pBlock leafBound)
open MerkleHide MerkleHide.KeccakLeaf
open PcsQuotient.EndToEnd (CloseF)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.EdgeOrder

noncomputable section

variable (L : V5zCore.Layout)

/-- **The edge-order coupling's error** at `e` edges before: the leaves' collisions from them. -/
def εcoll (e : ℕ) : ℝ≥0∞ :=
  leafBound (nLeaves L) + ((nLeaves L * e : ℕ) : ℝ≥0∞) * pBlock + 2 * ((nLeaves L * 4 * e : ℕ) : ℝ≥0∞) / 2 ^ 1600

/-- The four closeness statements at a layout. -/
structure EdgeOrderAt (L : V5zCore.Layout) [SampleableType (Fin L.maskDim → K)] : Prop where
  hybWS : ∀ {DS DQ DA : Type} (data : DataOracle (Fin L.maskDim → K) DS DQ DA (nLeaves L))
    (D : Fin L.dataDim → K) {α : Type} (G : (Fin (nLeaves L) → Digest) → OracleComp (GSpec KeccakState DQ DA) α)
    (E₀ : PermutationEdges KeccakState) (d₀ : DS),
    CloseF (V5z.MerkleTagged.hybExpWS (⟨keccakChain, rowOf L D, data⟩ : Setup _ _ _ _ _ _ _ _ 3) G E₀ d₀
        ($ᵗ (Fin L.maskDim → K)))
      (openExpWS (⟨keccakChain, rowOf L D, data⟩ : Setup _ _ _ _ _ _ _ _ 3) G E₀ d₀ ($ᵗ (Fin L.maskDim → K)))
      (εcoll L E₀.length)
  openWS : ∀ {DS DQ DA : Type} (data : DataOracle (Fin L.maskDim → K) DS DQ DA (nLeaves L))
    (D : Fin L.dataDim → K) {α : Type} (G : (Fin (nLeaves L) → Digest) → OracleComp (GSpec KeccakState DQ DA) α)
    (E₀ : PermutationEdges KeccakState) (d₀ : DS),
    CloseF (openExpWS (⟨keccakChain, rowOf L D, data⟩ : Setup _ _ _ _ _ _ _ _ 3) G E₀ d₀ ($ᵗ (Fin L.maskDim → K)))
      (V5z.MerkleTagged.hybExpWS (⟨keccakChain, rowOf L D, data⟩ : Setup _ _ _ _ _ _ _ _ 3) G E₀ d₀
        ($ᵗ (Fin L.maskDim → K)))
      (εcoll L E₀.length)
  hybW : ∀ {DS DQ DA : Type} (data : DataOracle (Fin L.maskDim → K) DS DQ DA (nLeaves L))
    (D : Fin L.dataDim → K) {α : Type} (G : (Fin (nLeaves L) → Digest) → OracleComp (GSpec KeccakState DQ DA) α)
    (E₀ : PermutationEdges KeccakState) (d₀ : DS),
    CloseF (V5z.MerkleTagged.hybExpW (⟨keccakChain, rowOf L D, data⟩ : Setup _ _ _ _ _ _ _ _ 3) G E₀ d₀
        ($ᵗ (Fin L.maskDim → K)))
      (openExpW (⟨keccakChain, rowOf L D, data⟩ : Setup _ _ _ _ _ _ _ _ 3) G E₀ d₀ ($ᵗ (Fin L.maskDim → K)))
      (εcoll L E₀.length)
  openW : ∀ {DS DQ DA : Type} (data : DataOracle (Fin L.maskDim → K) DS DQ DA (nLeaves L))
    (D : Fin L.dataDim → K) {α : Type} (G : (Fin (nLeaves L) → Digest) → OracleComp (GSpec KeccakState DQ DA) α)
    (E₀ : PermutationEdges KeccakState) (d₀ : DS),
    CloseF (openExpW (⟨keccakChain, rowOf L D, data⟩ : Setup _ _ _ _ _ _ _ _ 3) G E₀ d₀ ($ᵗ (Fin L.maskDim → K)))
      (V5z.MerkleTagged.hybExpW (⟨keccakChain, rowOf L D, data⟩ : Setup _ _ _ _ _ _ _ _ 3) G E₀ d₀
        ($ᵗ (Fin L.maskDim → K)))
      (εcoll L E₀.length)

/-- The expected `leafErr` over the uniform mask is at most `εcoll`. -/
theorem expect_leafErr_le [SampleableType (Fin L.maskDim → K)]
    (hpair : ∀ i j : Fin (nLeaves L), j < i → PairShift L i.val j.val)
    (hsurj : ∀ i : Fin (nLeaves L), ∀ τ : Fin 17 → K, ∃ ρ, firstBlock (L.maskOf ρ) i.val = τ)
    (D : Fin L.dataDim → K) (E₀ : PermutationEdges KeccakState) :
    ∑' ω, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] * leafErr keccakChain (rowOf L D ω) E₀ ≤
      εcoll L E₀.length :=
  V5z.FlagStep.expect_leafErr_E₀ L D hpair hsurj E₀

/-- **The edge-order coupling at a layout** whose masks move every first block freely and whose first blocks
collide pairwise with probability `2^-1088`. -/
theorem edgeOrderAt [SampleableType (Fin L.maskDim → K)]
    (hpair : ∀ i j : Fin (nLeaves L), j < i → PairShift L i.val j.val)
    (hsurj : ∀ i : Fin (nLeaves L), ∀ τ : Fin 17 → K, ∃ ρ, firstBlock (L.maskOf ρ) i.val = τ) :
    EdgeOrderAt L where
  hybWS data D _ G E₀ d₀ := (hyb_close_openWS (⟨keccakChain, rowOf L D, data⟩ : Setup _ _ _ _ _ _ _ _ 3) G E₀ d₀
    next_injective _).mono (expect_leafErr_le L hpair hsurj D E₀)
  openWS data D _ G E₀ d₀ := (open_close_hybWS (⟨keccakChain, rowOf L D, data⟩ : Setup _ _ _ _ _ _ _ _ 3) G E₀ d₀
    next_injective _).mono (expect_leafErr_le L hpair hsurj D E₀)
  hybW data D _ G E₀ d₀ := (hyb_close_openW (⟨keccakChain, rowOf L D, data⟩ : Setup _ _ _ _ _ _ _ _ 3) G E₀ d₀
    next_injective _).mono (expect_leafErr_le L hpair hsurj D E₀)
  openW data D _ G E₀ d₀ := (open_close_hybW (⟨keccakChain, rowOf L D, data⟩ : Setup _ _ _ _ _ _ _ _ 3) G E₀ d₀
    next_injective _).mono (expect_leafErr_le L hpair hsurj D E₀)

/-- **The edge-order coupling at `W`** (`2^26` words, `2^21` leaves). -/
theorem edgeOrder_W [SampleableType (Fin wLayout.maskDim → K)] : EdgeOrderAt wLayout :=
  edgeOrderAt wLayout (V5zCore.PlainZkTable.pairShift_W V5zCore.PlainZkTable.pairCoinsW)
    (V5z.FlagStep.surj_of_blockFree wLayout V5zCore.PlainZkTable.blockFreeW)

/-- **The edge-order coupling at `T`** (`2^28` words, `2^23` leaves). -/
theorem edgeOrder_T [SampleableType (Fin tLayout.maskDim → K)] : EdgeOrderAt tLayout :=
  edgeOrderAt tLayout (V5zCore.PlainZkTable.pairShift_T V5zCore.PlainZkTable.pairCoinsT)
    (V5z.FlagStep.surj_of_blockFree tLayout V5zCore.PlainZkTable.blockFreeT)

/-- `εcoll ≤ 2^-1041 + e (N 2^-1088 + 8 N / 2^1600)`: at most `2^-1041` from the leaves alone (`N ≤ 2^23`). -/
theorem εcoll_le (hN : nLeaves L ≤ 2 ^ 23) (e : ℕ) :
    εcoll L e ≤ (2 ^ 1041 : ℝ≥0∞)⁻¹ + ((nLeaves L * e : ℕ) : ℝ≥0∞) * (pBlock + 8 / 2 ^ 1600) := by
  unfold εcoll
  rw [add_assoc]
  refine add_le_add (V5zCore.PlainZkTable.leafBound_le hN) (le_of_eq ?_)
  rw [mul_add]
  congr 1
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

end

end V5z.EdgeOrder

/-- info: 'V5z.EdgeOrder.edgeOrder_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.EdgeOrder.edgeOrder_W

/-- info: 'V5z.EdgeOrder.edgeOrder_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.EdgeOrder.edgeOrder_T

/-- info: 'V5z.EdgeOrder.εcoll_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.EdgeOrder.εcoll_le
