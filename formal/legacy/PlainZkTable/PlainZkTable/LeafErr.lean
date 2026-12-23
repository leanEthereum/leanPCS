-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I; `docs/ZK_PLAIN_WHIR.md` §3, "(V5)": the rows are pairwise distinct).
import PlainZkTable.Compose
import Coupling

/-!
# The leaves' collisions (`leafErr`), averaged over the mask

WP-H's real-to-hybrid step costs `leafErr`: the leaves whose first absorbed block (`keccakChain.start`, the row's
first `17` words, `V5zCore.firstBlock`) repeats an earlier leaf's, plus `2 M²/|S|` (`M = 4 N` calls). Averaged over a
uniform mask, a repeat of leaf `j < i` has probability `|K|^-17 = 2^-1088` as soon as every shift of `i`'s first
block is made by a mask fixing `j`'s (`PairShift`), which (V5)'s construction gives: `BlockFree` at coins whose
queries open `j` and not `i` (`pairShift_of_blockFree`: the view sees the opened leaf `j`).

* `start_rowOf`: the first input of leaf `i`'s chain is `firstState` of its first block.
* `prEvent_firstBlock_eq`: under `PairShift i j`, two first blocks agree with probability `|K|^-17`.
* `expect_leafErr_le`: under `PairShift` for every pair, `E[leafErr] ≤ N² |K|^-17 + 2 (4N)²/2^1600`.
-/

namespace V5zCore.PlainZkTable

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

noncomputable section

variable (L : Layout)

/-- **Leaf `i`'s first block moves freely while leaf `j`'s stays**: every shift of `i`'s first block is made by a
mask that leaves `j`'s first block alone. -/
def PairShift (i j : ℕ) : Prop :=
  ∀ τ : Fin 17 → K, ∃ ρ : Fin L.maskDim → K, firstBlock (L.maskOf ρ) i = τ ∧ firstBlock (L.maskOf ρ) j = 0

/-- **(V5)'s construction at coins opening `j` gives `PairShift i j`**: a mask the view does not see leaves every
opened leaf alone. -/
theorem pairShift_of_blockFree {m nq : ℕ} (c : OpenCoins L.n m nq) (p : Fin L.dv → E) (i : ℕ) (k : Fin nq)
    (h : L.BlockFree c p i) : PairShift L i (c.Q k) := by
  intro τ
  obtain ⟨r, hv, hb⟩ := h τ
  refine ⟨r, hb, ?_⟩
  have h0 : (0 : View L.n m nq).rows k = 0 := rfl
  have hrow : leaf (L.maskOf r) (c.Q k) = 0 := by
    have := congrArg (fun v : View L.n m nq ↦ v.rows k) hv
    simpa only [view, h0] using this
  funext j
  simp [firstBlock, hrow]

/-- The first input of leaf `i`'s chain is the state of its first block. -/
theorem start_rowOf (D : Fin L.dataDim → K) (r : Fin L.maskDim → K) (i : Fin (nLeaves L)) :
    keccakChain.start (rowOf L D r i) = firstState (firstBlock (L.table D r) i.val) := by
  rw [start_eq_firstState _ (by rw [length_rowOf]; omega)]
  congr 1

theorem table_add_mask (D : Fin L.dataDim → K) (r ρ : Fin L.maskDim → K) :
    L.table D (r + ρ) = L.table D r + L.maskOf ρ := by
  simp only [Layout.table, map_add]
  abel

/-- **Two first blocks agree with probability `|K|^-17`** under a uniform mask, given `PairShift i j`. -/
theorem prEvent_firstBlock_eq [SampleableType (Fin L.maskDim → K)] (D : Fin L.dataDim → K) (i j : ℕ)
    (h : PairShift L i j) :
    Pr{let r ← $ᵗ (Fin L.maskDim → K)}[firstBlock (L.table D r) i = firstBlock (L.table D r) j] =
      (Fintype.card (Fin 17 → K) : ℝ≥0∞)⁻¹ := by
  classical
  have key := V5z.Coupling.prEvent_block (R := Fin L.maskDim → K) (V := Unit) (fun _ ↦ ())
    (fun r ↦ firstBlock (L.table D r) i - firstBlock (L.table D r) j) () (fun τ ↦ by
      obtain ⟨ρ, hi, hj⟩ := h τ
      refine ⟨ρ, fun r _ ↦ ⟨rfl, ?_⟩⟩
      rw [table_add_mask, Layout.firstBlock_add, Layout.firstBlock_add, hi, hj]
      abel) 0
  have hT : Pr{let r ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[True] = 1 := by
    rw [prEvent_eq_tsum_ite]
    simp only [ite_true]
    exact tsum_prEvent_eq_one _
  simpa only [true_and, sub_eq_zero, hT, one_mul] using key

set_option linter.concreteInstances false in
open Classical in
/-- **The leaves' collisions, averaged over a uniform mask**: under `PairShift i j` for every pair `j < i` of
leaves, `E[leafErr] ≤ N² |K|^-17 + 2 (4N) (4N) / |S|`. -/
theorem expect_leafErr_le [SampleableType (Fin L.maskDim → K)] [Fintype KeccakState] (D : Fin L.dataDim → K)
    (hpair : ∀ i j : Fin (nLeaves L), j < i → PairShift L i.val j.val) :
    ∑' ω, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] *
        leafErr keccakChain (rowOf L D ω) [] ≤
      (nLeaves L : ℝ≥0∞) ^ 2 * (Fintype.card (Fin 17 → K) : ℝ≥0∞)⁻¹ +
        2 * (nLeaves L * (3 + 1) : ℕ) * (([] : PermutationEdges KeccakState).length + nLeaves L * (3 + 1) : ℕ) /
          Fintype.card KeccakState := by
  set X : ProbComp (Fin L.maskDim → K) := $ᵗ (Fin L.maskDim → K)
  set N := nLeaves L
  set κ : ℝ≥0∞ := (Fintype.card (Fin 17 → K) : ℝ≥0∞)⁻¹
  set B : ℝ≥0∞ := 2 * (N * (3 + 1) : ℕ) * (([] : PermutationEdges KeccakState).length + N * (3 + 1) : ℕ) /
    Fintype.card KeccakState
  -- the indicator of a repeat of leaf `j` at leaf `i`
  let ind : Fin N → Fin N → (Fin L.maskDim → K) → ℝ≥0∞ := fun i j ω ↦
    if j < i ∧ firstBlock (L.table D ω) j.val = firstBlock (L.table D ω) i.val then 1 else 0
  have hcard : ∀ ω, ((Finset.univ.filter fun i : Fin N ↦
      keccakChain.start (rowOf L D ω i) ∈ ([] : PermutationEdges KeccakState).map Prod.fst ∨
        ∃ j < i, keccakChain.start (rowOf L D ω j) = keccakChain.start (rowOf L D ω i)).card : ℝ≥0∞) ≤
      ∑ i, ∑ j, ind i j ω := by
    intro ω
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with hi
    · rcases hi with hi | ⟨j, hj, he⟩
      · simp at hi
      · rw [start_rowOf, start_rowOf, firstState_injective.eq_iff] at he
        refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ ind i j ω) (fun _ _ ↦ zero_le)
          (Finset.mem_univ j))
        simp [ind, hj, he]
    · exact zero_le
  have hleaf : ∀ ω, leafErr keccakChain (rowOf L D ω) [] ≤ (∑ i, ∑ j, ind i j ω) + B := by
    intro ω
    unfold leafErr
    gcongr
    exact hcard ω
  have hind : ∀ i j, ∑' ω, Pr{let w ← X}[w = ω] * ind i j ω ≤ κ := by
    intro i j
    by_cases hji : j < i
    · have he : ∀ ω, ind i j ω =
          if firstBlock (L.table D ω) i.val = firstBlock (L.table D ω) j.val then 1 else 0 := by
        intro ω
        simp only [ind, hji, true_and, eq_comm]
      simp only [he]
      rw [expect_ind X (fun ω ↦ firstBlock (L.table D ω) i.val = firstBlock (L.table D ω) j.val),
        prEvent_firstBlock_eq L D i.val j.val (hpair i j hji)]
    · simp [ind, hji]
  calc ∑' ω, Pr{let w ← X}[w = ω] * leafErr keccakChain (rowOf L D ω) []
      ≤ ∑' ω, Pr{let w ← X}[w = ω] * ((∑ i, ∑ j, ind i j ω) + B) :=
        ENNReal.tsum_le_tsum fun ω ↦ by gcongr; exact hleaf ω
    _ = ∑' ω, Pr{let w ← X}[w = ω] * (∑ i, ∑ j, ind i j ω) + B := by
        rw [expect_add X (fun ω ↦ ∑ i, ∑ j, ind i j ω) (fun _ ↦ B), expect_const]
    _ = ∑ i, ∑ j, ∑' ω, Pr{let w ← X}[w = ω] * ind i j ω + B := by
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun i _ ↦ ENNReal.summable]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Summable.tsum_finsetSum fun j _ ↦ ENNReal.summable]
    _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, κ + B := by
        gcongr with i _ j _
        exact hind i j
    _ = (N : ℝ≥0∞) ^ 2 * κ + B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end

end V5zCore.PlainZkTable
