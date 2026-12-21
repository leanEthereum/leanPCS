-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I; `docs/ZK_PLAIN_WHIR.md` §3, §9.2). Uses WP-C's `MaskHA` and WP-D's
-- `MaskKer` constructions.
import PlainZkTable.LeafErr
import MaskHA
import MaskKer
import MaskBad

/-!
# Theorems 1 and 5, at the deployed sizes

`W` in the `h, a` layout (`wLayout`, `2^26` words, `2^21` leaves) and `T` in the kernel layout with partner lanes
(`tLayout`, `2^28` words, `2^23` leaves), one out-of-domain answer a commitment (`pcs_claim`, `m = 1`), one opening
a commitment. Each theorem is `openingZK_of_game` with the leaves' collisions bounded by the constructions:

* the first blocks' unpredictability is `pBlock = |K|^-17 = 2^-1088` (`card_block`);
* `E[leafErr] ≤ leafBound N = N² 2^-1088 + 2 (4N)² / 2^1600` (`expect_leafErr_le`), given for every pair of leaves
  `j < i` some coins opening `j` and not `i` at which (V5)'s construction holds for `i`: WP-C's `NCondsAt` with `i`'s
  domain point added and `BlockSpan` for `W` (`PairCoinsW`), WP-D's `KCondsBlock` for `T` (`PairCoinsT`). WP-E's
  counting gives such coins (all but a `2^-122` share of the coins meet the conditions, and a `2^-21` share open `j`
  and not `i`).

The bound: `ε Q = 2 (leafBound N + (Q + Qp) β) + εc Q`, `β = hybBeta` at `pBlock`, which `merkleTerm_le` puts below
`2^-1040 + (Q + Qp) 2^-1062` (at `N ≤ 2^23`).
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

noncomputable section

/-- **An unopened leaf's first block is unpredictable to `2^-1088`** (`|K|^-17`). -/
def pBlock : ℝ≥0∞ := (2 ^ 1088 : ℝ≥0∞)⁻¹

theorem card_block : (Fintype.card (Fin 17 → K) : ℝ≥0∞) = 2 ^ 1088 := by
  rw [Fintype.card_fun, Fintype.card_fin, BF64.card_bf64, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat,
    show 64 * 17 = 1088 by norm_num]

/-- **The leaves' collisions' bound** for `N` leaves: `N² 2^-1088 + 2 (4N)(4N)/2^1600`. -/
def leafBound (N : ℕ) : ℝ≥0∞ :=
  (N : ℝ≥0∞) ^ 2 * pBlock + 2 * (N * (3 + 1) : ℕ) * (0 + N * (3 + 1) : ℕ) / 2 ^ 1600

/-- `E[leafErr] ≤ leafBound N` under `PairShift` for every pair of leaves. -/
theorem expect_leafErr_le_bound (L : Layout) [SampleableType (Fin L.maskDim → K)] (D : Fin L.dataDim → K)
    (hpair : ∀ i j : Fin (nLeaves L), j < i → PairShift L i.val j.val) :
    ∑' ω, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] *
        leafErr keccakChain (rowOf L D ω) [] ≤ leafBound (nLeaves L) := by
  refine (expect_leafErr_le L D hpair).trans (le_of_eq ?_)
  rw [card_block, card_keccakState, List.length_nil]
  unfold leafBound pBlock
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-! ## (N2): the claim points where Theorems 1 and 5 hold -/

section N2
open MaskHA LeanVM.Protocol ZkAlg

/-- **(N2) for `W`** (WP-C's claim form, `MaskBad.wLayout_badBound_deployed`'s hypothesis): the low in-lane
coordinates' `mleK` is onto `E`. -/
def N2W (p : Fin wLayout.dv → E) : Prop :=
  Function.Surjective fun H : (Fin 19 → Bool) → K ↦ mleK H (pLo (e := 19) p)

/-- **(N2) for `T`** (`MaskBad.N2At`, `tLayout_badBound_deployed`'s hypothesis). -/
def N2T (p : Fin tLayout.dv → E) : Prop := MaskBad.N2At p

end N2

/-! ## Theorem 1: `W` -/

/-- **(V5)'s coins for every pair of `W`'s leaves**: coins (one out-of-domain point) opening `j` and not `i`, at
which WP-C's conditions hold with `i`'s domain point added. -/
def PairCoinsW : Prop :=
  ∀ i j : Fin (2 ^ 21), j < i → ∃ (nq : ℕ) (c : OpenCoins 26 1 nq) (p : Fin 24 → E) (k : Fin nq),
    MaskHA.NCondsAt (e := 19) c.α c.z (MaskHA.Qset (e := 19) c ∪ {K.ofBits i.val}) p ∧ MaskHA.BlockSpan c.α ∧
      (c.Q k : ℕ) = j.val ∧ ∀ k', (c.Q k' : ℕ) ≠ i.val

theorem pairShift_W (h : PairCoinsW) :
    ∀ i j : Fin (nLeaves wLayout), j < i → PairShift wLayout i.val j.val := by
  intro i j hji
  obtain ⟨nq, c, p, k, hN, hB, hk, hQ⟩ := h i j hji
  have hF : wLayout.BlockFree c p i.val :=
    MaskHA.blockFree (e := 19) (by norm_num) c p i.val hN hB (lt_trans i.isLt (by norm_num [wLayout, haLayout]))
      hQ
  have := pairShift_of_blockFree wLayout c p i.val k hF
  rwa [hk] at this

/-- **Theorem 1** (`ZK_PLAIN_WHIR.md` §3) for `W`'s layout: one plain WHIR opening of data with equal claims, within
`2 (leafBound 2^21 + (Q + Qp) β) + εc Q`, for a sound game of the opening and WP-C's conditions at some coins for
every pair of leaves. -/
theorem theorem1 [Fintype Digest] [SampleableType (Fin wLayout.maskDim → K)] {Γ : Game wLayout} {Qp : ℕ}
    {εc : ℕ → ℝ≥0∞} (hΓ : Γ.Sound N2W ($ᵗ (Fin wLayout.maskDim → K)) Qp pBlock εc) (hpair : PairCoinsW) :
    Theorem1 N2W fun Q ↦ 2 * merkleTerm wLayout (leafBound (2 ^ 21)) pBlock Qp Q + εc Q :=
  openingZK_of_game hΓ fun D ↦ expect_leafErr_le_bound wLayout D (pairShift_W hpair)

/-! ## Theorem 5: `T` -/

/-- **(V5)'s coins for every pair of `T`'s leaves**: coins (one out-of-domain point) opening `j` and not `i`, at
which WP-D's conditions hold with `i` added (`KCondsBlock`). -/
def PairCoinsT : Prop :=
  ∀ i j : Fin (2 ^ 23), j < i → ∃ (nq : ℕ) (c : OpenCoins 28 1 nq) (p : Fin 25 → E) (k : Fin nq),
    MaskKer.KCondsBlock c p i.val ∧ (c.Q k : ℕ) = j.val ∧ ∀ k', (c.Q k' : ℕ) ≠ i.val

theorem pairShift_T (h : PairCoinsT) :
    ∀ i j : Fin (nLeaves tLayout), j < i → PairShift tLayout i.val j.val := by
  intro i j hji
  obtain ⟨nq, c, p, k, hK, hk, hQ⟩ := h i j hji
  have hF : tLayout.BlockFree c p i.val := MaskKer.blockFree c p i.val hK i.isLt hQ
  have := pairShift_of_blockFree tLayout c p i.val k hF
  rwa [hk] at this

/-- **Theorem 5** (`ZK_PLAIN_WHIR.md` §9.2) for `T`'s layout: one plain WHIR opening of data with equal claims,
within `2 (leafBound 2^23 + (Q + Qp) β) + εc Q`, for a sound game of the opening and WP-D's conditions at some
coins for every pair of leaves. -/
theorem theorem5 [Fintype Digest] [SampleableType (Fin tLayout.maskDim → K)] {Γ : Game tLayout} {Qp : ℕ}
    {εc : ℕ → ℝ≥0∞} (hΓ : Γ.Sound N2T ($ᵗ (Fin tLayout.maskDim → K)) Qp pBlock εc) (hpair : PairCoinsT) :
    Theorem5 N2T fun Q ↦ 2 * merkleTerm tLayout (leafBound (2 ^ 23)) pBlock Qp Q + εc Q :=
  openingZK_of_game hΓ fun D ↦ expect_leafErr_le_bound tLayout D (pairShift_T hpair)

end

end V5zCore.PlainZkTable
