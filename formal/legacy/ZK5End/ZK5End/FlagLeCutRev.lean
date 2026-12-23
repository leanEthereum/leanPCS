-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s C0 ≈ C1): `FlagLeCut` at the leaves the proof shows (`revOpen`), the bad histories
-- `badRev ∨ badV ∨ notDistinct0`.
import ZK5End.FlagLeCut
import ZK5End.AdaptCutBadR

/-!
# `FlagLeCut` at `revOpen`: `flagLeCut_revOpen`

At `rev := revOpen L`, the opened rows are shown wherever the committed level-0 digests are distinct
(`rowsAt_revOpen`), and `GoodV` gives `GoodVD`. So `flagLeCut` holds with the bad histories
**`badRevOpen L w c claim h := badRev L w c claim h ∨ badV L (revOpen L) w c claim h ∨ notDistinct0 L w`**:
`badRev` (a `Surj` point with repeated level-0 digests or no Lemma 2 shift), `badV` (the unopened leaves not hidden)
and `notDistinct0` (repeated level-0 digests at any point, a commitment-only event: `prNotDistinct0_W`,
`prNotDistinct0_T`). `badRev` alone does not contain the last at a point without `Surj`, where the cut game's flag
still reads `RowsAt`. All three read the committed handle through its levels and point only.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient V5zCore
open V5zCore.PlainZkTable (nLeaves)
open V5z.CutGame

set_option autoImplicit false

namespace V5z.CutChain

noncomputable section

variable (L : V5zCore.Layout)

/-- **The bad histories at `revOpen`**: `badRev`, `badV`, or repeated level-0 digests. -/
def badRevOpen (w : SimPre) (c : Commitment) (claim : Claim) (h : List KeccakState) : Prop :=
  V5z.StepWT.badRev L w c claim h ∨ V5z.StepWT.badV L (revOpen L) w c claim h ∨ V5z.StepWT.notDistinct0 L w

theorem rows_badRevOpen (h6 : 6 ≤ L.n) (w : SimPre) (c : Commitment) (claim : Claim) (h : List KeccakState)
    (hb : ¬ badRevOpen L w c claim h) : V5z.StepWT.RowsAt L (revOpen L) w c claim h := by
  refine V5z.StepWT.rowsAt_revOpen L h6 w c claim h ?_
  by_contra hD
  exact hb (.inr (.inr hD))

theorem bad_badRevOpen (D : Fin L.dataDim → K) (w : SimPre) (c : Commitment) (claim : Claim) (h : List KeccakState)
    (hg : ¬ V5z.StepWT.GoodVD L (revOpen L) D w c claim h) : badRevOpen L w c claim h :=
  .inr (.inl fun hv ↦ hg (V5z.StepWT.goodVD_of_goodV L (revOpen L) D w c claim h hv))

theorem badRevOpen_congr (w w' : SimPre) (c : Commitment) (claim : Claim) (h : List KeccakState)
    (hl : w.levels = w'.levels) (hz : w.z = w'.z) (hb : badRevOpen L w c claim h) : badRevOpen L w' c claim h := by
  obtain ⟨ys, lv, rt, z⟩ := w
  obtain ⟨ys', lv', rt', z'⟩ := w'
  simp only at hl hz
  subst hl hz
  exact hb

variable (good : List E → Prop) (D : Fin L.dataDim → K) {σ : Type}
  (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
  (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
  [SampleableType (Fin L.maskDim → K)]

/-- **`FlagLeCut` at `revOpen`**: the flagged cut game's flag in the simulator's order is at most C1's flag of
`badRevOpen` (`flagOpen`), for `6 ≤ n`, the masks invisible at the good points and moving every first block. -/
theorem flagLeCut_revOpen (hn6 : 6 ≤ L.n) (hvis : V5z.StepWT.MasksInvisibleAt L good)
    (hsurj : ∀ i : Fin (nLeaves L), ∀ τ : Fin 17 → K, ∃ ρ, firstBlock (L.maskOf ρ) i.val = τ)
    (E₀ : PermutationEdges KeccakState) :
    FlagLeCut L good (revOpen L) D mid post E₀ (badRevOpen L) :=
  flagLeCut L good (revOpen L) D mid post (badRevOpen L) hsurj (rows_badRevOpen L hn6)
    (bad_badRevOpen L D) hn6 hvis (badRevOpen_congr L) E₀

end

end V5z.CutChain

/-- info: 'V5z.CutChain.flagLeCut_revOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.CutChain.flagLeCut_revOpen
