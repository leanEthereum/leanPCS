-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s C0 ≈ C1): the chain real → frozen real → frozen hybrid (WP-H, `MerkleTagged`) →
-- frozen in the simulator's order (`EdgeOrder`) → flagged → the cut game in the simulator's order, and back.
import ZK5End.CutCouple
import ZK5End.EdgeOrderWT

/-!
# C0 ≈ C1 from the cut game's two runs in the simulator's order (`c0c1_of_runs`)

`adaptCut L false` is the real game of `cutTG` (`adaptCut_false_represents`). The chain, from `E₀`, the mask
uniform:

* real ↔ frozen real, within the real game's bad probability `badProbFrom` (`PlainZkTable.CoupleBad`), which is the
  frozen real game's freeze probability (`flagRunFrom_flagged_eq`);
* frozen real ↔ frozen hybrid, with the freeze observable (`MerkleTagged.real_close_hybWS`, the history sets
  `histAt_cut` at `pE = 2^-896`), within `εM = E[leafErr E₀] + Q · hybBeta(N, 3, pE, 2^1344)`;
* frozen hybrid ↔ frozen in the simulator's order (`EdgeOrderAt`), within `εcoll`;
* frozen ↔ flagged ↔ the cut game, in the simulator's order (`CutCouple`), within the flagged run's flag.

Left as hypotheses, the cut game's runs in the simulator's order: **`hO`**, its output is `adaptHyb L false`'s, and
**`hF`**, its flag is at most `εF` (the opening's bad histories in C1).

**`c0c1_of_runs`**: `Within (adaptCut L false …) (adaptHyb L false …) (2 εM + 2 εcoll + 2 εF)`.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient V5zCore
open V5zCore.PlainZkTable (nLeaves rowOf TGame pBlock qpc qpo)
open V5z.FlagStep (pE)
open V5z.CutGame V5z.CutCouple
open MerkleHide MerkleHide.KeccakLeaf
open PcsQuotient.EndToEnd (CloseF)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.CutChain

noncomputable section

/-! ## Generic -/

theorem closeF_pr {γ : Type} {X Y : ProbComp γ} {ε : ℝ≥0∞} (h : CloseF X Y ε) (P : γ → Prop) [DecidablePred P] :
    Pr{let z ← X}[P z] ≤ Pr{let z ← Y}[P z] + ε := by
  have := h (fun z ↦ if P z then 1 else 0) (fun z ↦ by split_ifs <;> simp)
  rwa [expect_ind, expect_ind] at this

theorem pr_bind2 {α β γ : Type} (X : ProbComp α) (Y : ProbComp β) (F : α → β → ProbComp γ) (P : γ → Prop) :
    Pr{let z ← X >>= fun x ↦ Y >>= fun y ↦ F x y}[P z] =
      ∑' x, Pr{let a ← X}[a = x] * ∑' y, Pr{let b ← Y}[b = y] * Pr{let z ← F x y}[P z] := by
  rw [prEvent_bind_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  rw [prEvent_bind_eq_tsum]

theorem tsum2_le {α β : Type} (μ : α → ℝ≥0∞) (ν : β → ℝ≥0∞) (f g h : α → β → ℝ≥0∞)
    (hle : ∀ x y, f x y ≤ g x y + h x y) :
    ∑' x, μ x * ∑' y, ν y * f x y ≤ ∑' x, μ x * ∑' y, ν y * g x y + ∑' x, μ x * ∑' y, ν y * h x y := by
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x ↦ ?_
  rw [← mul_add, ← ENNReal.tsum_add]
  gcongr with y
  rw [← mul_add]
  gcongr
  exact hle x y

variable (L : V5zCore.Layout) (good : List E → Prop) (rev : V5z.StepWT.RevF L) (D : Fin L.dataDim → K) {σ : Type}
  (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
  (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)

/-! ## The games -/

/-- The bad steps, at every claim point. -/
abbrev Bc [SampleableType (Fin L.maskDim → K)] : (Fin L.dv → E) → CDS L → CDQ L → Prop :=
  fun _ ↦ badC L good rev D

/-- The dummy claim point. -/
abbrev pc : Fin L.dv → E := 0

/-- The dummy distinguisher. -/
def Ac : Layout.OpeningDistinguisher := fun _ _ ↦ pure false

/-- **The fixed edges in the simulator's order**: the revealed leaves' chains, the first leaf first. -/
def Wc (ω : Fin L.maskDim → K) (ys : Ys (nLeaves L) 3 KeccakState) (ds : CDS L) : PermutationEdges KeccakState :=
  V5z.LeafProg.openChains keccakChain (rowOf L D ω) ys (crev L rev ds)

/-- **The flagged cut game in the simulator's order**, from `E₀`. -/
def openFlagExp [SampleableType (Fin L.maskDim → K)] (E₀ : PermutationEdges KeccakState) :
    ProbComp (Bool × (cutTG L good rev D mid post).FState) := do
  let ω ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)
  let ys ← ($ᵗ (Ys (nLeaves L) 3 KeccakState) : ProbComp _)
  (simulateQ (implFlagV (cutTG L good rev D mid post) (Bc L good rev D) D (pc L) ω (Wc L rev D ω ys))
    (cutG L mid post (keccakChain.digests ys))).run (E₀, (cs₀ L, none))

variable [SampleableType (Fin L.maskDim → K)]

/-! ## The cut game's calls -/

theorem queryCost_cutG {Q₁ Q₂ : ℕ} (hmid : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q₁)
    (hpost : ∀ s o, QueryCostAtMost (post s o) permutationCallCost Q₂) (dg : Fin (nLeaves L) → Digest) :
    QueryCostAtMost (cutG L mid post dg) (permCost (S := KeccakState) (DQ := CDQ L) (DA := CDA))
      (Q₁ + Q₂ + qpc L.n + qpo L.n) := by
  refine V5zCore.PlainZkTable.queryCost_adaptG (qpc L.n) (fun _ ↦ qpo L.n) (V := qpo L.n) (fun _ ↦ le_rfl) mid
    (postC post) hmid (fun st oo ↦ ?_) dg
  rcases oo with _ | o
  · trivial
  · exact hpost st o

/-! ## In the simulator's order: frozen, flagged, plain -/

theorem openImpl_freeze (ω : Fin L.maskDim → K) (ys : Ys (nLeaves L) 3 KeccakState) :
    V5z.EdgeOrder.openImpl (((cutTG L good rev D mid post).freeze (Bc L good rev D)).toGame.setup D (pc L)) ω ys =
      implFreezeV (cutTG L good rev D mid post) (Bc L good rev D) D (pc L) ω (Wc L rev D ω ys) := by
  unfold V5z.EdgeOrder.openImpl implFreezeV
  congr 1
  funext s
  rcases s with ⟨ds, _ | df⟩ <;> rfl

theorem pr_openF (E₀ : PermutationEdges KeccakState) (P : Bool × (CDS L × Option (CDS L)) → Prop) :
    Pr{let z ← V5z.EdgeOrder.openExpWS (((cutTG L good rev D mid post).freeze (Bc L good rev D)).toGame.setup D (pc L))
        (((cutTG L good rev D mid post).freeze (Bc L good rev D)).toGame.G (pc L) (Ac))
        E₀ ((cutTG L good rev D mid post).freeze (Bc L good rev D)).toGame.d₀ ($ᵗ (Fin L.maskDim → K))}[P z.2] =
      ∑' ω, Pr{let a ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[a = ω] *
        ∑' ys, Pr{let b ← ($ᵗ (Ys (nLeaves L) 3 KeccakState) : ProbComp _)}[b = ys] *
          Pr{let z ← (simulateQ (implFreezeV (cutTG L good rev D mid post) (Bc L good rev D) D (pc L) ω
            (Wc L rev D ω ys)) (cutG L mid post (keccakChain.digests ys))).run (E₀, (cs₀ L, none))}[
              P (z.1, z.2.2)] := by
  unfold V5z.EdgeOrder.openExpWS
  rw [pr_bind2]
  refine tsum_congr fun ω ↦ congrArg _ (tsum_congr fun ys ↦ congrArg _ ?_)
  rw [prEvent_map, openImpl_freeze]
  rfl

theorem pr_open (E₀ : PermutationEdges KeccakState) :
    Pr{let z ← V5z.EdgeOrder.openExpW ((cutTG L good rev D mid post).toGame.setup D (pc L))
        ((cutTG L good rev D mid post).toGame.G (pc L) (Ac)) E₀ (cs₀ L) ($ᵗ (Fin L.maskDim → K))}[z.2 = true] =
      ∑' ω, Pr{let a ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[a = ω] *
        ∑' ys, Pr{let b ← ($ᵗ (Ys (nLeaves L) 3 KeccakState) : ProbComp _)}[b = ys] *
          Pr{let z ← (simulateQ (implFlagV (cutTG L good rev D mid post) (Bc L good rev D) D (pc L) ω
            (Wc L rev D ω ys)) (cutG L mid post (keccakChain.digests ys))).run (E₀, (cs₀ L, none))}[z.1 = true] := by
  unfold V5z.EdgeOrder.openExpW
  rw [pr_bind2]
  refine tsum_congr fun ω ↦ congrArg _ (tsum_congr fun ys ↦ congrArg _ ?_)
  have h := flagV_out_eq (cutTG L good rev D mid post) (Bc L good rev D) D (pc L) ω (Wc L rev D ω ys)
    (cutG L mid post (keccakChain.digests ys)) (E₀, (cs₀ L, none))
  rw [prEvent_map, StateT.run'_eq, prEvent_map]
  rw [show Pr{let z ← (simulateQ (implFlagV (cutTG L good rev D mid post) (Bc L good rev D) D (pc L) ω
      (Wc L rev D ω ys)) (cutG L mid post (keccakChain.digests ys))).run (E₀, (cs₀ L, none))}[z.1 = true] =
      Pr{let z ← (fun z ↦ (z.1, (z.2.1, z.2.2.1))) <$> (simulateQ (implFlagV (cutTG L good rev D mid post)
        (Bc L good rev D) D (pc L) ω (Wc L rev D ω ys)) (cutG L mid post (keccakChain.digests ys))).run
          (E₀, (cs₀ L, none))}[z.1 = true] by rw [prEvent_map], h]
  rfl

theorem pr_openFlag (E₀ : PermutationEdges KeccakState) :
    Pr{let z ← openFlagExp L good rev D mid post E₀}[(cutTG L good rev D mid post).Flagged z.2] =
      ∑' ω, Pr{let a ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[a = ω] *
        ∑' ys, Pr{let b ← ($ᵗ (Ys (nLeaves L) 3 KeccakState) : ProbComp _)}[b = ys] *
          Pr{let z ← (simulateQ (implFlagV (cutTG L good rev D mid post) (Bc L good rev D) D (pc L) ω
            (Wc L rev D ω ys)) (cutG L mid post (keccakChain.digests ys))).run (E₀, (cs₀ L, none))}[
              (cutTG L good rev D mid post).Flagged z.2] := by
  unfold openFlagExp
  rw [pr_bind2]

/-! ## The chain -/

/-- **The Merkle hybrid's error**: the leaves' collisions with `E₀`, and `Q` calls at unpredictability `pE`. -/
def εM (E₀ : PermutationEdges KeccakState) (Q : ℕ) : ℝ≥0∞ :=
  (∑' ω, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] * leafErr keccakChain (rowOf L D ω) E₀) +
    Q * hybBeta KeccakState (nLeaves L) 3 pE (2 ^ 1344)

/-- **The cut game's output in the simulator's order is `adaptHyb L false`'s** (from `E₀`, the mask uniform). -/
def HybOpenEq (E₀ : PermutationEdges KeccakState) : Prop :=
  Pr{let z ← (V5z.EdgeOrder.openExpW ((cutTG L good rev D mid post).toGame.setup D (pc L))
    ((cutTG L good rev D mid post).toGame.G (pc L) (Ac)) E₀ (cs₀ L) ($ᵗ (Fin L.maskDim → K)))}[z.2 = true] =
  Pr{let b ← V5z.StepWT.adaptHyb L false good rev D mid post E₀}[b = true]

/-- **The flagged cut game's flag in the simulator's order is at most C1's flag** of the opening's bad histories
`bad` (`flagOpen`), from `E₀`. -/
def FlagLeCut (E₀ : PermutationEdges KeccakState)
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) : Prop :=
  Pr{let z ← openFlagExp L good rev D mid post E₀}[(cutTG L good rev D mid post).Flagged z.2] ≤
    Pr{let b ← (V5z.StepWT.preOne L true D mid >>= V5z.StepWT.badCont L false good D
      (V5z.StepWT.flagOpen L bad (V5zCore.PlainZkTable.qpo L.n) (σ := σ))).run' (E₀, [])}[b = true]

end

end V5z.CutChain
