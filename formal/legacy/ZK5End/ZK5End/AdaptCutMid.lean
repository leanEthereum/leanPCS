-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): the reductions composed, at `W` and `T`; the opening's calls are
-- `E2ECompleteness`'s count (`cost_proveClaimWithH`, `PlainZkTable.qpo`).
import ZK5End.AdaptCutFrozen
import ZK5End.GoodPoints
import ZK5End.SurjZ

/-!
# C1 ≈ C2: `cutSwap_of_rel`, `cutSwap_W`, `cutSwap_T`

The middle step of `CutCore` (`adaptHyb L false ≈ adaptHyb L true`) from Lemma 2 along the frozen opening on the
answer's fibres (`FrozenRel`), at the bad histories `bad` and the fallback table `t₀`:

`Within C1 C2 (Pr[flag₀] + Pr[flag₁] + Pr[¬ Surj z])`

`Pr[flagᵢ]` the probability, after the simulated prefix, that the opening of a kept claim in the hybrid `i` (C1's
real table, C2's fake one) has a bad prefix of answers (`badCont i … (flagOpen L bad (qpo L.n))`), `Pr[¬ Surj z]` the
commitment's point's (`SurjZ`: `3 · 2^-128 + εzW Qpre` at `W`, `+ εzT Qpre` at `T`). The masks are invisible at the
deployed good points (`goodW`, `goodT`, `GoodPoints`); the opening makes at most `qpo L.n` calls
(`queryCost_openC`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable (L : V5zCore.Layout)

open LeanVM.Protocol.Compile.Rom (implH implF) in
open V5zCore.PlainZkTable (implP queryCost_implP qpo blk) in
/-- **The opening makes at most `qpo L.n` calls of `π`**, its claim of at most `L.n` coordinates. -/
theorem queryCost_openC (w : SimPre) (c : Commitment) (claim : Claim) (t : Array K)
    (hv : claim.point.length ≤ L.n) : QueryCostAtMost (openC L w c claim t) (fun _ ↦ 1) (qpo L.n) := by
  unfold openC
  rw [E2ECompleteness.Pcs.proveClaimWith_eqH, show keccak256With callS = implH implP from rfl,
    show callS = implF implP from rfl, ← E2ECompleteness.Pcs.simulateQ_proveClaimWithH]
  exact Common.isWeightBound_simulateQ implP LeanVM.Rpm.hashBlocks (fun _ ↦ 1) queryCost_implP
    (E2ECompleteness.Pcs.Cost.cost_proveClaimWithH nonceFuel _ t c claim L.n (blk L.n) hv
      (by unfold blk; omega))

/-- **C1 ≈ C2 from Lemma 2 along the frozen opening.** -/
theorem cutSwap_of_rel (good : List E → Prop) (hvis : MasksInvisibleAt L good) (rev : RevF L) {σ : Type}
    (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (t₀ : Array K)
    (hR : FrozenRel L good rev D bad t₀) (E₀ : Edges) :
    Within (adaptHyb L false good rev D mid post E₀) (adaptHyb L true good rev D mid post E₀)
      (Pr{let b ← (preOne L true D mid >>=
          badCont L false good D (flagOpen L bad (V5zCore.PlainZkTable.qpo L.n) (σ := σ))).run' (E₀, [])}[b = true] +
        Pr{let b ← (preOne L true D mid >>=
          badCont L true good D (flagOpen L bad (V5zCore.PlainZkTable.qpo L.n) (σ := σ))).run' (E₀, [])}[b = true] +
        Pr{let ws ← (simCommitPre L.n).run (E₀, [])}[surjB L ws.1.z = false]) :=
  cutSwap_of_static L good hvis rev D mid post _
    (staticSwap_of_rel L good rev D post bad t₀ _ (fun w c claim t hv ↦ queryCost_openC L w c claim t hv) hR) E₀

/-- **C1 ≈ C2, the commitment's point bounded.** -/
theorem cutSwap_of_rel_le (good : List E → Prop) (hvis : MasksInvisibleAt L good) (rev : RevF L) {σ : Type}
    (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (t₀ : Array K)
    (hR : FrozenRel L good rev D bad t₀) (E₀ : Edges) (εz : ℝ≥0∞)
    (hz : Pr{let ws ← (simCommitPre L.n).run (E₀, [])}[surjB L ws.1.z = false] ≤ εz) :
    Within (adaptHyb L false good rev D mid post E₀) (adaptHyb L true good rev D mid post E₀)
      (Pr{let b ← (preOne L true D mid >>=
          badCont L false good D (flagOpen L bad (V5zCore.PlainZkTable.qpo L.n) (σ := σ))).run' (E₀, [])}[b = true] +
        Pr{let b ← (preOne L true D mid >>=
          badCont L true good D (flagOpen L bad (V5zCore.PlainZkTable.qpo L.n) (σ := σ))).run' (E₀, [])}[b = true] +
        εz) := by
  have h := cutSwap_of_rel L good hvis rev D mid post bad t₀ hR E₀
  exact ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩

/-- **C1 ≈ C2 at `W`**, the deployed good points, from `E₀` of at most `Qpre` edges. -/
theorem cutSwap_W (rev : RevF wLayout) {σ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (t₀ : Array K)
    (hR : FrozenRel wLayout goodW rev D bad t₀) (E₀ : Edges) (Qpre : ℕ) (hE : E₀.length ≤ Qpre) :
    Within (adaptHyb wLayout false goodW rev D mid post E₀) (adaptHyb wLayout true goodW rev D mid post E₀)
      (Pr{let b ← (preOne wLayout true D mid >>= badCont wLayout false goodW D
          (flagOpen wLayout bad (V5zCore.PlainZkTable.qpo wLayout.n) (σ := σ))).run' (E₀, [])}[b = true] +
        Pr{let b ← (preOne wLayout true D mid >>= badCont wLayout true goodW D
          (flagOpen wLayout bad (V5zCore.PlainZkTable.qpo wLayout.n) (σ := σ))).run' (E₀, [])}[b = true] +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW Qpre)) :=
  cutSwap_of_rel_le wLayout goodW masksInvisibleAt_W rev D mid post bad t₀ hR E₀ _ (prSurjZ_W E₀ Qpre hE)

/-- **C1 ≈ C2 at `T`**, the deployed good points, from `E₀` of at most `Qpre` edges. -/
theorem cutSwap_T (rev : RevF tLayout) {σ : Type} (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (t₀ : Array K)
    (hR : FrozenRel tLayout goodT rev D bad t₀) (E₀ : Edges) (Qpre : ℕ) (hE : E₀.length ≤ Qpre) :
    Within (adaptHyb tLayout false goodT rev D mid post E₀) (adaptHyb tLayout true goodT rev D mid post E₀)
      (Pr{let b ← (preOne tLayout true D mid >>= badCont tLayout false goodT D
          (flagOpen tLayout bad (V5zCore.PlainZkTable.qpo tLayout.n) (σ := σ))).run' (E₀, [])}[b = true] +
        Pr{let b ← (preOne tLayout true D mid >>= badCont tLayout true goodT D
          (flagOpen tLayout bad (V5zCore.PlainZkTable.qpo tLayout.n) (σ := σ))).run' (E₀, [])}[b = true] +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT Qpre)) :=
  cutSwap_of_rel_le tLayout goodT masksInvisibleAt_T rev D mid post bad t₀ hR E₀ _ (prSurjZ_T E₀ Qpre hE)

end

end V5z.StepWT

/-- info: 'V5z.StepWT.cutSwap_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwap_W

/-- info: 'V5z.StepWT.cutSwap_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwap_T
