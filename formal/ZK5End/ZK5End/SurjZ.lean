-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s steps C1 ≈ C2 and C2 ≈ C3): the out-of-domain point of a simulated commitment run
-- from any edges, by `PhaseGoodBound`'s tracked spine (`badB_simPreF`) and `PhaseGoodIdeal`'s ideal run
-- (`IdealLe.simPre`), generalised from no edge to `E₀`.
import ZK5End.AdaptCutStatic
import ZK5End.PhaseGoodBound
import ZK5End.MaskUniform

/-!
# The simulated commitment's out-of-domain point: `prSurjZ_W`, `prSurjZ_T`

`simCommitPre μ` (the tree over fresh level-0 chain answers, its root, the out-of-domain point `z` from the root),
run from edges `E₀` and no programmed edge, is the real run of `simPreF μ` (`simCommitPre_run_eq`: `progOracle`
with no programmed edge is the lazily sampled permutation, `prog_run_eq_edge`). There the tree's right spine is
tracked, each spine input injective in a fresh value, so the root is a fresh permutation output and the
out-of-domain point's inputs are new but with probability `εz μ |E₀|` (`badB_simPreF`, from any state: the edges
`E₀` only enter the count `L = |E₀| + 2^height μ + μ`); in the ideal run `z` is `μ` independent uniform elements
(`IdealLe.simPre`). So (**`prEvent_simCommitPre_le`**) every event `R` of `z` has

  `Pr[R z] ≤ Pr_{z ← iidE μ}[R z] + εz μ Qpre`,  `εz μ Qpre = (height μ + μ) · δq (Qpre + 2^height μ + μ)`

for `|E₀| ≤ Qpre`, `δq L = L · 2^-192 + L / |KeccakState|` (`εz_le`: at most `2 (height μ + μ) L · 2^-192`).

* At `W` (`μ = 26`, `height = 21`): **`prSurjZ_W`**, `Pr[surjB wLayout z = false] ≤ 3 · 2^-128 + εzW Qpre`,
  `εzW Qpre = 47 · δq (Qpre + 2^21 + 26) ≤ (Qpre + 2^22) · 2^-185` (`εzW_le`); **`prNotGW_W`** the same for `¬ GW z`.
* At `T` (`μ = 28`, `height = 23`): **`prSurjZ_T`**, `Pr[surjB tLayout z = false] ≤ 3 · 2^-128 + εzT Qpre`,
  `εzT Qpre = 51 · δq (Qpre + 2^23 + 28) ≤ (Qpre + 2^24) · 2^-185` (`εzT_le`); **`prNotGT_T`** the same for `¬ GT z`.

`GW z → Surj wLayout z`, `GT z → Surj tLayout z` (`MaskUniformAlg`'s `ansW_surjective`, `ansT_surjective`) and
`Pr[¬ GW] , Pr[¬ GT] ≤ 3 · 2^-128` at uniform points (`prEvent_not_GW`, `prEvent_not_GT`). The term is
`cutSwap_of_static`'s (`within_of_fib` at `GZ = surjB L`, from `(E₀, [])`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### A simulated commitment from any edges -/

/-- **The out-of-domain point's freshness cost** of a simulated commitment of `2^μ` words run from at most `Qpre`
edges: the tree's right spine (`height μ` tracked calls) and the point (`μ`), each `δq` of the edges' count. -/
def εz (μ Qpre : ℕ) : ℝ≥0∞ := (height μ + μ) * δq (Qpre + 2 ^ height μ + μ)

/-- **`simCommitPre` from edges `E₀` and no programmed edge** is the real run of `simPreF`. -/
theorem simCommitPre_run_eq (μ : ℕ) (E₀ : Edges) :
    (simCommitPre μ).run (E₀, []) = (interpR (simPreF (A := PermutationEdges KeccakState) μ)).run (E₀, []) := by
  rw [← simQ_simPreOC_prog, prog_run_eq_edge, interpR_simPreF]

/-- **An event of the simulated commitment's out-of-domain point**, from at most `Qpre` edges: its mass at
uniform points plus `εz μ Qpre`. -/
theorem prEvent_simCommitPre_le (μ : ℕ) (hh : 1 ≤ height μ) (hn : μ ≤ 256) (R : List E → Prop) {ε : ℝ≥0∞}
    (hR : Pr{let z ← iidE μ}[R z] ≤ ε) (E₀ : Edges) {Qpre : ℕ} (hE : E₀.length ≤ Qpre) :
    Pr{let ws ← (simCommitPre μ).run (E₀, [])}[R ws.1.z] ≤ ε + εz μ Qpre := by
  rw [simCommitPre_run_eq]
  refine ((close (simPreF (A := PermutationEdges KeccakState) μ) (E₀, [])).prEvent_le
    (fun o ↦ R o.1.z)).trans (add_le_add ?_ ?_)
  · have hI : IdealLe ((simPreF (A := PermutationEdges KeccakState) μ).bind FProg.ret)
        (fun o : SimPre ↦ R o.z) ε :=
      IdealLe.simPre μ FProg.ret R (fun _ _ _ _ h ↦ h) hR
    rw [Zk5FS.FProg.bind_ret'] at hI
    exact hI (E₀, [])
  · have hb := badB_simPreF (Qpre + 2 ^ height μ + μ) μ hh hn
      (FProg.ret (A := PermutationEdges KeccakState)) (E₀, [])
      (show E₀.length + 2 ^ height μ + μ ≤ Qpre + 2 ^ height μ + μ by omega) 0
      (fun p s' _ ↦ le_of_eq (badB_ret p s'))
    rw [Zk5FS.FProg.bind_ret', add_zero] at hb
    exact hb

/-! ### The cost, closed -/

theorem δq_le (L : ℕ) : δq L ≤ 2 * L * pmax := by
  rw [δq]
  calc (L : ℝ≥0∞) * pmax + L * nInv ≤ L * pmax + L * pmax := by gcongr; exact nInv_le_pmax
    _ = 2 * L * pmax := by ring

theorem εz_le (μ Qpre : ℕ) :
    εz μ Qpre ≤ 2 * (height μ + μ) * ((Qpre + 2 ^ height μ + μ : ℕ) : ℝ≥0∞) * pmax := by
  rw [εz]
  calc ((height μ : ℝ≥0∞) + μ) * δq (Qpre + 2 ^ height μ + μ)
      ≤ ((height μ : ℝ≥0∞) + μ) * (2 * ((Qpre + 2 ^ height μ + μ : ℕ) : ℝ≥0∞) * pmax) := by
        gcongr; exact δq_le _
    _ = _ := by ring

theorem pow7_mul_pmax : (2 : ℝ≥0∞) ^ 7 * pmax = ((2 : ℝ≥0∞) ^ 185)⁻¹ := by
  rw [pmax_eq, show (2 : ℝ≥0∞) ^ 192 = 2 ^ 7 * 2 ^ 185 by rw [← pow_add], ENNReal.mul_inv (by simp) (by simp),
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-! ### `W` and `T` -/

theorem height_26 : height 26 = 21 := rfl
theorem height_28 : height 28 = 23 := rfl

/-- **`W`'s out-of-domain cost**: `47 · δq (Qpre + 2^21 + 26)`. -/
def εzW (Qpre : ℕ) : ℝ≥0∞ := 47 * δq (Qpre + 2 ^ 21 + 26)

/-- **`T`'s out-of-domain cost**: `51 · δq (Qpre + 2^23 + 28)`. -/
def εzT (Qpre : ℕ) : ℝ≥0∞ := 51 * δq (Qpre + 2 ^ 23 + 28)

theorem εz_W (Qpre : ℕ) : εz wLayout.n Qpre = εzW Qpre := by
  rw [εz, εzW, show wLayout.n = 26 from rfl, height_26]
  norm_num

theorem εz_T (Qpre : ℕ) : εz tLayout.n Qpre = εzT Qpre := by
  rw [εz, εzT, show tLayout.n = 28 from rfl, height_28]
  norm_num

theorem εzW_le (Qpre : ℕ) : εzW Qpre ≤ ((Qpre : ℝ≥0∞) + 2 ^ 22) * ((2 : ℝ≥0∞) ^ 185)⁻¹ := by
  rw [← pow7_mul_pmax]
  have hc : ((47 * (2 * (Qpre + 2 ^ 21 + 26)) : ℕ) : ℝ≥0∞) ≤ ((2 ^ 7 * (Qpre + 2 ^ 22) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by norm_num; omega : 47 * (2 * (Qpre + 2 ^ 21 + 26)) ≤ 2 ^ 7 * (Qpre + 2 ^ 22))
  push_cast at hc
  calc εzW Qpre ≤ 47 * (2 * ((Qpre + 2 ^ 21 + 26 : ℕ) : ℝ≥0∞) * pmax) := by
        rw [εzW]; gcongr; exact δq_le _
    _ = (47 * (2 * ((Qpre : ℝ≥0∞) + 2 ^ 21 + 26))) * pmax := by push_cast; ring
    _ ≤ (2 ^ 7 * ((Qpre : ℝ≥0∞) + 2 ^ 22)) * pmax := by
        gcongr ?_ * _
        norm_num at hc ⊢; exact hc
    _ = ((Qpre : ℝ≥0∞) + 2 ^ 22) * (2 ^ 7 * pmax) := by ring

theorem εzT_le (Qpre : ℕ) : εzT Qpre ≤ ((Qpre : ℝ≥0∞) + 2 ^ 24) * ((2 : ℝ≥0∞) ^ 185)⁻¹ := by
  rw [← pow7_mul_pmax]
  have hc : ((51 * (2 * (Qpre + 2 ^ 23 + 28)) : ℕ) : ℝ≥0∞) ≤ ((2 ^ 7 * (Qpre + 2 ^ 24) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by norm_num; omega : 51 * (2 * (Qpre + 2 ^ 23 + 28)) ≤ 2 ^ 7 * (Qpre + 2 ^ 24))
  push_cast at hc
  calc εzT Qpre ≤ 51 * (2 * ((Qpre + 2 ^ 23 + 28 : ℕ) : ℝ≥0∞) * pmax) := by
        rw [εzT]; gcongr; exact δq_le _
    _ = (51 * (2 * ((Qpre : ℝ≥0∞) + 2 ^ 23 + 28))) * pmax := by push_cast; ring
    _ ≤ (2 ^ 7 * ((Qpre : ℝ≥0∞) + 2 ^ 24)) * pmax := by
        gcongr ?_ * _
        norm_num at hc ⊢; exact hc
    _ = ((Qpre : ℝ≥0∞) + 2 ^ 24) * (2 ^ 7 * pmax) := by ring

/-- At `GW`, `W`'s masks' answer map is onto (`Surj`). -/
theorem surjB_W_of_GW {z : List E} (hz : V5z.MaskUniform.GW z) : surjB wLayout z = true := by
  have hs : Surj wLayout z := fun e ↦ by
    obtain ⟨ρ, hρ⟩ := V5z.MaskUniform.ansW_surjective hz e
    exact ⟨ρ, (V5z.MaskUniform.ansLin_apply _ _ _).symm.trans hρ⟩
  simp only [surjB, decide_eq_true_eq]
  exact hs

/-- At `GT`, `T`'s masks' answer map is onto (`Surj`). -/
theorem surjB_T_of_GT {z : List E} (hz : V5z.MaskUniform.GT z) : surjB tLayout z = true := by
  have hs : Surj tLayout z := fun e ↦ by
    obtain ⟨ρ, hρ⟩ := V5z.MaskUniform.ansT_surjective hz e
    exact ⟨ρ, (V5z.MaskUniform.ansLin_apply _ _ _).symm.trans hρ⟩
  simp only [surjB, decide_eq_true_eq]
  exact hs

/-- **`W`'s simulated out-of-domain point is outside `GW`** with probability at most `3 · 2^-128 + εzW Qpre`, from
at most `Qpre` edges. -/
theorem prNotGW_W (E₀ : Edges) (Qpre : ℕ) (hE : E₀.length ≤ Qpre) :
    Pr{let ws ← (simCommitPre wLayout.n).run (E₀, [])}[¬ V5z.MaskUniform.GW ws.1.z] ≤
      3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW Qpre := by
  rw [← εz_W]
  exact prEvent_simCommitPre_le wLayout.n (by rw [show wLayout.n = 26 from rfl, height_26]; omega)
    (by show 26 ≤ 256; omega) _ V5z.MaskUniform.prEvent_not_GW E₀ hE

/-- **`T`'s simulated out-of-domain point is outside `GT`** with probability at most `3 · 2^-128 + εzT Qpre`, from
at most `Qpre` edges. -/
theorem prNotGT_T (E₀ : Edges) (Qpre : ℕ) (hE : E₀.length ≤ Qpre) :
    Pr{let ws ← (simCommitPre tLayout.n).run (E₀, [])}[¬ V5z.MaskUniform.GT ws.1.z] ≤
      3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT Qpre := by
  rw [← εz_T]
  exact prEvent_simCommitPre_le tLayout.n (by rw [show tLayout.n = 28 from rfl, height_28]; omega)
    (by show 28 ≤ 256; omega) _ V5z.MaskUniform.prEvent_not_GT E₀ hE

/-- **`W`'s simulated out-of-domain point is not `Surj`** with probability at most `3 · 2^-128 + εzW Qpre`, from at
most `Qpre` edges (`cutSwap_of_static`'s term at `wLayout`). -/
theorem prSurjZ_W (E₀ : Edges) (Qpre : ℕ) (hE : E₀.length ≤ Qpre) :
    Pr{let ws ← (simCommitPre wLayout.n).run (E₀, [])}[surjB wLayout ws.1.z = false] ≤
      3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW Qpre :=
  (prEvent_mono _ _ _ fun ws h hg ↦ by rw [surjB_W_of_GW hg] at h; exact Bool.noConfusion h).trans
    (prNotGW_W E₀ Qpre hE)

/-- **`T`'s simulated out-of-domain point is not `Surj`** with probability at most `3 · 2^-128 + εzT Qpre`, from at
most `Qpre` edges (`cutSwap_of_static`'s term at `tLayout`). -/
theorem prSurjZ_T (E₀ : Edges) (Qpre : ℕ) (hE : E₀.length ≤ Qpre) :
    Pr{let ws ← (simCommitPre tLayout.n).run (E₀, [])}[surjB tLayout ws.1.z = false] ≤
      3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT Qpre :=
  (prEvent_mono _ _ _ fun ws h hg ↦ by rw [surjB_T_of_GT hg] at h; exact Bool.noConfusion h).trans
    (prNotGT_T E₀ Qpre hE)

end

end V5z.StepWT

/-- info: 'V5z.StepWT.prEvent_simCommitPre_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.prEvent_simCommitPre_le

/-- info: 'V5z.StepWT.prSurjZ_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.prSurjZ_W

/-- info: 'V5z.StepWT.prSurjZ_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.prSurjZ_T

/-- info: 'V5z.StepWT.prNotGW_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.prNotGW_W

/-- info: 'V5z.StepWT.prNotGT_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.prNotGT_T

/-- info: 'V5z.StepWT.εzW_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.εzW_le

/-- info: 'V5z.StepWT.εzT_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.εzT_le
