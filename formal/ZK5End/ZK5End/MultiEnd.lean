-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: v5z is zero knowledge over plain WHIR for several proofs under one permutation, given `WiringCheck5`.
import ZK5End.MultiBound
import ZK5End.MultiFlag

/-!
# Zero knowledge for several proofs

**`V5z.zeroKnowledge_multi`**: given `WiringCheck5`, `ZeroKnowledgeMulti5 (realPcs …) simS₀ simulator5 progOracle
ζMulti`: for every distinguisher interleaving at most `Q` calls of `π`, `π⁻¹` with at most `k` proof requests,

  `ζMulti k Q = k · ((N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-108)`, `N = 2 Q + k · 2^32 ≤ 2^64`

(`1` otherwise). `zeroKnowledgeMulti_of_flag` (`ZK5End.MultiBound`) at one simulated proof's bad-programming bound
`βcall N Csim` (`ZK5End.MultiFlag`: `flag_call_le`, `βcall_le`, at most `2^-300` for `N ≤ 2^127`).
-/

namespace V5z.Multi

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open V5z.Assemble (hw inv_two_pow hw_le two_pow_mul_hw')
open scoped ENNReal

set_option autoImplicit false

noncomputable section

theorem βcall_Csim_le (N : ℕ) (hN : N ≤ 2 ^ 127) : βcall N Csim ≤ hw ^ 300 := by
  have hC : Csim < 2 ^ 31 := Csim_lt
  have h := βcall_le N Csim (by omega)
  rw [inv_two_pow] at h
  refine h.trans ?_
  have : ((N + Csim : ℕ) : ℝ≥0∞) + 2 ^ 32 ≤ 2 ^ 130 := by
    have : N + Csim + 2 ^ 32 ≤ 2 ^ 130 := by omega
    exact_mod_cast this
  calc _ ≤ 2 ^ 130 * hw ^ (350 + 130) := mul_le_mul' this le_rfl
    _ = hw ^ 350 := two_pow_mul_hw' 350 130
    _ ≤ hw ^ 300 := hw_le (by norm_num)

end

end V5z.Multi

namespace V5z

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol PcsQuotient PcsQuotient5 V5zCore Common
open V5z.Multi

/-- **v5z is zero knowledge over plain WHIR for several proofs under one permutation**, given `WiringCheck5`. -/
theorem zeroKnowledge_multi [SampleableType (Fin wLayout.maskDim → K)] [SampleableType (Fin tLayout.maskDim → K)]
    [Fintype Digest] (hW : C5.WiringCheck5) :
    ZeroKnowledgeMulti5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle ζMulti :=
  zeroKnowledgeMulti_of_flag hW (fun N ↦ βcall N Csim)
    (fun N _ stmt s g hg hL ↦ flag_call_le stmt s g hg N Csim hL (costPi_simFree stmt))
    (fun N hN ↦ βcall_Csim_le N hN)

end V5z

/-- info: 'V5z.zeroKnowledge_multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.zeroKnowledge_multi
