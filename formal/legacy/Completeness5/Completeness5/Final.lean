-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q): v5z's completeness assembled, in the style of
-- `E2ECompleteness/PcsDone.lean` (leanerVM `mumbai` 6175f1a0, MIT OR Apache-2.0: `rpmError`, `DuplexVm`,
-- `hashBlocks`).
import Completeness5.End5
import Completeness5.Experiment5
import Completeness5.Staging5
import Completeness5.Duplex5
import Completeness5.Cost5
import Completeness5.Grinding5
import Completeness5.BadS
import Completeness5.HonestH
import Completeness5.ReadT
import Completeness5.Scalars
import Completeness5.ReadW
import Completeness5.HonestQ5
import Completeness5.HonestClaims
import Soundness5.Security
import Soundness5.SigmaEq

/-!
# v5z's completeness, end to end

**`completeness5_of`**: `Completeness5 deltaV5` from the evaluated check `WiringCheck5` (`lake exe membership-v5z-wiring-check`), Soundness5's `PaddedSigmaAgree`
and the honest algebra's remaining pieces (`HonestIface`, `ValsIface`,
`ReadWIface`, `ReadIndexIface`), with

  `deltaV5 = (2^24 + 4) / 2^192 + (5 · 2^23 + 12) / 2^192 + 2^-256 + 2^-304 + (2^48)² / 2^508`:

the degenerate `α` (the labels, the `b` correction's two roots, `σ_u(0)`, `σ_v(0)`), the degenerate `s` (a vanishing
denominator of the reduction), the chain's repeated state, the three openings' proofs of work, the random
permutation against two random oracles.
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Rpm LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient
open scoped ENNReal

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder PcsQuotient5.membership5 PcsQuotient5.circuitV5c

namespace PcsQuotient5

open C5

/-- **v5z's completeness error.** -/
noncomputable def deltaV5 : ℝ≥0∞ :=
  ((2 ^ 24 + 4 : ℕ) : ℝ≥0∞) / 2 ^ 192 + ((5 * 2 ^ 23 + 12 : ℕ) : ℝ≥0∞) / 2 ^ 192 + 1 / 2 ^ 256 +
    ((2 : ℝ≥0∞)⁻¹ ^ 304 + (2 : ℝ≥0∞)⁻¹ ^ 144) + rpmError (2 ^ 48)

/-- The experiment, coins first, staged. -/
theorem experiment_staged5 (stmt : Statement) (w : Secret) :
    completenessExperiment5 stmt w =ᵈ ((coins5Of <$> rawDist5) >>= fun c ↦ (fun z ↦ z.1) <$>
      (simulateQ keccakCallsOverRandomPermutation (stagedRun5 stmt w c)).run' []) := by
  refine (completenessExperiment5_eq_expH stmt w).trans ?_
  rw [bind_map_left]
  have e : (fun c ↦ (simulateQ keccakCallsOverRandomPermutation (expH5 stmt w (coins5Of c))).run' []) =
      fun c ↦ (fun z ↦ z.1) <$>
        (simulateQ keccakCallsOverRandomPermutation (stagedRun5 stmt w (coins5Of c))).run' [] := by
    funext c
    rw [expH5_eq_staged, simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map, Functor.map_map,
      Functor.map_map]
  rw [e]

/-- **v5z's completeness**, from the evaluated checks and the honest algebra's pieces. -/
theorem completeness5_of (hW : WiringCheck5) (hPS : PaddedSigmaAgree) (hH : HonestIface) (hV : ValsIface)
    (hRW : ReadWIface) (hRX : ReadIndexIface) : Completeness5 deltaV5 := by
  have hI : IndexIface := indexIface_of (paddedSigmaAgrees_of hPS)
  have hHC : HonestClaims5 alphaBad (badS alphaBad) :=
    honestClaims5_of hI hH scalarIface hV hRW hRX readTIface alphaBad (not_badAlpha hW)
  have hrej := rejectGood5_of_honest (fun stmt w coins ↦ hcost_deployed5 stmt w coins) hHC
  have hdens : ((alphaBad.card : ℕ) : ℝ≥0∞) / 2 ^ 192 + ((5 * 2 ^ 23 + 12 : ℕ) : ℝ≥0∞) / 2 ^ 192 ≤
      ((2 ^ 24 + 4 : ℕ) : ℝ≥0∞) / 2 ^ 192 + ((5 * 2 ^ 23 + 12 : ℕ) : ℝ≥0∞) / 2 ^ 192 := by
    gcongr
    exact_mod_cast card_alphaBad_le hW
  unfold deltaV5
  refine completeness5_of_stagedV fun stmt w hrel ↦
    ⟨deployed5 stmt w (coins5Of <$> rawDist5) alphaBad (badS alphaBad) (5 * 2 ^ 23 + 12),
      deployed5_holds (experiment_staged5 stmt w) (fun c ↦ duplexVm_stagedRun5 stmt w c)
        (fun c ↦ hcost_deployed5 stmt w c) card_badS_le hdens (fun c ↦ hrej stmt w hrel c)⟩

/-- **The completeness error is below `2^-143`**: `(7 · 2^23 + 19) / 2^192 ≤ 2^-166` for the degenerate challenges
and the rest, and `2^-144` for the conic's third challenge (`εT5`: charged per query, see `Grinding5.lean`). -/
theorem deltaV5_le : deltaV5 ≤ (2 : ℝ≥0∞)⁻¹ ^ 143 := by
  set c : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ 192 with hc
  have hdiv : ∀ x : ℝ≥0∞, x / 2 ^ 192 = x * c := fun x ↦ by rw [div_eq_mul_inv, ENNReal.inv_pow]
  have h0 : (1 : ℝ≥0∞) / 2 ^ 256 ≤ c := by
    rw [hc, one_div, ENNReal.inv_pow]
    exact E2ECompleteness.inv_pow_le_inv_pow (by norm_num)
  have h2 : (2 : ℝ≥0∞)⁻¹ ^ 304 ≤ c := E2ECompleteness.inv_pow_le_inv_pow (by norm_num)
  have h3 : rpmError (2 ^ 48) ≤ c := by
    calc rpmError (2 ^ 48) = 2 ^ (48 * 2) * (2 : ℝ≥0∞)⁻¹ ^ (412 + 48 * 2) := by
          rw [rpmError, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ENNReal.div_eq_inv_mul,
            ← ENNReal.inv_pow, mul_comm]
      _ = (2 : ℝ≥0∞)⁻¹ ^ 412 := E2ECompleteness.two_pow_mul_inv_pow _ 412
      _ ≤ c := E2ECompleteness.inv_pow_le_inv_pow (by norm_num)
  have h166 : ((7 * 2 ^ 23 + 19 : ℕ) : ℝ≥0∞) * c ≤ (2 : ℝ≥0∞)⁻¹ ^ 166 := by
    calc _ ≤ (2 ^ 26 : ℝ≥0∞) * c := by gcongr; exact_mod_cast (by norm_num : 7 * 2 ^ 23 + 19 ≤ 2 ^ 26)
      _ = (2 : ℝ≥0∞)⁻¹ ^ 166 := by rw [hc]; exact E2ECompleteness.two_pow_mul_inv_pow 26 166
  have h144 : (2 : ℝ≥0∞)⁻¹ ^ 144 + (2 : ℝ≥0∞)⁻¹ ^ 144 = (2 : ℝ≥0∞)⁻¹ ^ 143 := by
    rw [← two_mul, pow_succ' _ 143, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have h166' : (2 : ℝ≥0∞)⁻¹ ^ 166 ≤ (2 : ℝ≥0∞)⁻¹ ^ 144 := E2ECompleteness.inv_pow_le_inv_pow (by norm_num)
  unfold deltaV5
  rw [hdiv, hdiv]
  calc _ ≤ ((2 ^ 24 + 4 : ℕ) : ℝ≥0∞) * c + ((5 * 2 ^ 23 + 12 : ℕ) : ℝ≥0∞) * c + c + (c + (2 : ℝ≥0∞)⁻¹ ^ 144) + c :=
        add_le_add (add_le_add (add_le_add le_rfl h0) (add_le_add h2 le_rfl)) h3
    _ = ((7 * 2 ^ 23 + 19 : ℕ) : ℝ≥0∞) * c + (2 : ℝ≥0∞)⁻¹ ^ 144 := by push_cast; ring
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 144 + (2 : ℝ≥0∞)⁻¹ ^ 144 := by
        rw [add_comm]; exact add_le_add le_rfl (h166.trans h166')
    _ = (2 : ℝ≥0∞)⁻¹ ^ 143 := h144

/-- **v5z's completeness, end to end**: the honest prover is rejected with probability at most `2^-166`, given the
evaluated check on the deployed index (`WiringCheck5`, `lake exe membership-v5z-wiring-check`); the two padded
wirings agree by Soundness5's kernel proof (`paddedSigma_agree`). -/
theorem completeness5_end (hW : WiringCheck5) : Completeness5 ((2 : ℝ≥0∞)⁻¹ ^ 143) := by
  have hPS : PaddedSigmaAgree := paddedSigma_agree
  have hI : IndexIface := indexIface_of (paddedSigmaAgrees_of hPS)
  have hH : HonestIface := honestIface_of cellsIface hI (hIface_of cellsIface hI) scalarIface.2.1
  intro stmt w hrel
  exact (completeness5_of hW hPS hH valsIface readWIface readIndexIface stmt w hrel).trans deltaV5_le

/-- **The honest tables satisfy the claims off `alphaBad` and `badS alphaBad`**, given only `WiringCheck5`. -/
theorem honestClaims5_end (hW : WiringCheck5) : HonestClaims5 alphaBad (badS alphaBad) :=
  honestClaims5_deployed hW (honestIface_of cellsIface indexIface (hIface_of cellsIface indexIface) scalarIface.2.1)

/-! ## The setup and the verifier are Soundness5's -/

/-- info: 'PcsQuotient5.completeness5_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completeness5_of

/-- info: 'PcsQuotient5.completeness5_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completeness5_end

/-- info: 'PcsQuotient5.deltaV5_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deltaV5_le

/-- info: 'PcsQuotient5.honestClaims5_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms honestClaims5_end

end PcsQuotient5
