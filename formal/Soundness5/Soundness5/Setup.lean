-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `formal/EndToEnd/Soundness/PcsSetup.lean` of this repository (`wcol`, `colEval_wcol`,
-- `setupPcs_eq`) to v5z's index (the deployed half circuit's wiring table, `σ_u`'s then `σ_v`'s coefficients).
import Soundness5.VH
import Soundness.PcsSetup

/-!
# v5z's index commitment

* `wiringTable5_size`: the deployed half circuit's wiring table has `2^24` words (`σ_u`'s and `σ_v`'s `2^23`
  coefficients each), with no hypothesis;
* `wcol5`: that table as a column of `24` variables; **`colEval_wcol5`**: its polynomial is the table's;
* **`setupPcs_eq5`**: `SoundPcs`'s setup of `wcol5` is v5z's setup with Keccak-256 a call
  (`PcsKS5.VH.setupWithH5 callKeccak256`), its tree's root as bytes and its out-of-domain answer.
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 20000

open OracleSpec OracleComp

namespace PcsKS5

open QuotientRpm QuotientSecurity Compose ComposePcs LeanVM LeanVM.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile WhirBridge WhirBridge.Pcs SoundPcs
open PcsQuotient5 PcsKS

/-- **The index's table has `2^24` words.** -/
theorem wiringTable5_size : PcsBridge5.halfCircuit22.wiringTable5.size = 2 ^ 24 := by
  have hc : PcsBridge5.halfCircuit22.cellVars = 24 := rfl
  simp only [HalfCircuit.wiringTable5, HalfCircuit.sigmaCoeffs, HalfCircuit.sigmaVals, Array.size_append,
    Bridge.Ntt.coefficients_size, Array.size_ofFn, hc]
  norm_num

/-- **The index's table as a column** of `2^24` words. -/
def wcol5 : Column 24 := Bridge.Setup.columnOf 24 PcsBridge5.halfCircuit22.wiringTable5

theorem colFn_wcol5 (b : Fin 24 → Bool) :
    colFn wcol5 b = ofK (PcsBridge5.halfCircuit22.wiringTable5.getD (Completeness.idx b) 0) := by
  unfold colFn tabFn wcol5 Bridge.Setup.columnOf
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, LeanVM.Protocol.Whir.bitsEquiv_val, bitsToNat_eq_idx]

/-- **The column's polynomial is the table's**, at a point of `24` coordinates. -/
theorem colEval_wcol5 (z : List E) (hz : z.length = 24) :
    colEval wcol5 z = PcsQuotient.tableEval PcsBridge5.halfCircuit22.wiringTable5 z := by
  rw [colEval_eq_mle wcol5 z hz, tableEval_eq_mle_arr _ wiringTable5_size z hz]
  refine congrArg (fun f => mle f (fun k : Fin 24 => z.getD k 0)) (funext fun b => ?_)
  rw [colFn_wcol5]
  rfl

/-- **`SoundPcs`'s setup of the index's column is v5z's setup**, its tree's root as bytes and its out-of-domain
answer. -/
theorem setupPcs_eq5 :
    setupPcs wcol5 = (fun x : LeanVM.Prover.Tree × PcsQuotient.Commitment => (toB x.2.root, x.2.ood)) <$>
      PcsKS5.VH.setupWithH5 callKeccak256 := by
  unfold setupPcs PcsKS5.VH.setupWithH5 VH.commitmentWithH VH.commitWithH wiringSetup
  rw [Bridge.Setup.stackWordFast_eq_columnOf 24 PcsQuotient.logInvRate (by norm_num) (by norm_num)]
  simp only [bind_map_left, map_bind, map_pure]
  refine bind_congr fun t => ?_
  rw [show ofB (toB t.root) = t.root from LeanVM.Rpm.digestOfRpm_toRpm _, oodPointWithH_eq, oodPointM_eq]
  refine bind_congr_support _ _ _ fun z hz => ?_
  rw [colEval_wcol5 z (length_oodPointO hz)]

end PcsKS5
