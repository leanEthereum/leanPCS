/-
  LeanPcs.Protocol.Errors

  The exact errors of leanVM's knowledge soundness and completeness, which the proofs establish
  and the end statements (`Security/LeanVmSoundness.lean`) bound in bits.
-/

module

public import Mathlib.Basic.ENNReal.Basic

/-!
# The errors the proofs establish

With Keccak-256 and Keccak-f[1600] two independent random functions, the proofs bound knowledge
soundness by `soundnessErrorAS Q` (`LeanPcs.Protocol.LeanVMSoundAS`) and completeness by
`completenessError fuel`; building both functions from one random permutation costs `rpmError q`
more, `q` the experiment's permutation calls (at most `verifierPermCalls` for the verifier,
`completenessPermCalls fuel` for the honest prover and the verifier). The end statements bound the
sums: `LeanPcs.soundnessRpmAS_le_statement` (`LeanPcs.Protocol.LeanVMSoundAS`),
`LeanPcs.RpmVcv.completenessErrors_le`.
-/

namespace LeanPcs

open scoped ENNReal

@[expose] public section

/-- The cost of building Keccak-256 and Keccak-f[1600] from one random permutation rather than
taking them independent random functions, for an experiment of `q` permutation calls:
`q² / 2^508` (`Common.keccak256_transfer2`). -/
noncomputable def rpmError (q : ℕ) : ℝ≥0∞ := (q ^ 2 : ℝ≥0∞) / 2 ^ 508

/-! ## Completeness -/

end

end LeanPcs
