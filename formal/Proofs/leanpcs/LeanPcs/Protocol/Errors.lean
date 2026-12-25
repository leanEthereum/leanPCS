/-
  LeanPcs.Protocol.Errors

  The cost of building Keccak-256 and Keccak-f[1600] from one random permutation (`rpmError`).
-/

module

public import Mathlib.Basic.ENNReal.Basic

/-!
# The random-permutation error

The proofs take Keccak-256 and Keccak-f[1600] two independent random functions; building both
functions from one random permutation costs `rpmError q` more, `q` the experiment's permutation
calls.
-/

namespace LeanPcs

open scoped ENNReal

@[expose] public section

/-- The cost of building Keccak-256 and Keccak-f[1600] from one random permutation rather than
taking them independent random functions, for an experiment of `q` permutation calls:
`q² / 2^508` (`LeanPcs.Common.transfer2_pow508`). -/
noncomputable def rpmError (q : ℕ) : ℝ≥0∞ := (q ^ 2 : ℝ≥0∞) / 2 ^ 508

end

end LeanPcs
