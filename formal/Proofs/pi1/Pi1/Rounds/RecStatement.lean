-- Ported from b928045d:formal/legacy/UniStatement/UniStatement/Rec.lean: its pure part (`FsShape`, `narrowE`, `squares`,
-- `cantorBeta1`, `pairPoint`, `wideMax`), on `KeccakVmProofs.UniStatement.Basic`; its channel programs (the
-- legacy channel's draws and sumchecks) are not ported: π1's verifier is `Spec.Pi1`'s. Its origin, as the
-- legacy header gave it:
-- Part of this repository. Transcribed from `crates/leanvm/statement/src/transcript.rs` (`FsShape`, `squares`,
-- `NARROW_BITS`, `narrow`, `Channel::sample_narrow`, `sumcheck_drawn`, `cantor_beta1`, `pair_point`,
-- `pair_round_poly`, `sumcheck_pairs_drawn`), `flock_min.rs` (`zerocheck`'s draw) and
-- `crates/leanvm/univariate/src/verifier.rs` (`batch`'s rounds). MIT OR Apache-2.0; see AGENTS.md.
module

public import KeccakVmProofs.UniStatement.Basic

/-!
# π1's Fiat–Shamir shapes: the narrow challenges, the squares, the pairs' points

The pure functions of the legacy `UniStatement.Rec` the round-by-round argument reads (`SPEC-REC.md` §1.4).
-/

@[expose] public section

namespace UniStatement

open LeanVM.Parameters

/-- **`narrow(x)`**: the narrow challenge of a hash's challenge, its limb 2 cut to 32 bits. -/
def narrowE (x : E) : E := eNew (x.limb 0).lane (x.limb 1).lane ((x.limb 2).lane &&& 0xFFFFFFFF)

/-- **`squares(first, count)`**: `first, first², first⁴, …`, `count` terms, each the square of the one before. -/
def squares : E → ℕ → List E
  | _, 0 => []
  | x, n + 1 => x :: squares (x * x) n

/-- **`cantor_beta1()`**: `β_1` of the Cantor basis (`β_1² + β_1 = 1`, its low bit clear): `x^((2^64 − 1)/3)`, an
element of order 3, or it plus one, the one whose low bit is clear. -/
def cantorBeta1 : E :=
  let g := epow gen ((2 ^ 64 - 1) / 3)
  if (g.limb 0).lane &&& 1 = 0 then g else g + 1

end UniStatement

end
