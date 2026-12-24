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

/-- **The verifier's Fiat–Shamir shape** (`transcript::FsShape`): which runs of challenges are derived, how wide the
batch's challenges are, and how many variables a batch round takes. -/
inductive FsShape where
  /-- Every challenge drawn, one Keccak-256 each: the main line's. -/
  | main
  /-- π1-rec (the Rust's `Rec`; `rec` is the recursor's name here): `α` and Flock's zerocheck eq point after its
  seven fixed coordinates as successive squares. -/
  | rec1
  /-- π1-rec2: `rec`, and the batching sumcheck's challenges narrow (160 bits). -/
  | rec2
  /-- π1-rec3: `rec2` with the batching sumcheck two variables a round. -/
  | rec3
  /-- π1-rec4 (`docs/leanvm/univariate/SPEC.md` §14.4): `rec3` with the challenges no message separates drawn from
  one Keccak-f (`sampleWide`), the ring switch's map drawn after `C2`'s commitment. Its verifier is
  `UniKeccak.reduceWithK4`. -/
  | rec4
  deriving DecidableEq, Repr, Inhabited

/-- Whether the batch's challenges are narrow (`.rec2`, `.rec3`, `.rec4`). -/
def FsShape.narrow : FsShape → Bool
  | .rec2 | .rec3 | .rec4 => true
  | .main | .rec1 => false

/-- **`FsShape::wide`**: the challenges no message separates come from one wide draw (`sampleWide`; π1-rec4). -/
def FsShape.wide : FsShape → Bool
  | .rec4 => true
  | .main | .rec1 | .rec2 | .rec3 => false

/-- **`NARROW_BITS`**: a narrow challenge's bits, its top limb's low 32. -/
def narrowBits : ℕ := 160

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

/-- **`pair_point(z)`**: a pair's two coordinates at its challenge, `(y_0, y_1) = (z + β_1 y_1, z² + z)`, the
coordinate functionals of `V_2 = {0, 1, β_1, 1 + β_1}`. -/
def pairPoint (z : E) : List E :=
  let y1 := z * z + z
  [z + cantorBeta1 * y1, y1]

/-! ### The wide draw (`transcript::{keccak256_rate, challenge_at, wide_draw}`, π1-rec4) -/

/-- **`WIDE_MAX`**: the most challenges one wide draw gives, five of 24 bytes in the rate's bytes `8 .. 128`. -/
def wideMax : ℕ := 5

end UniStatement

end
