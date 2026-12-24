-- Ported from `b928045d:formal/legacy/FlockSound/FlockSoundUni/Link.lean`: leanVM module style,
-- imports renamed; its channel lemmas (`nextScalars_zero`, `nextScalars_two`) and the link's channel
-- equalities are not ported; the rest unchanged.
-- Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The verifier (`Flock.verifyDeferred`) is
-- `formal/UniStatement`'s, transcribed from `crates/leanvm/statement/src/flock_min.rs`.
module

public import Pi1.Flock.Uni.Shape
public import Pi1.Rounds.FlockStatement

@[expose] public section

/-!
# Flock's front as a chain program, and its code-level link

`Flock.verifyDeferred F (14 + κ) flockMain` (skip `3`, the slices sent, the ring map in tower order)
is the chain program `flockProg κ` (no root, no zero, no tail), whose `23 + κ` rounds are:

* `⟨false, 0, 3 + κ⟩`: the zerocheck point's `4 + κ` sampled coordinates `τ`;
* `⟨false, 8, 0⟩`: the skip's `8` coset values, then `z`;
* `11 + κ` × `⟨false, 2, 0⟩`: the zerocheck's rounds (two scalars, a challenge);
* `⟨false, 2, 0⟩`: `v_a`, `v_b` (the end of `zerocheck`), then `α` (drawn in `front`);
* `8` × `⟨false, 2, 0⟩`: the lincheck's rounds;
* `⟨false, 64, 5⟩`: the `64` slices, then the ring map's six challenges (`ringEnd`).

The result (`outOf`) is the code's, from the rounds' reads (`flockOut`: the zerocheck's and the
lincheck's sumchecks decoded, `decodeSC`; `Pending.new`; the tower target). **`flock_link`**
is the equation of channel programs, for every lawful monad and permutation.
-/

namespace FlockSound.Uni

open UniStatement UniSound LeanVM.Parameters LeanVM.Semantics

/-! ## The link -/

theorem length_fixedChallenges : Flock.fixedChallenges.length = 7 := rfl

end FlockSound.Uni

end
