-- Ported from `b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/Flock/Instance.lean`: leanVM module style,
-- imports renamed; the interface instances (`kFlockSoundMain`, `kFlockSoundRec3` and their `err`, `good`,
-- `nv`, `nSteps` lemmas, over the legacy channel programs) are not ported; the rest unchanged.
-- Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Follows `formal/FlockSound/FlockSoundUni/Instance.lean`
-- and `Rec3Instance.lean` for the Keccak verifier's Flock phase.
module

public import Pi1.Flock.Keccak.Rec3

@[expose] public section

/-!
# The Keccak-f block's Flock rounds' errors

For the bad families `kBad F κ` (main line, sizes `dBoundK κ`, catching: `catchesK`) and `kBad3 F κ` (π1-rec3,
sizes `dBound3K κ`, Kronecker for the squares' challenge: `2^(7 + κ) − 1`, catching: `catches3K`): each round's sizes
summed, at most `max(7 + κ, 90)` (`sum_dBoundK_le`) and `2^(7 + κ) + 90` (`sum_dBound3K_le`).
-/

namespace UniKeccakSound.KF

open UniSound hiding rd
open UniStatement LeanVM.Parameters Finset
open scoped ENNReal

variable (F : KeccakVm.KeccakFlockSpec)

/-! ## The rounds' errors -/

theorem dBoundK_le (κ j i : ℕ) : dBoundK κ j i ≤ 15 := by
  unfold dBoundK
  split_ifs <;> omega

/-! ## Flock's result, and the Fiat–Shamir layer's sizes -/

end UniKeccakSound.KF

end

