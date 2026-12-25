-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Flock.Keccak.Rec3

@[expose] public section

/-!
# The Keccak-f block's Flock bad sets' sizes

`dBoundK_le`: every bad set size `dBoundK κ j i` of the bad family `kBad F κ` is at most `15`.
-/

namespace UniKeccakSound.KF

open UniSound hiding rd
open UniStatement LeanVM.Parameters Finset
open scoped ENNReal

variable (F : KeccakVm.KeccakFlockSpec)

/-! ## The bad sets' sizes -/

/-- Every bad set size `dBoundK κ j i` is at most `15`. -/
theorem dBoundK_le (κ j i : ℕ) : dBoundK κ j i ≤ 15 := by
  unfold dBoundK
  split_ifs <;> omega

end UniKeccakSound.KF

end
