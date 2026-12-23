-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `formal/SoundPcs/SoundPcs/{Tables,Trace,Final}.lean` of this repository (`listHi_choose_24`, `adm24`,
-- `δc_24`) to `W`'s size in v5c, `26` variables.
import SoundPcs.Final

/-!
# `W`'s size: `26` variables

`W` (`2^26` words, the `h, a` layout) is committed at `26` variables, inside WhirBridge's `15 ≤ n ≤ 28`: `adm26`; the
certified list at `26` variables, `C(L, 2) ≤ 2^26` (`listHi_choose_26`, by `decide +kernel`); so `δc 26 ≤ 2^-166`.
-/

namespace SoundPcs5

open LeanVM LeanVM.Protocol LeanVM.Parameters WhirBridge WhirBridge.Pcs

theorem adm26 : Whir.Admissible 26 logInvRate := admissible_v1 26 (by decide) (by decide)

/-- **The certified list at `26` variables**: `C(L, 2) ≤ 2^26`. -/
theorem listHi_choose_26 :
    (Whir.Params.certOf 26 logInvRate 0).listHi * ((Whir.Params.certOf 26 logInvRate 0).listHi - 1) / 2 ≤
      2 ^ 26 := by
  decide +kernel

/-- **At `n = 26`**: `C(L, 2) / 2^192 ≤ 2^-166`. -/
theorem δc_26 : δc 26 ≤ (2 : ENNReal)⁻¹ ^ 166 := by
  refine δc_le_of (k := 26) (by norm_num) ?_
  refine le_trans (Nat.choose_le_choose 2 (listMax_le_listHi adm26)) ?_
  rw [Nat.choose_two_right]
  exact listHi_choose_26

end SoundPcs5
