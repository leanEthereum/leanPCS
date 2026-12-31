-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Basis

/-!
# v5p's half domain at `2^22` rows

The rows, cell numbers and labels are membership's for any wiring on these rows.
-/

@[expose] public section

namespace Plain

export Membership.F0 (point_injOn gammaH labelIndex_eq cellLabel_eq cellLabel_row bitsOf_two_mul R' row_mem rowE
  rowE_val rowIdx rowIdx_lt point_rowIdx rowIdx_rowE cellE idx idx_eq idx_lt idx_injective idx_row exists_idx
  label_eq_cellLabel)

end Plain

end
