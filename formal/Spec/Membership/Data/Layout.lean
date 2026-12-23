module

public import Spec.Membership.Layout

/-!
# Membership: the pruned layouts' lanes (generated)

Written by `crates/membership/quotient/tests/lean_data.rs` (`write_membership_lean_data`; checked by
`membership_lean_data_is_current`): the shapes of `W`'s and `T`'s 64 lanes at `2^22` rows (`layout::w_lane_shapes`,
`layout::t_lane_shapes`; `W`'s last lane, which its commitment leaves out, zero). The Lean's own layouts are
these (`wLayout_eq`, `tLayout_eq`, by `decide`).
-/

@[expose] public section

namespace Spec.Membership.Data

/-- `W`'s lanes, `2^26` words. -/
def wLayout : MaskedLayout :=
  ⟨26, [.dense, .dense, .dense, .dense, .dense, .dense, .dense, .dense,
    .dense, (.sparse 19 0 4096), .dense, .zero, .dense, .zero, .dense, .zero,
    .dense, (.sparse 19 0 4096), .dense, .zero, .dense, .zero, .dense, .zero,
    .dense, .zero, .dense, .zero, .dense, .zero, .dense, .zero,
    .dense, (.sparse 19 0 4096), .dense, (.sparse 19 0 4096), .dense, (.sparse 19 0 4096), .dense, (.sparse 19 0 4096),
    .dense, .zero, .dense, .zero, .dense, .zero, .dense, .zero,
    .dense, .zero, .dense, .zero, .dense, .zero, .dense, .zero,
    .dense, .zero, .dense, .zero, .dense, .zero, .dense, .zero]⟩

/-- `T`'s lanes, `2^28` words. -/
def tLayout : MaskedLayout :=
  ⟨28, [.dense, .dense, .dense, .dense, .dense, .dense, .dense, .dense,
    .dense, (.sparse 20 0 4096), .dense, .zero, .dense, .zero, .dense, .zero,
    .dense, (.sparse 20 0 4096), .dense, .zero, .dense, .zero, .dense, .zero,
    .dense, .zero, .dense, .zero, .dense, .zero, .dense, .zero,
    .dense, (.sparse 20 0 4096), .dense, (.sparse 20 0 4096), .dense, (.sparse 20 0 4096), .dense, (.sparse 20 0 4096),
    .dense, .zero, .dense, .zero, .dense, .zero, .dense, .zero,
    (.sparse 20 0 4096), .zero, .zero, .zero, .zero, .zero, .zero, .zero,
    .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero]⟩

end Spec.Membership.Data

namespace Spec.Membership

/-- The Lean's `W` layout is the deployed one. -/
theorem wLayout_eq : wLayout = Data.wLayout := by decide

/-- The Lean's `T` layout is the deployed one. -/
theorem tLayout_eq : tLayout = Data.tLayout := by decide

/--
info: 'Spec.Membership.wLayout_eq' depends on axioms: [propext]
-/
#guard_msgs in #print axioms wLayout_eq

/--
info: 'Spec.Membership.tLayout_eq' depends on axioms: [propext]
-/
#guard_msgs in #print axioms tLayout_eq

end Spec.Membership

end
