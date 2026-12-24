-- New here: `flushesAgree` by the kernel.
module

public import Pi1.Complete.Core.Rel.Values.Check
-- The tables' column names are strings, whose tests the kernel evaluates with the core string functions' bodies.
import all Init.Data.String.Basic
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.Repr
import all Init.Data.ToString.Basic

/-!
# The tables' flushes, by the kernel

`Core.Values.flushesAgree` (fork R2's evaluated check of the six tables' flushes) holds, by the kernel
(`flushesAgree_eq`), as `Phase/Count.lean`'s `readsAgree_eq`.
-/

@[expose] public section

namespace Pi1.Complete.Glue

set_option maxRecDepth 100000 in
/-- **The tables' flushes as the readings need** (`Core.Values.flushesAgree`, evaluated by the kernel). -/
theorem flushesAgree_eq : Core.Values.flushesAgree = true := by decide +kernel

end Pi1.Complete.Glue

end

/-- info: 'Pi1.Complete.Glue.flushesAgree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.flushesAgree_eq
