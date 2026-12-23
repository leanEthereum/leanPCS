-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Code.Rounds
-- The tables' column names are strings (`SHA3`'s built with `s!`); the kernel evaluates their tests with core's bodies.
import all Init.Data.String.Basic
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.Repr
import all Init.Data.ToString.Basic

/-!
# The values at `t`, counted

**`valuesCount_eq`**: `valuesCount = 118` (`tableReadsE` of the six tables `10, 13, 6, 13, 13, 56`, then the memory's
three values, the bytecode's two, the heap's value and the constraint quotient's), by the kernel.
-/

@[expose] public section

namespace Pi1.Sound.Code

open Spec Spec.Pi1 Spec.KeccakVm

/-- **The values at `t`**: 118. -/
theorem valuesCount_eq : valuesCount = 118 := by decide +kernel

end Pi1.Sound.Code

end

/-- info: 'Pi1.Sound.Code.valuesCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Code.valuesCount_eq
