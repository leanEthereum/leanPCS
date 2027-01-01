-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The three definitions leanerVM `mumbai`'s
-- `Statement/Field.lean` and its parameters' `Field.lean` had and `Spec.Field` does not, as `Lv42` reads them.
module

public import LeanPcs.Field
public import KeccakVmProofs.Prelude
public import LeanPcs.Common.KBits

/-!
# The words `Lv42` reads

`IsCanonical128 x`: the word's `y²` limb is zero (a cell of two lanes).
-/

open LeanPCS

@[expose] public section

namespace Lv42.Parameters

open Spec.Field

/-- A canonical 128-bit word: the `y²` limb zero. -/
def IsCanonical128 (x : E) : Prop := x.limb 2 = 0

instance : DecidablePred IsCanonical128 := fun x ↦ inferInstanceAs (Decidable (x.limb 2 = 0))

end Lv42.Parameters

end
