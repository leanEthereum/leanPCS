-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The three definitions leanerVM `mumbai`'s
-- `Statement/Field.lean` and `LeanVM/Parameters/Field.lean` had and leanVM `3f48028f`'s do not, as `Lv42` reads them.
module

public import LeanVM.Parameters.Field
public import KeccakVmProofs.Prelude
public import Common.KBits

/-!
# The words `Lv42` reads

`IsCanonical128 x`: the word's `y²` limb is zero (a cell of two lanes); and `E.ofCell v`, the word of two limbs.
-/

@[expose] public section

namespace Lv42.Parameters

open LeanVM.Parameters

/-- A canonical 128-bit word: the `y²` limb zero. -/
def IsCanonical128 (x : E) : Prop := x.limb 2 = 0

instance : DecidablePred IsCanonical128 := fun x ↦ inferInstanceAs (Decidable (x.limb 2 = 0))

/-- The word of a cell of two limbs, `v₀ + v₁ y`. -/
def E.ofCell (v : Vector K 2) : E := E.ofLimbs v[0] v[1] 0

end Lv42.Parameters

end
