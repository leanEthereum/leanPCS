module

public import Pi1.Proof.Pi1
public import Pi1.Proof.Witness

/-!
# π1 is sound

The composition of the interactive argument (`pi1Sound_of_witness`) with the cells' witness (`witnessSound`).
-/

@[expose] public section

namespace Pi1.Proof

open Pi1.Statement

/-- **π1 is sound.** -/
theorem pi1Sound : Pi1Sound := pi1Sound_of_witness witnessSound

end Pi1.Proof

end
