module

public import Middle.Proof.Middle
public import Middle.Proof.Witness

/-!
# M is sound

The composition of the interactive argument (`middleSound_of_witness`) with the cells' witness (`witnessSound`).
-/

@[expose] public section

namespace Middle.Proof

open Middle.Statement

/-- **M is sound.** -/
theorem middleSound : MiddleSound := middleSound_of_witness witnessSound

end Middle.Proof

end
