-- Vendored from Clean (https://github.com/Verified-zkEVM/clean), commit 42fe4b268132a46604d40cc73f642a1995f26547,
-- file Clean/Gadgets/IsZeroField.lean. MIT (formal/clean/LICENSE, Copyright (c) 2024-2025 zkSecurity, LLC). Changes: none.
module

public import Clean.Circuit.Basic
public import Clean.Circuit.Provable
public import Clean.Gadgets.Equality
public import Clean.Utils.Field
public import Clean.Utils.Tactics

@[expose] public section

namespace Gadgets.IsZeroField
variable {F : Type} [FiniteField F] [DecidableEq F]

/--
Returns 1 if the input is 0, otherwise returns 0.
-/
def circuit : FormalCircuit F field field where
  main (x : Expression F) := do
    let z ← witness (.ite (x =? 0) 0 x⁻¹)
     -- if x = 0 then b = 1
    let b <== 1 - x * z
      -- if x ≠ 0 then b = 0
    b * x === 0
    return b

  Spec (x : F) (b : F) :=
    b = (if x = 0 then 1 else 0)

  soundness := by circuit_proof_all
  completeness := by circuit_proof_all

end Gadgets.IsZeroField
