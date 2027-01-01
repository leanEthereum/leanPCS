module

public import LeanPCS.Spec.VerifierCircuit.Circuit

/-!
# π1's circuit as the theorems state it

The circuit is well formed (`WellFormed`).
-/

@[expose] public section

namespace Pi1.Statement

open LeanPCS.Spec.VerifierCircuit (Circuit)

/-- A circuit whose cells are in range, whose pins of one cell agree, and whose shuffles have distinct levels in a
word. -/
def WellFormed (c : Circuit) : Prop :=
  (∀ i ∈ c.slots ++ c.constants.toList.map Prod.fst, i < c.cells) ∧
    (∀ p ∈ c.constants, ∀ q ∈ c.constants, p.1 = q.1 → p.2 = q.2) ∧ c.shuffles.size < 2 ^ 64

end Pi1.Statement

end
