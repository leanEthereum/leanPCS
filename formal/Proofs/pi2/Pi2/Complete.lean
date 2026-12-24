module

public import Pi2.Complete.Iface
public import Pi2.Complete.Algebra
public import Pi2.Complete.Algebra.BlockFacts
public import Pi2.Complete.Witness

/-!
# π2's completeness (WP-RC)

`Pi2.Complete.Iface`: the honest prover's parts and the facts each gives (`WitnessFacts`, `AlgebraFacts`).
`Pi2.Complete.Algebra`: `AlgebraFacts .values` (`algebraFacts_values`). `Pi2.Complete.Witness`: `WitnessFacts .values`
from the evaluated `witnessCheck` (`witnessFacts_of`, `witnessFacts`; `lake exe pi2-witness-check`).
-/
