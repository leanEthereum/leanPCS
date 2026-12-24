-- Ported from b928045d:formal/legacy/Kc3/Protocol.lean (this repository; MIT OR Apache-2.0, see AGENTS.md): leanVM
-- module style; the gate only.
module

public import Mathlib

@[expose] public section

/-!
# The membership circuit's gate

`gate x y c v = v + y + c + x c` (`crates/membership/quotient/src/protocol.rs`, `gate`): on bits it says
`V = Y ⊕ (C ∧ ¬X)`, Keccak's χ.
-/

namespace Kc3

/-- **The gate** `V + Y + C + X·C` of a row's cells `(X, Y, C, V)` (`protocol.rs`'s `gate`): on bits it says
`V = Y ⊕ (C ∧ ¬X)`, Keccak's χ. Of degree 2. -/
def gate {R : Type*} [CommRing R] (x y c v : R) : R := v + y + c + x * c

end Kc3

end
