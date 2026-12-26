-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.CharP.Two

@[expose] public section

/-!
# The membership circuit's gate

`gate x y c v = v + y + c + x c`, the row's `V = Y + C + X·C` (`gate_k` of
`crates/membership/quotient/src/circuit.rs`): on bits it says `V = Y ⊕ (C ∧ ¬X)`, Keccak's χ.
-/

namespace Chi

/-- **The gate** `V + Y + C + X·C` of a row's cells `(X, Y, C, V)` (`circuit.rs`'s `gate_k`): on bits it says
`V = Y ⊕ (C ∧ ¬X)`, Keccak's χ. Of degree 2. -/
def gate {R : Type*} [CommRing R] (x y c v : R) : R := v + y + c + x * c

end Chi

end
