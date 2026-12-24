-- Ported from `formal/Lv42/Lv42/Protocol/ToArkLib/Flock/Circuit.lean` (the leanerVM-`mumbai`-based tree) onto
-- leanVM `3f48028f`'s pins and Clean `b41c196b`.
/-
  Lv42.Protocol.ToArkLib.Flock.Circuit

  Adapted from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch mumbai, commit
  f0393df4, file lean_vm/LeanVM/Protocol/ToArkLib/Flock/Circuit.lean. MIT OR Apache-2.0; see
  AGENTS.md. `LeanVM` renamed `Lv42`.

  Boolean circuits of product gates over GF(2) whose linear wires are substituted away, as data:
  linear forms are bitsets, a gate is a pair of forms, and the circuit lowers to a block R1CS with
  `C = I`. Candidate for ArkLib.
-/

module

public import KeccakVmProofs.Lv42.Protocol.ToArkLib.Flock.BlockR1CS
public import Mathlib.Data.ZMod.Basic

/-!
# Product-gate circuits

A Boolean circuit whose XOR wires are substituted into their consumers has one committed wire
per AND gate: position `k` of a block of `2 ^ m` positions holds the product of two GF(2) linear
forms of other positions. This is a rank-one constraint system `(A z) ∘ (B z) = z` whose rows are
the gates' forms.

* `Form m`, a linear form over the positions: a bitset, bit `j` set when position `j` is a term.
  `Form.eval L z` is its value on a Boolean block, the parity of the selected positions.
* `ProductCircuit m`: the constant position (holding `1`), the input positions, and the gates in
  evaluation order. `rowOf c k` is the row of position `k`: its gate if it has one, else
  `(1, 1)` at the constant, `(z_k, 1)` at an input, `(0, 0)` elsewhere.
* `toBlockR1CS R c`: the circuit as a `BlockR1CS` over any commutative ring, with naive walks.
* `traceF c inp` (a function) and `trace c inp` (a bitset, executable, `trace_getLsbD`): the
  honest block, the gates evaluated in order from the inputs and the constant.
* `Bounded c`: every gate reads only the inputs, the constant and earlier gates, and sits at a
  fresh position.

The two directions, over any nontrivial ring of characteristic two (`holds_iff_gates`):
`trace_satisfies` (the trace of a bounded circuit satisfies the R1CS and holds `1` at the
constant) and `holds_eq_trace` (a Boolean block satisfying it with `1` at the constant is the
trace of its own inputs), with `gates_of_holds` (it satisfies every recorded gate), and their
forms for a block known only to hold `0`/`1` entries (`gates_of_holds_isBool`,
`eq_trace_of_holds_isBool`).

Nothing here transcribes a source. ArkLib's `R1CS.relation` is the general relation with a third
matrix; an R1CS export of Clean circuits allocates a fresh signal per product, so its third matrix
is not the identity.
-/

namespace Lv42.Protocol
open LeanVM.Protocol

open CompPoly

@[expose] public section

namespace ProductCircuit

/-! ## Positions and forms -/

variable {m : ℕ}

end ProductCircuit

open ProductCircuit

namespace ProductCircuit

variable {m : ℕ}

/-! ## Boolean blocks over a ring -/

/-- A Boolean as `0` or `1` of a ring. -/
def ofBool (R : Type*) [CommRing R] (b : Bool) : R := if b then 1 else 0

/-! ## The R1CS of a circuit -/

section Ring

variable {R : Type*} [CommRing R]

theorem ofBool_and (a b : Bool) : ofBool R (a && b) = ofBool R a * ofBool R b := by
  cases a <;> cases b <;> simp [ofBool]

theorem ofBool_injective [Nontrivial R] : Function.Injective (ofBool R) := by
  intro a b h
  cases a <;> cases b <;> simp_all [ofBool]

variable [CharP R 2]

end Ring

end ProductCircuit

end
end Lv42.Protocol
