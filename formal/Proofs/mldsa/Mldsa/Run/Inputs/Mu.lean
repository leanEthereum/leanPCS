-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Run.Inputs.Gadgets

/-!
# The circuit's input section "inputs: mu"

`run`'s first section (`Spec.Mldsa.Circuit.Gb.muBits`, `crates/mldsa/circuit/src/circuit.rs`): `512` free bits.
`spec_muBits`: they are bits under every valuation satisfying the rows, and spell the `64` bytes
`wireBytes val mu` (`μ`), in the form `Mldsa.Link`'s SHAKE256 specification takes (`Mldsa.Link.MsgForcedR`), so that
`H(μ ‖ w1)` and the frame's message `h40("mldsa87-msg", μ)` read the same `μ`.
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Run

open Spec.Field Spec.Membership Spec.Mldsa.Circuit Mldsa.Link

/-- **`μ`'s wires**: `512` wires, bits under every valuation satisfying the rows, spelling the `64` bytes
`wireBytes val mu` (bit `p` of them is wire `p`'s, `bitOf_wireBytes`). -/
theorem spec_muBits : GSpec Gb.muBits fun _ mu g' =>
    mu.size = 512 ∧ AllBits g' mu ∧ MsgForcedR g' mu (fun val => wireBytes val mu) 64 := fun g =>
  (spec_bits 512 g).mono fun _ _ _ _ ⟨hs, hb⟩ => ⟨hs, hb, msgForcedR_wireBytes (by rw [hs]) hb⟩

end Mldsa.Run

end
