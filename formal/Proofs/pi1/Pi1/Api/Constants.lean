-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Spec.Pi1.Prover.Flock.Block
public import Spec.Pi1.Verifier
public import Spec.Membership.Domain

/-!
# π1's protocol constants, by value

The values of `Spec.Pi1`'s named constants, so that the proofs state and use them by name and never unfold them:
the Keccak-f block's lanes, rounds, quads and roles and its word layout (`Keccak.tWord`, `Keccak.portWord`), a
block's `2^11` words (`FlockBlock.words`), `q_flock`'s row bits, the domain's basis size, the R1CS's log size; and
the basis size of the quotients' domain (`Spec.Membership.basisSize`), which π1's quotients share; the Keccak VM's
six tables.

**`pi1_omega`** is `omega` with these constants replaced by their values in the goal and the hypotheses.
-/

@[expose] public section

namespace Pi1

open Spec.Pi1 Spec.Pi1.Keccak

theorem lanes_eq : lanes = 25 := rfl
theorem rounds_eq : rounds = 24 := rfl
theorem quads_eq : quads = 32 := rfl
theorem roleX_eq : roleX = 0 := rfl
theorem roleY_eq : roleY = 1 := rfl
theorem roleC_eq : roleC = 2 := rfl
theorem roleV_eq : roleV = 3 := rfl
theorem xQuad_eq : xQuad = 25 := rfl
theorem constantColumn_eq : constantColumn = 64 := rfl
theorem portWord_eq (q role : Nat) : portWord q role = 4 * q + role := rfl
theorem tWord_eq (j l : Nat) : tWord j l = 64 * (j + 2) + l := rfl
theorem words_eq : FlockBlock.words = 2048 := rfl
theorem qflockRowBits_eq : qflockRowBits = 11 := rfl
theorem basisSize_eq : basisSize = 32 := rfl
theorem keccakR1csLogSize_eq : keccakR1csLogSize = 17 := rfl
theorem quotientBasisSize_eq : Spec.Membership.basisSize = 36 := rfl
theorem nTables_eq : Spec.KeccakVm.nTables = 6 := rfl

/-- `omega` with π1's named constants (`Pi1.Api.Constants`) replaced by their values in the goal and the
hypotheses. -/
macro "pi1_omega" : tactic =>
  `(tactic| (simp only [lanes_eq, rounds_eq, quads_eq, roleX_eq, roleY_eq, roleC_eq, roleV_eq, portWord_eq,
    tWord_eq, words_eq, qflockRowBits_eq, basisSize_eq, keccakR1csLogSize_eq, quotientBasisSize_eq] at * <;> omega))

end Pi1

end
