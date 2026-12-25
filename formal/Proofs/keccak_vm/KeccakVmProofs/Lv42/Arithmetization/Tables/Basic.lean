/-
  Lv42.Arithmetization.Tables.Basic

  Adapted from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch mumbai, commit
  f0393df4, file lean_vm/LeanVM/Arithmetization/Tables/Basic.lean. MIT OR Apache-2.0; see AGENTS.md.
  `LeanVM` renamed `Lv42`.

  The vocabulary the opcode tables share: the `Option` fact that turns a `guard` of `execute`
  into an equation.
-/

module

public import KeccakVmProofs.Lv42.Arithmetization.Channels

@[expose] public section

/-!
# Shared vocabulary of the tables

Nothing here is transcribed. The limb arithmetic the tables share (`add_limbs`, `mul_limbs`,
`ofK_eq_ofLimbs`, `isInK_ofLimbs`, `ofLimbs_of_isInK`, `ofLimbs_eq_zero_iff`) is
`LeanVM.Parameters.Field`'s. A row's three-limb column `v` is the word
`E.ofLimbs v[0] v[1] v[2]`, spelled as `MemPull.Guarantees` spells it.

`guard_bind_eq_some_iff` is the `Option` fact the `*_refines_iff` characterisations need:
`execute` checks each relation with `guard`, and `guard p >>= f = some b` says `p` and
`f () = some b`.
-/

namespace Lv42.Arithmetization

open LeanVM.Parameters hiding Opcode minLogMem maxLogMem maxLogBytecode
open Lv42.Parameters Lv42.Semantics

/-- A guarded `Option` computation succeeds exactly when the guard holds and the rest does. -/
theorem guard_bind_eq_some_iff {α : Type} (p : Prop) [Decidable p] (f : Unit → Option α)
    (b : α) : Option.bind (guard p) f = some b ↔ p ∧ f () = some b := by
  unfold guard
  split_ifs with h
  · simp [h]
  · simp [h]

end Lv42.Arithmetization
