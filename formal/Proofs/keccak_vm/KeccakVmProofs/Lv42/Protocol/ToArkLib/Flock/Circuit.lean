/-
  Lv42.Protocol.ToArkLib.Flock.Circuit

  Adapted from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch mumbai, commit
  f0393df4, file lean_vm/LeanPcs/Protocol/ToArkLib/Flock/Circuit.lean. MIT OR Apache-2.0; see
  AGENTS.md. `LeanPcs` renamed `Lv42`.

  A Boolean as `0` or `1` of a ring.
-/

module

public import KeccakVmProofs.Lv42.Protocol.ToArkLib.Flock.BlockR1CS
public import Mathlib.Data.ZMod.Basic

/-!
# Booleans in a ring

`ofBool R b` is `0` or `1` of the ring: it turns AND into multiplication (`ofBool_and`) and is
injective in a nontrivial ring (`ofBool_injective`). The Keccak-f block's proofs
(`KeccakVmProofs.KeccakFlock.Sound`, `KeccakVmProofs.KeccakFlock.Complete`) read a Boolean block
through it.
-/

namespace Lv42.Protocol
open LeanPcs.Protocol

open CompPoly

@[expose] public section

namespace ProductCircuit

variable {m : ℕ}

end ProductCircuit

open ProductCircuit

namespace ProductCircuit

variable {m : ℕ}

/-! ## Boolean blocks over a ring -/

/-- A Boolean as `0` or `1` of a ring. -/
def ofBool (R : Type*) [CommRing R] (b : Bool) : R := if b then 1 else 0

section Ring

variable {R : Type*} [CommRing R]

/-- `ofBool` turns AND into multiplication. -/
theorem ofBool_and (a b : Bool) : ofBool R (a && b) = ofBool R a * ofBool R b := by
  cases a <;> cases b <;> simp [ofBool]

/-- `ofBool` is injective in a nontrivial ring. -/
theorem ofBool_injective [Nontrivial R] : Function.Injective (ofBool R) := by
  intro a b h
  cases a <;> cases b <;> simp_all [ofBool]

variable [CharP R 2]

end Ring

end ProductCircuit

end
end Lv42.Protocol
