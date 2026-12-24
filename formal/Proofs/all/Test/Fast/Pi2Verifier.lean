module

public import Test.Fast.Pi1
public import Spec.Pi2.Compile
public import Spec.Pi2.Contract
public import Spec.Pi2.Verifier
public import Spec.Pi2.Data.D8tCircuit
public import Spec.Pi2.Data.S32Circuit
import Fast.Copy

/-!
# π2's compiler, verifier and contract compiled with the fast forms

π2's circuit compiler, its verifier and its contract and the deployed circuits, copied after `Test/Fast/Pi1.lean`
(`Test/Fast/Base.lean` says how): without the prover, so without the membership proof's index, which a program
evaluates when it starts.
-/

@[expose] public section

/-! The deployed circuits are evaluated, with the statement's code, when a program that imports them starts, and a copy
would be evaluated again: the copies read the statement's values instead. -/

namespace Test.Fast

/-- `Spec.Pi2.Data.d8tCircuit`, the statement's value. -/
def d8tCircuitKept : Spec.Pi2.Circuit := Spec.Pi2.Data.d8tCircuit

@[csimp] theorem d8tCircuit_kept : @Spec.Pi2.Data.d8tCircuit = @d8tCircuitKept := rfl

/-- `Spec.Pi2.Data.d8tCircuit8`, the statement's value. -/
def d8tCircuit8Kept : Spec.Pi2.Circuit := Spec.Pi2.Data.d8tCircuit8

@[csimp] theorem d8tCircuit8_kept : @Spec.Pi2.Data.d8tCircuit8 = @d8tCircuit8Kept := rfl

/-- `Spec.Pi2.Data.s32Circuit`, the statement's value. -/
def s32CircuitKept : Spec.Pi2.Circuit := Spec.Pi2.Data.s32Circuit

@[csimp] theorem s32Circuit_kept : @Spec.Pi2.Data.s32Circuit = @s32CircuitKept := rfl

/-- `Spec.Pi2.Data.s32Circuit8`, the statement's value. -/
def s32Circuit8Kept : Spec.Pi2.Circuit := Spec.Pi2.Data.s32Circuit8

@[csimp] theorem s32Circuit8_kept : @Spec.Pi2.Data.s32Circuit8 = @s32Circuit8Kept := rfl

end Test.Fast

fast_copy_modules_complete Spec
