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
(`Test/Fast/Base.lean` says how): without the prover.
-/

@[expose] public section

fast_copy_modules_complete Spec
