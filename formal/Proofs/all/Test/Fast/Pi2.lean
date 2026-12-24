module

public import Test.Fast.Pi1
public import Test.Fast.Membership
public import Spec.Pi2.Compile
public import Spec.Pi2.Contract
public import Spec.Pi2.Verifier
public import Spec.Pi2.Prover
public import Spec.Pi2.Data.D8tCircuit
public import Spec.Pi2.Data.S32Circuit
public import Spec.Pi2.Data.Setup
public import Spec.Recursion
import Fast.Copy

/-!
# π2 and the recursion compiled with the fast forms

π2's compiler, verifier, contract and prover and the recursion's deployments, copied after `Test/Fast/Pi1.lean` and
`Test/Fast/Membership.lean`. Each copy `f.fast` has `f`'s value, the kernel checks `f = f.fast`, and a `@[csimp]` lemma compiles `f` as
`f.fast` where this module is imported (`Fast/Copy.lean`).
-/

@[expose] public section

fast_copy_modules_complete Spec
