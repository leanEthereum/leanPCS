module

public import Test.Fast.Base
public import Spec.Pi2.Compile
public import Spec.Pi2.Verifier
import Fast.Copy

/-!
# π2's compiler and verifier compiled with the fast forms

π2's circuit compiler and its verifier, copied after `Test/Fast/Base.lean`, which says how: without the prover.
-/

@[expose] public section

fast_copy_modules_complete Spec
