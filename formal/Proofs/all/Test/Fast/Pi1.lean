module

public import Test.Fast.Base
public import Spec.Pi1.Prover
public import Spec.Pi1.Data.Graph
public import Spec.Pi1.Data.Graph8
public import Spec.Pi1.Data.Shapes
import Fast.Copy

/-!
# π1 compiled with the fast forms

π1's verifier, recorder and prover and the Keccak VM, copied after `Test/Fast/Base.lean`, which says how.
-/

@[expose] public section

fast_copy_modules_complete Spec
