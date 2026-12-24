module

public import Test.Fast.Base
public import Spec.Pi1.Prover
public import Spec.Pi1.Data.Graph
public import Spec.Pi1.Data.Graph8
public import Spec.Pi1.Data.Shapes
import Fast.Copy

/-!
# π1 compiled with the fast forms

π1's verifier, recorder and prover and the Keccak VM, copied after `Test/Fast/Base.lean`. Each copy `f.fast` has `f`'s value, the kernel checks `f = f.fast`, and a `@[csimp]` lemma compiles `f` as
`f.fast` where this module is imported (`Fast/Copy.lean`).
-/

@[expose] public section

fast_copy_modules_complete Spec
