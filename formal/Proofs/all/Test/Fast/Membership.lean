module

public import Test.Fast.Base
public import Spec.Membership.Prover
public import Spec.Membership.Contract
public import Spec.Membership.Index
public import Spec.Membership.Data.Circuit
public import Spec.Membership.Data.Index
public import Spec.Membership.Data.Layout
import Fast.Copy

/-!
# The membership proof compiled with the fast forms

The membership proof's circuit, index, verifier, contract and prover, copied after `Test/Fast/Base.lean`. Each copy `f.fast` has `f`'s value, the kernel checks `f = f.fast`, and a `@[csimp]` lemma compiles `f` as
`f.fast` where this module is imported (`Fast/Copy.lean`).
-/

@[expose] public section

fast_copy_modules_complete Spec
