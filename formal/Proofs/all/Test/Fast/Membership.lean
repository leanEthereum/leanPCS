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

/-! The statement's deployed index is evaluated, with the statement's code, when a program that imports it starts, and
a copy would be evaluated again: the copies read the statement's values instead. -/

namespace Test.Fast

/-- `Spec.Membership.deployedIndex`, the statement's value. -/
def deployedIndexKept : Spec.Membership.Index := Spec.Membership.deployedIndex

@[csimp] theorem deployedIndex_kept : @Spec.Membership.deployedIndex = @deployedIndexKept := rfl

/-- `Spec.Membership.indexWords`, the statement's value. -/
def indexWordsKept : Vector LeanVM.Parameters.K (2 ^ Spec.Membership.indexShape.n) := Spec.Membership.indexWords

@[csimp] theorem indexWords_kept : @Spec.Membership.indexWords = @indexWordsKept := rfl

end Test.Fast

fast_copy_modules_complete Spec
