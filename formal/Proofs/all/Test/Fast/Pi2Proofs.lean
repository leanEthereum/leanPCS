module

public import Test.Fast.Pi2
public import Pi2.Eval.Complete.Witness.Check
import LeanPCS.Fast.Copy

/-!
# π2's evaluated checks compiled with the fast forms

`middle-witness-check` evaluates definitions of the proofs (`Pi2.Eval`: `acceptsCheck`, `layoutCheck`, `planCheck`;
their modules alone, not the `Pi2` root), which are compiled with the statement's slow forms. Every definition of the
`Pi2` library that reaches one is copied here, after the statement's copies (`Test/Fast/Pi2.lean`), as there.
-/

@[expose] public section

fast_copy_modules_complete Pi2
