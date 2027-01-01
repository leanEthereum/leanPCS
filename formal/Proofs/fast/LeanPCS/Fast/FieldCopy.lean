module

public import LeanPCS.Spec.Field
public import LeanPCS.Spec.LeanIsa
public import LeanPCS.Fast.Field
public import LeanPCS.Fast.Keccak
import LeanPCS.Fast.Copy

/-!
# The fields, Keccak-256 and leanISA, compiled with the fast forms

The statement's fields (`LeanPCS/Spec/Field.lean`) are compiled with `K`'s bit-by-bit product, and an
instance's code is inlined where it is used: `x * y` in `K` or `E` compiles to the statement's code
wherever it is written. Here every definition of `LeanPCS/Spec/Field.lean`, `LeanPCS/Spec/Keccak.lean` and
`LeanPCS/Spec/LeanIsa.lean` that reaches a fast form (`Field.lean`, `Keccak.lean`) is copied (`Copy.lean`),
the instances among them, so a module that computes in the fields imports this one. leanISA's are
here because a test of the module system can import no later copy.
-/

open LeanPCS

@[expose] public section

fast_copy_modules_complete Spec.Field Spec.Keccak Spec.LeanIsa
