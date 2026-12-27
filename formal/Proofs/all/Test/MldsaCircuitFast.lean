module

public import Test.Fast.Field
public import Spec.Mldsa.Circuit
import Fast.Copy

/-!
# ML-DSA-87's circuit compiled with the fast forms

`Spec.Mldsa.Circuit`'s definitions that reach `K`'s product (`gexp`, through `konst` and the exponent integers, up to
`build`), copied after `Test/Fast/Field.lean` as `Test/Fast/Base.lean` says, so that `mldsa-circuit-check` computes
the constants `g^e` with the proved fast product.
-/

@[expose] public section

fast_copy_modules_complete Spec.Mldsa.Circuit
