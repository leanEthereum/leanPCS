module

public import Test.Fast.Membership
public import Membership.Completeness.Wiring
import Fast.Copy

/-!
# Membership's evaluated check compiled with the fast forms

`eip-check-wiring` evaluates a definition of the proofs (`Membership.Completeness.wiringCheck`, its module alone),
compiled with the statement's slow forms. It is copied here, after the statement's copies
(`Test/Fast/Membership.lean`), as there.
-/

@[expose] public section

fast_copy_modules_complete Membership
