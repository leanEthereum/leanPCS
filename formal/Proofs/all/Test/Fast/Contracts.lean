module

public import Test.Fast.Pi1
public import Test.Fast.Pi2
public import Security.Contracts
import Fast.Copy

/-!
# `Security.Contracts`' evaluated statements compiled with the fast forms

The hypotheses `MembershipIndexIsDeployed`, `Pi1SetupsHold` and `Pi2SetupHolds` are decided by code compiled in
`Security.Contracts` with the statement's slow forms (`keccakCommitment`, the setups' words). It is copied here, after
the statement's copies (`Test/Fast/Pi1.lean`, `Test/Fast/Pi2.lean`, which imports membership's), as there.
-/

@[expose] public section

fast_copy_modules_complete Security.Contracts
