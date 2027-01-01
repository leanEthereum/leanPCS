module

public import Test.Fast.Pi2Proofs
public import Chain.Eval.Check
public import LeanPCS.Spec.Inner.Deployment
import LeanPCS.Fast.Copy

/-!
# pi1's recorder and the chain's evaluated check compiled with the fast forms

pi1's recorded verifier at the deployed layout (`Spec.Inner.graph`) and the check `Chain.Eval.witnessCheckAt` that
`pi1-witness-check` evaluates on it, copied after `Test/Fast/Pi2Proofs.lean` (`Test/Fast/Base.lean` says how).
-/

@[expose] public section

fast_copy_modules_complete Spec

fast_copy_modules_complete Chain
