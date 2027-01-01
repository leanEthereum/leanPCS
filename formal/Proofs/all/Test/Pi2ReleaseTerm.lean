module

public import EipFormal
public import Test.Pi2Release

/-!
# The runners' instance is the end theorems'

`Test.Pi2Release.deployed`, which `pi2-release-check` and `pi2-differential` evaluate, is π2's instance on π1 at the
released roots that `EipFormal.Views`, `EipFormal.Facts` and `EipFormal.contract_holds` name.
-/

open LeanPCS

example (k : EipFormal.Class) (fold : Spec.Pi2.Fold) :
    (EipFormal.target k fold).instanceAt ⟨k.data.fixedRoot, k.release.sigma fold, []⟩ =
      Test.Pi2Release.deployed k.data k.release fold := rfl
