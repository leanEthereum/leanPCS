module

public import Test.Fast.Chain
public import LeanPCS.Spec.Inner.Release

/-!
# π2's instance on M at the released roots

The instance that `pi2-release-check` and `pi2-differential` evaluate, compiled with the fast forms
(`Test/Fast/Chain.lean`). `Test/Pi2ReleaseTerm.lean` shows by `rfl` that it is the instance of the end theorems.
-/

open LeanPCS

@[expose] public section

namespace Test.Pi2Release

open Spec Spec.Pi2

/-- π2's instance on M in a fold, at M's recorded verifier `graph`, M's IV `iv` and the root of `σ`. -/
def instanceAt (fold : Fold) (graph : Spec.Record.Graph) (iv : Bytes) (sigma : Spec.LeanPcs.Commitment) :
    Instance :=
  let layout := compileLayout fold.rows graph iv
  ⟨adapt layout, sigma, iv, layout.calls⟩

/-- π2's instance on M of a class in a fold at the released roots, the class's fixed root and the root of `σ`, at M's
data `m` and π2's release `r`. -/
def deployed (m : Spec.Inner.Data.Class) (r : Spec.Inner.Release.Class) (fold : Fold) : Instance :=
  let root := m.fixedRoot
  instanceAt fold (m.graph root) (m.ivAt root) (r.sigma fold)

end Test.Pi2Release

end
