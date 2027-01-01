module

public import LeanPCS.Spec.Inner.Release.Xmss

/-!
# π2's release on π1 of the deployment

π2's release on π1 of the deployment of the program `xmss`, written by `crates/leanvm/rec_2/tests/lean_release_data.rs`
on any guest of the program. Its names are also the names of this namespace.
-/

@[expose] public section

namespace LeanPCS.Spec.Inner.Release

/-- π2's release on π1 of a deployment. -/
structure Class where
  programIv : Spec.Keccak.Digest256
  sigma : Spec.Pi2.Fold → Spec.LeanPcs.Commitment
  contract : Spec.Pi2.Fold → Spec.Evm.Graph

def xmss : Class := ⟨Xmss.programIv, Xmss.sigma, Xmss.contract⟩

export Xmss (programIv d8tNodes0 d8tNodes1 d8tNodes2 d8tGraph s32Nodes0 s32Nodes1 s32Nodes2 s32Nodes3 s32Nodes4
  s32Graph sigma contract)

end LeanPCS.Spec.Inner.Release

end
