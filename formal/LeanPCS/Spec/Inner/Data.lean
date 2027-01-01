module

public import LeanPCS.Spec.Inner.Data.Xmss

/-!
# M's deployed data

M's data of the deployment of the program `xmss` at its capacity, written by
`crates/leanvm/rec/tests/lean_middle_data.rs` on any guest of the program: the layout of the circuit of the capacity,
the bytes of the range of the capacity, the circuit's digest and M's IV (`layout`, `shape`, `circuitDigest`, `iv`).
-/

@[expose] public section

namespace LeanPCS.Spec.Inner.Data

open Spec.Middle

/-- M's data of a deployment. -/
structure Class where
  layout : Layout
  shape : Bytes
  circuitDigest : Bytes
  iv : Bytes

def xmss : Class := ⟨Xmss.layout, Xmss.shape, Xmss.circuitDigest, Xmss.iv⟩

/-- The deployments. -/
def classes : List Class := [xmss]

def layout : Layout := Xmss.layout
def shape : Bytes := Xmss.shape
def circuitDigest : Bytes := Xmss.circuitDigest
def iv : Bytes := Xmss.iv

end LeanPCS.Spec.Inner.Data

end
