module

public import LeanPCS.Spec.Inner.Deployment
public import LeanPCS.Spec.Inner.Release
public import LeanPCS.Spec.Inner.Data.Xmss
public import LeanPCS.Spec.Inner.Release.Xmss
public import LeanPCS.Spec.Inner.View.Xmss
public import LeanPCS.Spec.Middle.Setup

/-!
# The deployment at the capacity

One deployment proves each run of the program `xmss` whose stack log is at most the capacity, with one setup of M and
one release of π2 in each fold. The runners read its data as they read a deployment (`Spec.Inner.Data.Class`,
`Spec.Inner.Release.Class`, a view in each fold), by the name `xmss`.
-/

@[expose] public section

namespace Test.Capacity

open LeanPCS.Spec.Inner

/-- The largest stack log of a stock proof that the deployment proves (`pipeline::CAPACITY`). -/
def capacity : Nat := 30

/-- M's data of the deployment: its layout, the bytes of the range of the capacity, the circuit's digest and M's IV. -/
def data : Data.Class := ⟨Data.Xmss.layout, Data.Xmss.shape, Data.Xmss.circuitDigest, Data.Xmss.iv⟩

/-- π2's release on M of the deployment. -/
def release : Release.Class := ⟨Release.Xmss.programIv, Release.Xmss.sigma, Release.Xmss.contract⟩

/-- π2's verifier view on M of the deployment in each fold. -/
def view : LeanPCS.Spec.Pi2.Fold → LeanPCS.Spec.Pi2.VerifierSpec := View.Xmss.view

open LeanPCS.Spec.Middle in
/-- The deployed layout has the two tables of `B`. The circuit of the capacity has 9,305 Keccak-f calls
(`middle-setup-diff capacity` counts them), within the 10,240 calls of the tables. The overflow table
has a page of at least 8 packs (`3 ≤ log`). -/
theorem layout_packs : data.layout.packs = ⟨10, true⟩ ∧ Keccak.Packs.forCalls 9305 = ⟨10, true⟩ ∧
    data.layout.packs.tableCalls = 10240 ∧ (data.layout.packs.overflow → 3 ≤ data.layout.packs.log) :=
  ⟨rfl, rfl, by decide, by decide⟩

open LeanPCS.Spec.Middle in
/-- The rule gives the two tables at 1,025 calls. It rejects them at 640 calls (an overflow page of 8 packs) and at
10,241 calls (more than 640 packs). -/
example : Keccak.Packs.forCalls 1025 = ⟨7, true⟩ ∧ (Keccak.Packs.forCalls 640).overflow = false ∧
    (Keccak.Packs.forCalls 10241).overflow = false :=
  ⟨rfl, by decide, by decide⟩

end Test.Capacity

end
