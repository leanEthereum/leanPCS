module

public import Spec.Inner.Deployment
public import Spec.Inner.Release
public import Spec.Inner.Data.Xmss
public import Spec.Inner.Release.Xmss
public import Spec.Inner.View.Xmss
public import Spec.Pi1.Setup

/-!
# The deployment at the capacity

One deployment proves each run of the program `xmss` whose stack log is at most the capacity, with one setup of π1 and
one release of π2 in each fold. The runners read its data as they read a deployment (`Spec.Inner.Data.Class`,
`Spec.Inner.Release.Class`, a view in each fold), by the name `xmss`.
-/

@[expose] public section

namespace Test.Capacity

open Spec.Inner

/-- The largest stack log of a stock proof that the deployment proves (`pipeline::CAPACITY`). -/
def capacity : Nat := 30

/-- π1's data of the deployment: its layout, the bytes of the range of the capacity, the circuit's digest and π1's IV.
-/
def data : Data.Class := ⟨Data.Xmss.layout, Data.Xmss.shape, Data.Xmss.circuitDigest, Data.Xmss.iv⟩

/-- π2's release on π1 of the deployment. -/
def release : Release.Class := ⟨Release.Xmss.programIv, Release.Xmss.sigma, Release.Xmss.contract⟩

/-- π2's verifier view on π1 of the deployment in each fold. -/
def view : Spec.Pi2.Fold → Spec.Pi2.VerifierSpec := View.Xmss.view

open Spec.Pi1 in
/-- The deployed layout has the two tables of `B` and the nested packs of the overflow table. The circuit of the
capacity has 10,292 Keccak-f calls, within the 10,368 calls of the tables. The overflow table has a page of at least 8
packs (`3 ≤ log`). -/
theorem layout_packs : data.layout.packs = ⟨10, true, true⟩ ∧ Keccak.Packs.forCalls 10292 = ⟨10, true, true⟩ ∧
    data.layout.packs.tableCalls = 10368 ∧ (data.layout.packs.overflow → 3 ≤ data.layout.packs.log) :=
  ⟨rfl, rfl, by decide, by decide⟩

open Spec.Pi1 in
/-- The rule gives the two tables at 1,025 calls and their smallest nested part, one pack, at 1,296 calls. It rejects
the two tables at 640 calls (an overflow page of 8 packs) and at 10,369 calls (more than 648 packs). -/
example : Keccak.Packs.forCalls 1025 = ⟨7, true, false⟩ ∧ Keccak.Packs.forCalls 1296 = ⟨7, true, true⟩ ∧
    (Keccak.Packs.forCalls 640).overflow = false ∧ (Keccak.Packs.forCalls 10369).overflow = false :=
  ⟨rfl, rfl, by decide, by decide⟩

end Test.Capacity

end
