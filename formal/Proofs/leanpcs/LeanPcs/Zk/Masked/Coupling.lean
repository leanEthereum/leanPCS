module

public import LeanPcs.Zk.Masked.AlgInterface
import LeanPcs.Protocol.Whir.Complete.Tables
import Mathlib.Algebra.CharP.Two
public import LeanPcs.Zk.Coupling

/-!
# The coupling of the honest prover's masks and the simulator's

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk.Coupling`'s, which this module imports.

For data `data` and a point `p` that hides it, the simulator opens the table of
`fakeData p value` with the masks `R + fakeMask oodPoint p value` (`fakePick`), `value` the value
of the data at `p`. Let `masks` complete the difference of the two data into a table that is
zero at the out-of-domain point, as `ZkLayoutFacts.cancel` gives. Then the honest prover with the
masks `R` and the simulator with the masks `shiftMasks … R`, the sum of `R`, `masks` and
`fakeMask oodPoint p value`:

* commit the same value at the out-of-domain point (`fake_committed_eval`);
* open tables that differ by the table of the difference of the data with `masks`
  (`fake_opened_eq`), which is invisible for good challenges.

The shift is a bijection of the masks (`shiftMasks_involutive`), so it keeps their uniform law.
-/

@[expose] public section

open Spec.LeanPcs.Zk


namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs Spec.Field Spec.LeanIsa LeanPcs.Protocol Spec.Verifier

/-! ## Sums of tables in the layout -/

/-- **The layout's table of sums** of data and of masks is the sum of the tables. -/
theorem table_add {n : Nat} (data data' : Vector K (L.dataLen n)) (masks masks' : Vector K (2 ^ (n + 2))) :
    L.table (addWords data data') (addWords masks masks') =
      addWords (L.table data masks) (L.table data' masks') :=
  L.table_add data data' masks masks'

/-- **The value of the data is additive**, at an admitted shape. -/
theorem value_add [ZkLayoutFacts L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (a b : Vector K (L.dataLen n)) (p : Vector E n) :
    L.value (addWords a b) p = L.value a p + L.value b p := by
  rw [← ZkLayoutFacts.layoutEval hvalid (addWords a b) (Vector.replicate _ 0) p,
    ← ZkLayoutFacts.layoutEval hvalid a (Vector.replicate _ 0) p,
    ← ZkLayoutFacts.layoutEval hvalid b (Vector.replicate _ 0) p, ← evalWords_add, ← table_add,
    addWords_zero]

/-! ## The shift of the masks -/

variable (L) in
/-- **The simulator's masks for the honest prover's**: the honest masks, plus masks that complete
the difference of the data, plus the simulator's own shift. -/
noncomputable def shiftMasks {n : Nat} (oodPoint : List E) (p : Vector E n) (value : E)
    (completing masks : Vector K (2 ^ (n + 2))) : Vector K (2 ^ (n + 2)) :=
  addWords (addWords masks completing) (fakeMask L oodPoint p value)

/-- The shift of the masks is its own inverse. -/
theorem shiftMasks_involutive {n : Nat} (oodPoint : List E) (p : Vector E n) (value : E)
    (completing : Vector K (2 ^ (n + 2))) :
    Function.Involutive (shiftMasks L oodPoint p value completing) := fun masks ↦ by
  unfold shiftMasks
  rw [addWords_assoc (addWords masks completing), addWords_comm (fakeMask L oodPoint p value),
    ← addWords_assoc (addWords masks completing), addWords_cancel_right, addWords_cancel_right]

/-- **The simulator opens the honest table plus the completed difference of the data**: at the
shifted masks, the simulator's opened table is the honest prover's plus the table of the
difference of the two data with the completing masks. -/
theorem fake_opened_eq {n : Nat} (data : Vector K (L.dataLen n)) (oodPoint : List E) (p : Vector E n)
    (value : E) (completing masks : Vector K (2 ^ (n + 2))) :
    (fakePick L n).opened (shiftMasks L oodPoint p value completing masks) oodPoint p value =
      addWords ((realPick L n data).opened masks oodPoint p value)
        (L.table (addWords data (fakeData L p value)) completing) := by
  simp only [fakePick, realPick, shiftMasks]
  rw [addWords_cancel_right, ← table_add, ← addWords_assoc, addWords_self, zero_addWords]

/-- **The simulator commits the honest value**: if the simulator's shift cancels its data at the
out-of-domain point, and the completing masks cancel the difference of the two data there, then
at the shifted masks the simulator's committed table takes at that point the value of the honest
prover's. -/
theorem fake_committed_eval {n : Nat} (data : Vector K (L.dataLen n)) (oodPoint : List E)
    (p : Vector E n) (value : E) (completing masks : Vector K (2 ^ (n + 2)))
    (hshift : evalWords (L.table (fakeData L p value) (fakeMask L oodPoint p value)) oodPoint = 0)
    (hcompleting :
      evalWords (L.table (addWords data (fakeData L p value)) completing) oodPoint = 0) :
    evalWords ((fakePick L n).committed (shiftMasks L oodPoint p value completing masks)) oodPoint =
      evalWords ((realPick L n data).committed masks) oodPoint := by
  have e1 : (fakePick L n).committed (shiftMasks L oodPoint p value completing masks) =
      addWords (addWords (L.table data masks)
        (L.table (addWords data (fakeData L p value)) completing))
        (L.table (fakeData L p value) (fakeMask L oodPoint p value)) := by
    simp only [fakePick, shiftMasks]
    rw [← table_add, ← table_add, addWords_assoc data, addWords_cancel_right, addWords_self]
  rw [e1, evalWords_add, evalWords_add, hshift, hcompleting, add_zero, add_zero]
  rfl

/-- **The simulator's shift cancels its data** at an out-of-domain point with no coordinate in
`K`. -/
theorem evalWords_fakeMask [ZkLayoutFacts L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (oodPoint : List E) (hlen : oodPoint.length = n + 2)
    (hood : (oodPoint.all fun x ↦ !inK x) = true) (p : Vector E n) (value : E) :
    evalWords (L.table (fakeData L p value) (fakeMask L oodPoint p value)) oodPoint = 0 := by
  have h := ZkLayoutFacts.existsOodMask hvalid oodPoint hlen hood (fakeData L p value)
  unfold fakeMask
  split
  · next h' => exact h'.choose_spec
  · next h' => exact absurd h h'

/-- **The simulator's data takes the claimed value** at a point that hides the data. -/
theorem evalWords_fakeData [ZkLayoutFacts L] {n logInvRate : Nat} (hvalid : L.Valid n logInvRate)
    (p : Vector E n) (hides : L.hides p = true) (value : E) :
    L.value (fakeData L p value) p = value := by
  have h := ZkLayoutFacts.existsData hvalid p hides value
  unfold fakeData
  split
  · next h' => exact h'.choose_spec
  · next h' => exact absurd h h'

end LeanPcs.Zk.Masked

end
