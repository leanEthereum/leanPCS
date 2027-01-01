module

public import LeanPcs.Zk.Masked.AlgInterface
import LeanVM.Protocol.Whir.Complete.Tables
import Mathlib.Algebra.CharP.Two
public import LeanPcs.Zk.Coupling

/-!
# The coupling of the honest prover's masks and the simulator's

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk.Coupling`'s, which this module imports.

For data `data` and a point `p` that hides it, the simulator opens the table of
`fakeData p value` with the masks `R` (`fakePick`), `value` the value of the data at `p`. Let
`completing` complete the difference of the two data into an invisible table, as
`ZkLayoutFacts.cancel` gives. Then the honest prover with the masks `R` and the simulator with the
masks `shiftMasks … R`, the sum of `R` and `completing`, open tables that differ by the table of
the difference of the data with `completing` (`fake_opened_eq`), which is invisible for good
challenges. The commitment shows nothing of the table: it is a root of a planted tree.

The shift is a bijection of the masks (`shiftMasks_involutive`), so it keeps their uniform law.
-/

@[expose] public section

open Spec.LeanPcs.Zk

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol.Verifier
  LeanVM.Protocol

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

/-- **The simulator's masks for the honest prover's**: the honest masks plus masks that complete
the difference of the data. -/
def shiftMasks {n : Nat} (completing masks : Vector K (2 ^ (n + 2))) : Vector K (2 ^ (n + 2)) :=
  addWords masks completing

/-- The shift of the masks is its own inverse. -/
theorem shiftMasks_involutive {n : Nat} (completing : Vector K (2 ^ (n + 2))) :
    Function.Involutive (shiftMasks completing) := fun masks ↦ by
  unfold shiftMasks
  rw [addWords_cancel_right]

/-- **The simulator opens the honest table plus the completed difference of the data**: at the
shifted masks, the simulator's opened table is the honest prover's plus the table of the
difference of the two data with the completing masks. -/
theorem fake_opened_eq {n : Nat} (data : Vector K (L.dataLen n)) (p : Vector E n) (value : E)
    (completing masks : Vector K (2 ^ (n + 2))) :
    (fakePick L n).opened (shiftMasks completing masks) p value =
      addWords ((realPick L n data).opened masks p value)
        (L.table (addWords data (fakeData L p value)) completing) := by
  simp only [fakePick, realPick, shiftMasks]
  rw [← table_add, ← addWords_assoc, addWords_self, zero_addWords]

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
