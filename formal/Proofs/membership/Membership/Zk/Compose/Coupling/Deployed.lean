module

public import Membership.Zk.Compose.Coupling.T

/-!
# The couplings in the model, and the committed tables

* `wMasksWith_liftCoins`, `tMasksWith_liftCoins`: with the model's coins (`Rpm.liftCoins` of fresh uniform words, as
  `Security.Membership`'s honest prover draws them), the prover's mask draws are the coin computations of
  `wTable_sameLaw` and `tTable_sameLaw`, asked as coin queries.
* `toWords_wTable`, `toWords_tTable`: the table the honest prover commits (`toWords` of `wTable` or `tTable`, as in
  `Spec.Membership.proveCellsWith`), with the masks read from a uniform table, is the layout's `ZkLayout.table` of a
  `ZkLayout` that is `W`'s (`IsWLayout`) or `T`'s (`IsTLayout`) deployed layout: the deployed commitment of `W` or `T`
  is the first attempt of `maskedCommit`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of the statement, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose

open LeanVM.Parameters LeanPcs LeanPcs.Zk.Masked Spec.Membership

/-! ## The model's coins -/

/-- `mapM` of coin computations asked as coin queries is the coin queries of their `mapM`. -/
theorem liftCoins_mapM {α β : Type} (g : α → Rpm.Coins β) :
    ∀ l : List α, Rpm.liftCoins (l.mapM g) = l.mapM fun a ↦ Rpm.liftCoins (g a)
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons, List.mapM_cons, ← liftCoins_mapM g l]
    simp only [Rpm.liftCoins, Rpm.Free.bind_def, Rpm.Free.interp_bind, Rpm.Free.pure_def, Rpm.Free.interp_pure]

/-- `liftCoins` commutes with `map`. -/
theorem liftCoins_map {α β : Type} (f : α → β) (c : Rpm.Coins α) :
    Rpm.liftCoins (f <$> c) = f <$> Rpm.liftCoins c :=
  Rpm.Free.interp_map _ f c

/-- **`W`'s mask draws in the model** are the coin computation of `wTable_sameLaw`, asked as coin queries. -/
theorem wMasksWith_liftCoins (n : Nat) :
    wMasksWith (fun _ count ↦ Rpm.liftCoins (draws count uniformWord)) n =
      Rpm.liftCoins (wMasksWith (fun _ count ↦ draws count uniformWord) n) := by
  rw [wMasksWith_eq, wMasksWith_eq, liftCoins_map]
  congr 1
  simp only [Rpm.liftCoins, Rpm.Free.bind_def, Rpm.Free.interp_bind, Rpm.Free.pure_def, Rpm.Free.interp_pure]
  rw [← Rpm.liftCoins, liftCoins_mapM]
  congr 1
  funext a
  rw [← Rpm.liftCoins, liftCoins_mapM]
  rfl

/-- **`T`'s mask draws in the model** are the coin computation of `tTable_sameLaw`, asked as coin queries. -/
theorem tMasksWith_liftCoins (mv : Nat) :
    tMasksWith (fun _ count ↦ Rpm.liftCoins (draws count uniformWord)) mv =
      Rpm.liftCoins (tMasksWith (fun _ count ↦ draws count uniformWord) mv) := by
  rw [tMasksWith_eq, tMasksWith_eq, liftCoins_map, liftCoins_mapM]

/-! ## The committed tables -/

/-- A vector is `toWords` of its array. -/
theorem toWords_toArray {n : Nat} (v : Vector K (2 ^ n)) : toWords n v.toArray = v :=
  Vector.ext fun i hi ↦ by simp [toWords, Array.getD_eq_getD_getElem?]

/-- **`W`'s committed table is the layout's**: `toWords` of `wTable` of the data and the masks read from a uniform
table is `ZkLayout.table` of `W`'s deployed layout. -/
theorem toWords_wTable [ZkLayout] (h : IsWLayout) (data : Vector K (ZkLayout.dataLen wDataVars))
    (masks : Vector K (2 ^ (wDataVars + 2))) :
    toWords (wDataVars + 2) (wTable (wDataVars + 2) data.toArray (wMaskLow (wDataVars + 2) masks.toArray)
        (wMaskHigh (wDataVars + 2) masks.toArray)) = ZkLayout.table data masks := by
  rw [← h.table, toWords_toArray]

/-- **`T`'s committed table is the layout's**: `toWords` of `tTable` of the data (`tDataOf`) and the masks read
from a uniform table is `ZkLayout.table` of `T`'s deployed layout. -/
theorem toWords_tTable [ZkLayout] (h : IsTLayout) (data : Vector K (ZkLayout.dataLen tDataVars))
    (masks : Vector K (2 ^ (tDataVars + 2))) :
    toWords (tDataVars + 2) (tTable tKernel (tDataOf data.toArray) (tMaskWords tKernel masks.toArray)) =
      ZkLayout.table data masks := by
  rw [← h.table, toWords_toArray]

/-- info: 'Membership.Zk.Compose.wMasksWith_liftCoins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms wMasksWith_liftCoins

/-- info: 'Membership.Zk.Compose.tMasksWith_liftCoins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tMasksWith_liftCoins

/-- info: 'Membership.Zk.Compose.toWords_wTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms toWords_wTable

end Membership.Zk.Compose

end
