-- New here: the honest prover sends at `t` as many values as the verifier reads.
module

public import Pi1.Complete.Core.Rel.Statement

/-!
# The values at `t`, counted

The verifier reads at `t` each table's sent columns and the fingerprints `linearise` leaves terms in
(`Pi1.Sound.Code.tableReadsE`), then seven values; the prover sends each table's sent columns' values and the
fingerprints of the tuples that read an unsent column (`Spec.Pi1.Prover.readsUnsent`), then the same seven.
**`proverReads_eq`**: table by table the two counts agree (evaluated on the six tables); **`valuesAt_length`**: the
prover sends `Σ tableReadsE + 7` values.
-/

@[expose] public section

namespace Pi1.Complete.Core

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code

/-- A table's sent columns as `valuesAt` marks them. -/
def sentMarks (table : Spec.KeccakVm.Table) : Array Bool :=
  Array.ofFn (n := table.width) fun c ↦ (sentColumns table).contains c.val

/-- **The values the prover sends for a table** at `t`. -/
def proverReads (table : Spec.KeccakVm.Table) : Nat :=
  (sentColumns table).length + ((table.flushes.pull.zip table.flushes.push).map fun (pulled, pushed) ↦
    (if readsUnsent pulled (sentMarks table) then 1 else 0) +
      (if readsUnsent (flushDifference pushed pulled) (sentMarks table) then 1 else 0)).sum

/-- **Table by table, the prover sends what the verifier reads**: an evaluated check on the six tables (the
counts of `readsUnsent` and of `linearise`'s terms agree when no tuple has a product of two unsent columns). -/
def readsAgree : Bool := Spec.KeccakVm.tables.map proverReads == Spec.KeccakVm.tables.map tableReadsE

theorem proverReads_eq (h : readsAgree = true) :
    Spec.KeccakVm.tables.map proverReads = Spec.KeccakVm.tables.map tableReadsE := by
  simpa [readsAgree] using h

theorem length_flatMap_pairs {α : Type} (l : List (α × α)) (f g : α → α → Bool) (x y : α → α → E) :
    (l.flatMap fun (a, b) ↦ (if f a b then [x a b] else []) ++ (if g a b then [y a b] else [])).length =
      (l.map fun (a, b) ↦ (if f a b then 1 else 0) + (if g a b then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
    congr 1
    split <;> split <;> simp

set_option maxRecDepth 100000 in
/-- **The prover sends `Σ proverReads + 7` values at `t`.** -/
theorem valuesAt_length' (trace : Trace) (c1 setup : Array K) (c2 : C2Data) (alphas : List E) (beta t : E) :
    (valuesAt trace c1 setup c2 alphas beta t).length = (Spec.KeccakVm.tables.map proverReads).sum + 7 := by
  simp only [valuesAt, List.length_append, List.length_flatMap, List.length_cons, List.length_nil,
    List.length_map]
  congr 2
  refine List.map_congr_left fun table _ ↦ ?_
  unfold proverReads sentMarks
  congr 1
  refine congrArg List.sum (List.map_congr_left fun pp _ ↦ ?_)
  obtain ⟨pulled, pushed⟩ := pp
  split <;> split <;> simp_all

/-- **The prover sends `Σ tableReadsE + 7` values at `t`**, given the evaluated `readsAgree`. -/
theorem valuesAt_length (h : readsAgree = true) (trace : Trace) (c1 setup : Array K) (c2 : C2Data)
    (alphas : List E) (beta t : E) :
    (valuesAt trace c1 setup c2 alphas beta t).length = (Spec.KeccakVm.tables.map tableReadsE).sum + 7 := by
  rw [valuesAt_length', proverReads_eq h]

end Pi1.Complete.Core

end

/-- info: 'Pi1.Complete.Core.valuesAt_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.valuesAt_length
