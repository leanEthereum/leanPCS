-- New here: the prover's values at t, counted by the kernel.
module

public import Pi1.Complete.Core.Rel.Count
-- The tables' column names are strings (`SHA3`'s built with `s!`); the kernel evaluates their tests with core's bodies.
import all Init.Data.String.Basic
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.Repr
import all Init.Data.ToString.Basic

/-!
# The values at `t`, counted

The prover sends `118` values at `t` (`valuesAt_length`: `proverReads` of the six tables, `111`, then seven), and
the prover's count of each table's values is the verifier's (`readsAgree_eq`), both by the kernel.
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover

set_option maxRecDepth 100000 in
/-- **The prover's values for the six tables**: `111`. -/
theorem proverReads_sum : (Spec.KeccakVm.tables.map Pi1.Complete.Core.proverReads).sum = 111 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The prover sends what the verifier reads**, table by table (`Core.readsAgree`, evaluated by the kernel). -/
theorem readsAgree_eq : Core.readsAgree = true := by decide +kernel

/-- **The prover sends `118` values at `t`.** -/
theorem valuesAt_length (trace : Trace) (c1 setup : Array K) (c2 : C2Data) (alphas : List E) (beta t : E) :
    (valuesAt trace c1 setup c2 alphas beta t).length = 118 := by
  rw [Core.valuesAt_length', proverReads_sum]

end Pi1.Complete

end

/-- info: 'Pi1.Complete.valuesAt_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.valuesAt_length

/-- info: 'Pi1.Complete.readsAgree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.readsAgree_eq
