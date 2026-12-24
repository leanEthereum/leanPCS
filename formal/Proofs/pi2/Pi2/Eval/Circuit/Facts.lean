module

public import Pi2.Eval.Circuit.Cert

/-!
# `Pi2.Circuit.Facts`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.Facts` that `pi2-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.Facts`), so that the runner compiles no proof module.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters LeanVM.Semantics Spec.Pi2 Spec.Pi2.Compile Lay

/-- **The check of π2's compiled circuit** (a part of `acceptsCheck`): the flow of the compiler's run passes, and so
does every Keccak-f instance of the run, D8t's in rows of 8, S32's in rows of 32. -/
def circuitCheck (rows : Rows) (graph : Spec.Pi1.Graph) (iv : Spec.Bytes) : Bool :=
  let (c, s) := deployedRun rows graph iv
  let f := flowOf c s
  f.ok c && match rows with
    | .eight => (d8InstsOf s).all (d8InstOk c f ·)
    | .thirtyTwo => (s32InstsOf s).all (s32InstOk c f ·)

variable {rows : Rows} {graph : Spec.Pi1.Graph} {iv : Spec.Bytes} {w : Nat → K}

/-- The compiler's run's flow. -/
def runFlow (rows : Rows) (graph : Spec.Pi1.Graph) (iv : Spec.Bytes) : Flow :=
  flowOf (deployedRun rows graph iv).1 (deployedRun rows graph iv).2

end Pi2.Circuit

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi2 Lay

/-- The index of the first port of a source. -/
def portOf (c : Layout.Circuit) (src : Layout.Source) : Nat := (c.ports.findIdx? (·.source == src)).getD 0

end Pi2.Circuit

end
