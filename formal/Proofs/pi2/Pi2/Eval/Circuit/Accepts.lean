module

public import Pi2.Eval.Circuit.Claims

/-!
# `Pi2.Circuit.Accepts`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.Accepts` that `pi2-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.Accepts`), so that the runner compiles no proof module.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi2 Spec.Pi2.Compile Lay

/-- The compiler's trace of the deployed run. -/
def runTrace (rows : Rows) (graph : Spec.Pi1.Graph) (iv : Spec.Bytes) : Trace :=
  let pi1 := Pi1Record.ofGraph graph iv
  ((compileSteps pi1 (hashedOf rows.logWidth pi1)).run (emptySt rows.logWidth)).1

/-- The trace's limbs as the stop set of the nodes' linear forms. -/
def runStop (tr : Trace) : Nat → Bool := let S := limbSet tr; fun u ↦ S.contains u

/-- π1's claims name nodes of its graph. -/
def callsOk (graph : Spec.Pi1.Graph) : Bool :=
  graph.calls.all (·.all fun w ↦ match w with
    | .node id => decide (id < graph.nodes.size)
    | _ => true)

/-- **The evaluated check of π2's compiled circuit against π1's recorded graph.** -/
def acceptsCheck (rows : Rows) (graph : Spec.Pi1.Graph) (iv : Spec.Bytes) : Bool :=
  let pi1 := Pi1Record.ofGraph graph iv
  let c := (deployedRun rows graph iv).1
  let s := (deployedRun rows graph iv).2
  let F := flowOf c s
  let tr := runTrace rows graph iv
  let insts := runInsts rows s
  let stop := runStop tr
  circuitCheck rows graph iv && typedOk graph && callsOk graph && graph.nonzero.isEmpty &&
    tr.nodes == (expand pi1).1 && tr.map == (expand pi1).2 && tr.hashed.size == graph.streamLen &&
    tr.map.size == graph.nodes.size && tr.live.size == tr.nodes.size &&
    bitsCheck c F tr &&
    (List.range tr.nodes.size).all (fun id ↦ !(tr.live.getD id false) || nodeCheck c F tr insts stop iv id) &&
    stmtPortOk c F tr && zeroPortsOk c F tr graph &&
    c.hashed == tr.claims.map (·.call) &&
    tr.claims.zipIdx.all fun (cr, i) ↦ claimOk c F tr insts stop graph i cr

variable {rows : Rows} {graph : Spec.Pi1.Graph} {iv : Spec.Bytes}

end Pi2.Circuit

end
