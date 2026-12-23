module

public import Pi2.Circuit.Claims

/-!
# π2's compiled circuit computes π1's recorded graph

`acceptsCheck rows graph iv`, evaluable (`lake exe pi2-graph-check`), gathers the checks the end fact takes: the
circuit's (`circuitCheck`: the flow and the Keccak-f instances), the trace's (it replays the expansion, every live node,
the free bits, the ports, the hashed claims) and π1's graph's (`typedOk`, no nonzero check, the stream's length).
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi2 Spec.Pi2.Compile Lay

/-- The compiler's trace of the deployed run. -/
def runTrace (rows : Rows) (graph : Spec.Pi1.Graph) (iv : Spec.Bytes) : Trace :=
  let pi1 := Pi1Record.ofGraph graph iv
  traceOf rows.logWidth pi1 (chosenHashed rows pi1)

/-- The trace's limbs as the stop set of the nodes' linear forms. -/
def runStop (tr : Trace) : Nat → Bool := let S := limbSet tr; fun u ↦ S.contains u

/-- **The evaluated check of π2's compiled circuit against π1's recorded graph.** -/
def acceptsCheck (rows : Rows) (graph : Spec.Pi1.Graph) (iv : Spec.Bytes) : Bool :=
  let pi1 := Pi1Record.ofGraph graph iv
  let (c, s) := deployedRun rows graph iv
  let F := flowOf c s
  let tr := runTrace rows graph iv
  let insts := runInsts rows s
  let stop := runStop tr
  circuitCheck rows graph iv && typedOk graph && graph.nonzero.isEmpty &&
    tr.nodes == (expand pi1).1 && tr.map == (expand pi1).2 && tr.hashed.size == graph.streamLen &&
    tr.map.size == graph.nodes.size && tr.live.size == tr.nodes.size &&
    bitsCheck c F tr &&
    (List.range tr.nodes.size).all (fun id ↦ !(tr.live.getD id false) || nodeCheck c F tr insts stop iv id) &&
    stmtPortOk c F tr && zeroPortsOk c F tr graph &&
    c.hashed == tr.claims.map (·.call) &&
    tr.claims.zipIdx.all fun (cr, i) ↦ claimOk c F tr insts stop graph i cr

end Pi2.Circuit

end
