import Pi2.Circuit
import Spec.Recursion

/-!
# `pi2-graph-check`: the check π2's compiled-circuit end fact takes, on the deployed circuits

For each fold and shape (`Spec.Recursion.deploymentsAgree`'s four deployments, π1's recorded graph and contract IV):
prints `Pi2.Circuit.acceptsCheck`, the hypothesis of `Pi2.Circuit.pi2CircuitAccepts_of_check` (and, when it fails,
its components). Arguments: label prefixes to run (default: all four).
-/

open Spec Spec.Pi2 Spec.Pi2.Compile Pi2.Circuit

def deployments : List (String × Spec.Recursion.Deployment × Spec.Pi1.Graph) :=
  [("D8t at 8 signatures", Spec.Recursion.bench8 .values, Spec.Pi1.Data.graph8),
   ("S32 at 8 signatures", Spec.Recursion.bench8 .block, Spec.Pi1.Data.graph8),
   ("D8t at 128 signatures", Spec.Recursion.reference .values, Spec.Pi1.Data.graph),
   ("S32 at 128 signatures", Spec.Recursion.reference .block, Spec.Pi1.Data.graph)]

def kind : Spec.Pi1.Node → String
  | .const .. => "const" | .statement .. => "statement" | .input o l => s!"input {o} {l}" | .add .. => "add"
  | .mul .. => "mul" | .seed => "seed" | .hash .. => "hash" | .low .. => "low" | .narrow .. => "narrow"
  | .wide .. => "wide" | .bits .. => "bits" | .ringWeight .. => "ringWeight"

def main (args : List String) : IO UInt32 := do
  let mut failed := false
  for (label, d, g) in deployments do
    if !args.isEmpty && !args.any (label.startsWith ·) then continue
    let t0 ← IO.monoMsNow
    let iv := d.inst.pi1Iv
    let acc := acceptsCheck d.fold.rows g iv
    let t1 ← IO.monoMsNow
    IO.println s!"{label}: acceptsCheck {acc} ({t1 - t0} ms)"
    (← IO.getStdout).flush
    if acc then continue
    failed := true
    -- The components, to locate a failure.
    let rows := d.fold.rows
    let pi1 := Pi1Record.ofGraph g iv
    let (c, s) := deployedRun rows g iv
    let F := flowOf c s
    let tr := runTrace rows g iv
    let insts := runInsts rows s
    let stop := runStop tr
    let pi1e := expand pi1
    IO.println s!"  circuitCheck {circuitCheck rows g iv}, typedOk {typedOk g}, callsOk {callsOk g}, nonzero empty {g.nonzero.isEmpty}, nodes {tr.nodes == pi1e.1}, map {tr.map == pi1e.2}, streamLen {tr.hashed.size == g.streamLen}"
    let bad := (List.range tr.nodes.size).filter fun id ↦ tr.live.getD id false && !nodeCheck c F tr insts stop iv id
    IO.println s!"  bitsCheck {bitsCheck c F tr}, failing nodes {bad.take 12 |>.map fun id ↦ (id, kind (tr.nodes.getD id default))}"
    IO.println s!"  stmtPortOk {stmtPortOk c F tr}, zeroPortsOk {zeroPortsOk c F tr g}, hashed {c.hashed == tr.claims.map (·.call)}"
    for (cr, i) in tr.claims.zipIdx do
      IO.println s!"  claim {i} (call {cr.call}): claimOk {claimOk c F tr insts stop g i cr}, hashOk {hashOk c F insts i cr}"
  return if failed then 1 else 0
