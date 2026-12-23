import Pi2
import Spec.Recursion

/-!
# `pi2-graph-check`: the node checks of π2's compiled circuit, on the deployed circuits

For each fold and shape: the compiler's run and its trace (`Pi2.Circuit.traceOf`), the flow, the Keccak-f instances;
prints how many live nodes of the expanded graph pass `Pi2.Circuit.nodeCheck`, the first failing ones, and
`Pi2.Circuit.bitsCheck`. Arguments: label prefixes to run (default: all four).
-/

open Spec Spec.Pi2 Spec.Pi2.Compile Pi2.Circuit

def deployments : List (String × Spec.Recursion.Deployment × Spec.Pi1.Graph) :=
  [("D8t at 8 signatures", Spec.Recursion.bench8 .values, Spec.Pi1.Data.graph8),
   ("S32 at 8 signatures", Spec.Recursion.bench8 .sumcheck, Spec.Pi1.Data.graph8),
   ("D8t at 128 signatures", Spec.Recursion.reference .values, Spec.Pi1.Data.graph),
   ("S32 at 128 signatures", Spec.Recursion.reference .sumcheck, Spec.Pi1.Data.graph)]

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
    let rows := d.fold.rows
    let pi1 := Pi1Record.ofGraph g iv
    let hashed := chosenHashed rows pi1
    let (c, s) := deployedRun rows g iv
    let F := flowOf c s
    let tr := traceOf rows.logWidth pi1 hashed
    let insts := runInsts rows s
    let S := limbSet tr
    let stop := fun u ↦ S.contains u
    IO.println s!"{label}: {tr.nodes.size} expanded nodes, {insts.size} Keccak-f instances, hashed {hashed}"
    (← IO.getStdout).flush
    let t1 ← IO.monoMsNow
    let live := (List.range tr.nodes.size).filter fun id ↦ tr.live.getD id false
    let bad := live.filter fun id ↦ !nodeCheck c F tr insts stop iv id
    let t2 ← IO.monoMsNow
    IO.println s!"  live nodes {live.length}, failing {bad.length} (setup {t1 - t0} ms, nodes {t2 - t1} ms)"
    for id in bad.take 12 do
      IO.println s!"    node {id}: {kind (tr.nodes.getD id default)}"
    let b := bitsCheck c F tr
    IO.println s!"  bitsCheck: {b}"
    (← IO.getStdout).flush
    if !bad.isEmpty || !b then failed := true
  return if failed then 1 else 0
