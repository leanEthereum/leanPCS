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
    let pi1e := expand pi1
    IO.println s!"  typedOk {Pi2.Circuit.typedOk g}, nonzero empty {g.nonzero.isEmpty}, nodes {tr.nodes == pi1e.1}, map {tr.map == pi1e.2}, streamLen {tr.hashed.size == g.streamLen}, sizes {tr.map.size == g.nodes.size && tr.live.size == tr.nodes.size}"
    IO.println s!"  stmtPortOk {stmtPortOk c F tr}, zeroPortsOk {zeroPortsOk c F tr g}, hashed {c.hashed == tr.claims.map (·.call)}"
    for (cr, i) in tr.claims.zipIdx do
      let words := g.calls.getD cr.call []
      let ch := claimChunks tr.map words
      let detail := match ch with
        | none => "no chunks"
        | some chunks =>
          let (bits, frees) := chunksBits tr chunks 0
          let mb := (bits.zipIdx.filter fun (bt, j) ↦ !mbitOk c F tr cr (cr.message.getD j .zero) bt).map (fun (p : Pi2.Circuit.MBit × Nat) ↦ p.2)
          let fr := (cr.free.zip frees).all fun (fe, x) ↦ freeOk c F tr stop fe x
          s!"msg {cr.message.size}/{bits.length}, free {cr.free.length}/{frees.length} ok {fr}, bad bits {mb.take 5}, hashOk {hashOk c F insts i cr}"
      IO.println s!"  claim {i} (call {cr.call}): claimOk {claimOk c F tr insts stop g i cr}; {detail}"
    (← IO.getStdout).flush
    let t3 ← IO.monoMsNow
    let acc := acceptsCheck d.fold.rows g iv
    let t4 ← IO.monoMsNow
    IO.println s!"  acceptsCheck: {acc} ({t4 - t3} ms)"
    (← IO.getStdout).flush
    if !bad.isEmpty || !b || !acc then failed := true
  return if failed then 1 else 0
