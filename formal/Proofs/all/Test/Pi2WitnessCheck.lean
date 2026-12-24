import Pi2
import Test.Fast.Pi2Proofs

/-!
# `pi2-witness-check`: π2's honest witness's check at the deployed setup commitments

For both folds' deployments (`Pi2.Sound.deployedSetups`: π1's recorded verifier at the reference shape and setup
commitment, and at the benchmark's; D8t's rows of 8 and S32's of 32), prints `Pi2.Complete.witnessCheck`, the
hypothesis of `Pi2.Complete.witnessFacts` and `Pi2.Complete.witnessFacts_wPoly` (with `Pi2.Complete.WitnessUniform`),
its parts and their times. Arguments: label prefixes to run (default: all four).
-/

open Spec Spec.Pi2 Spec.Pi2.Compile Pi2.Circuit Pi2.Complete

def runs : List (String × Spec.Recursion.Deployment × LeanPcs.Commitment) :=
  ((Pi2.Sound.deployedSetups .values).zip ["D8t at 128 signatures", "D8t at 8 signatures"] ++
    (Pi2.Sound.deployedSetups .block).zip ["S32 at 128 signatures", "S32 at 8 signatures"]).map fun ((d, s), l) ↦
    (l, d, s)

def timed {α : Type} (label : String) (f : Unit → α) (show_ : α → String) : IO α := do
  let t0 ← IO.monoMsNow
  let a := f ()
  IO.println s!"  {label}: {show_ a} ({(← IO.monoMsNow) - t0} ms)"
  (← IO.getStdout).flush
  return a

def main (args : List String) : IO UInt32 := do
  let mut failed := false
  for (label, d, s) in runs do
    let labels := args.filter (· != "--skip-sound")
    if !labels.isEmpty && !labels.any (label.startsWith ·) then continue
    IO.println label
    let graph := Spec.Pi1.record d.pi1Shape s
    let iv := Spec.Pi1.contractIv d.pi1Shape Security.Recursion.programIv s
    let sound ← if args.contains "--skip-sound" then pure true else
      timed "soundness's setupCheck" (fun _ ↦ Pi2.Sound.setupCheck d s) toString
    let p ← timed "the plan" (fun _ ↦ planAt d.fold d.pi1Shape Security.Recursion.programIv s)
      fun p ↦ s!"{p.state.producer.size} values, {p.given.size} given, 2^{p.layout.logN} positions"
    let F ← timed "the flow" (fun _ ↦ runFlow d.fold.rows graph iv) fun F ↦ s!"{F.cell.size}"
    let tr ← timed "the trace" (fun _ ↦ runTrace d.fold.rows graph iv) fun tr ↦ s!"{tr.nodes.size} nodes"
    let st := p.state
    let rows := rowMap st
    let invRow := invRowOf rows (2 ^ (p.layout.logN - st.logWidth))
    let ends := freeEndValues st
    let given := givenMap p
    let r1 ← timed "rowsOk" (fun _ ↦ rowsOk p rows invRow) toString
    let r2 ← timed "wordsOk" (fun _ ↦ wordsOk p given) toString
    let r3 ← timed "slotsOk" (fun _ ↦ slotsOk p rows invRow ends given) toString
    let r4 ← timed "reachOk" (fun _ ↦ reachOk p invRow ends (sinvOf p.layout)) toString
    let r5a ← timed "givensStreamOk" (fun _ ↦ givensStreamOk p invRow ends given F tr) toString
    let r5b ← timed "givensPublicOk" (fun _ ↦ givensPublicOk p invRow ends given F tr) toString
    let r5c ← timed "givensFreeOk" (fun _ ↦ givensFreeOk p rows invRow ends given F tr) toString
    let r5 := r5a && r5b && r5c
    let r6 ← timed "portsKindOk" (fun _ ↦ portsKindOk p F tr graph) toString
    let r7 ← timed "oneOk" (fun _ ↦ oneOk p invRow ends given) toString
    let ok := sound && r1 && r2 && r3 && r4 && r5 && r6 && r7
    IO.println s!"{label}: witnessCheck {ok}"
    if !ok then failed := true
  return if failed then 1 else 0
