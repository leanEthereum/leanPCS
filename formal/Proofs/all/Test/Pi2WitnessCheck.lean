import Pi2.Complete.Witness.Check
import Test.Fast.Pi2Proofs

/-!
# `pi2-witness-check`: π2's honest witness's check at the deployed setup commitments

For both folds' deployments (`Pi2.Sound.deployedSetups`: π1's recorded verifier at the reference shape and setup
commitment, and at the benchmark's; D8t's rows of 8 and S32's of 32), prints `Pi2.Complete.witnessCheck`, the
hypothesis of `Pi2.Complete.witnessFacts` and `Pi2.Complete.witnessFacts_wPoly` (with `Pi2.Complete.WitnessUniform`),
its parts and their times. Arguments: label prefixes to run (default: all four). The deployments and their parts run
as tasks, together.
-/

open Spec Spec.Pi2 Spec.Pi2.Compile Pi2.Circuit Pi2.Complete

def runs : List (String × Spec.Recursion.Deployment × LeanPcs.Commitment) :=
  ((Pi2.Sound.deployedSetups .values).zip ["D8t at 128 signatures", "D8t at 8 signatures"] ++
    (Pi2.Sound.deployedSetups .block).zip ["S32 at 128 signatures", "S32 at 8 signatures"]).map fun ((d, s), l) ↦
    (l, d, s)

/-- A part's value, computed by a task, and the line that reports it with its time. -/
def timed {α : Type} [Inhabited α] (label : String) (f : Unit → α) (show_ : α → String) : IO (Task (α × String)) :=
  IO.asTask (prio := .dedicated) (do
    let t0 ← IO.monoMsNow
    let a := f ()
    let line := s!"  {label}: {show_ a} ({(← IO.monoMsNow) - t0} ms)"
    return (a, line)) |>.map fun t ↦ t.map fun r ↦ match r with
      | .ok v => v
      | .error _ => (default, s!"  {label}: failed")

/-- One deployment's check: its lines and its verdict. The parts run as tasks, together. -/
def runOne (args : List String) (label : String) (d : Spec.Recursion.Deployment) (s : LeanPcs.Commitment) :
    IO (List String × Bool) := do
  let graph := Spec.Pi1.record d.pi1Shape s
  let iv := Spec.Pi1.contractIv d.pi1Shape Security.Recursion.programIv s
  let soundT ← if args.contains "--skip-sound" then pure (Task.pure (true, "")) else
    timed "soundness's setupCheck" (fun _ ↦ Pi2.Sound.setupCheck d s) toString
  let p := planAt d.fold d.pi1Shape Security.Recursion.programIv s
  let F := runFlow d.fold.rows graph iv
  let tr := runTrace d.fold.rows graph iv
  let st := p.state
  let rows := rowMap st
  let invRow := invRowOf rows (2 ^ (p.layout.logN - st.logWidth))
  let ends := freeEndValues st
  let given := givenMap p
  let checks : List (String × (Unit → Bool)) := [("rowsOk", fun _ ↦ rowsOk p rows invRow),
      ("wordsOk", fun _ ↦ wordsOk p given),
      ("slotsOk", fun _ ↦ slotsOk p rows invRow ends given),
      ("reachOk", fun _ ↦ reachOk p invRow ends (sinvOf p.layout)),
      ("givensStreamOk", fun _ ↦ givensStreamOk p invRow ends given F tr),
      ("givensPublicOk", fun _ ↦ givensPublicOk p invRow ends given F tr),
      ("givensFreeOk", fun _ ↦ givensFreeOk p rows invRow ends given F tr),
      ("portsKindOk", fun _ ↦ portsKindOk p F tr graph), ("oneOk", fun _ ↦ oneOk p invRow ends given)]
  let parts ← checks.mapM fun (l, f) ↦ timed l f toString
  let (sound, soundLine) := soundT.get
  let results := parts.map Task.get
  let ok := sound && results.all (·.1)
  let plan := s!"  the plan: {p.state.producer.size} values, {p.given.size} given, 2^{p.layout.logN} positions"
  let lines := [label, plan] ++
    (if soundLine.isEmpty then [] else [soundLine]) ++ results.map (·.2) ++ [s!"{label}: witnessCheck {ok}"]
  return (lines, ok)

def main (args : List String) : IO UInt32 := do
  let labels := args.filter (· != "--skip-sound")
  let selected := runs.filter fun (label, _, _) ↦ labels.isEmpty || labels.any (label.startsWith ·)
  let tasks ← selected.mapM fun (label, d, s) ↦ IO.asTask (prio := .dedicated) (runOne args label d s)
  let mut failed := false
  for t in tasks do
    match ← IO.wait t with
    | .ok (lines, ok) =>
      for l in lines do IO.println l
      (← IO.getStdout).flush
      if !ok then failed := true
    | .error e =>
      IO.println s!"error: {e}"
      failed := true
  return if failed then 1 else 0
