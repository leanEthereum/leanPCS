import Pi2.Eval.Complete.Witness.Check
import Test.Fast.Pi2Proofs

/-!
# `pi2-witness-check`: π2's honest witness's check at the deployed setup commitments

For both folds' deployments (`Pi2.Sound.deployedSetups`: π1's recorded verifier at the reference shape and setup
commitment, and at the benchmark's; D8t's rows of 8 and S32's of 32), evaluates `Pi2.Complete.witnessCheck`, the
hypothesis `witness` of `EipFormal.RecursionHypotheses`, by its parts (`Pi2.Complete.witnessParts`, whose conjunction
it is: `witnessCheck_eq_parts`), each a task, with their times. Arguments: label prefixes to run (default: all four);
`--skip-sound` leaves soundness's `setupCheck` out (the verdict is then partial); `--points` evaluates instead
`witnessCheck` at π1 setup commitments other than the deployed one (`otherSetups`: an all-zero root with the answers
`0` and `1`, an all-ones root and answer, the other shape's deployed commitment, and two pseudo-random ones), what the
assumption `Pi2.Complete.WitnessUniform` says of every commitment. The checks run as tasks, together. It exits `1` when
a check run fails; when all hold, `0` if the run is the whole hypothesis (every deployment, `setupCheck` included, at
the deployed commitments) and `2` otherwise (a label, `--skip-sound` or `--points`), printing `partial` there.
-/

open Spec Spec.Pi2 Pi2.Complete

def runs : List (String × Spec.Recursion.Deployment × Spec.LeanPcs.Commitment) :=
  ((Pi2.Sound.deployedSetups .values).zip ["D8t at 128 signatures", "D8t at 8 signatures"] ++
    (Pi2.Sound.deployedSetups .block).zip ["S32 at 128 signatures", "S32 at 8 signatures"]).map fun ((d, s), l) ↦
    (l, d, s)

/-- A 64-bit xorshift step, for the pseudo-random commitments. -/
def xorshift (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  x ^^^ (x <<< 17)

/-- A pseudo-random commitment from a seed: five root words and three limbs, by xorshift. -/
def pseudoSetup (seed : UInt64) : Spec.LeanPcs.Commitment :=
  let w := ((List.range 8).foldl (fun (acc : List UInt64 × UInt64) _ ↦
    let x := xorshift acc.2; (acc.1 ++ [x], x)) ([], seed)).1
  ⟨Vector.ofFn fun (i : Fin 5) ↦ w.getD i.val 0,
    Spec.Field.E.ofLimbs (.ofLane (w.getD 5 0)) (.ofLane (w.getD 6 0)) (.ofLane (w.getD 7 0))⟩

/-- **The other π1 setup commitments** `--points` evaluates `witnessCheck` at, for a deployment whose deployed one is
`deployed`: degenerate roots and answers, the other shape's deployed commitment, and two pseudo-random ones. -/
def otherSetups (deployed : Spec.LeanPcs.Commitment) : List (String × Spec.LeanPcs.Commitment) :=
  let ones : UInt64 := 0xffffffffffffffff
  let other := if deployed.root == Spec.Pi1.Data.setupReference.root then Spec.Pi1.Data.setupBench8
    else Spec.Pi1.Data.setupReference
  [("zero root, answer 0", ⟨Vector.replicate 5 0, Spec.Field.E.ofLimbs (.ofLane 0) (.ofLane 0) (.ofLane 0)⟩),
    ("zero root, answer 1", ⟨Vector.replicate 5 0, Spec.Field.E.ofLimbs (.ofLane 1) (.ofLane 0) (.ofLane 0)⟩),
    ("all-ones root and answer",
      ⟨Vector.replicate 5 ones, Spec.Field.E.ofLimbs (.ofLane ones) (.ofLane ones) (.ofLane ones)⟩),
    ("the other shape's deployed commitment", other),
    ("pseudo-random 1", pseudoSetup 0x9e3779b97f4a7c15),
    ("pseudo-random 2", pseudoSetup 0x2545f4914f6cdd1d)]

/-- A part's value, computed by a task, and the line that reports it with its time. -/
def timed (label : String) (f : Unit → Bool) : IO (Task (Bool × String)) :=
  IO.asTask (prio := .dedicated) (do
    let t0 ← IO.monoMsNow
    let a := f ()
    return (a, s!"  {label}: {a} ({(← IO.monoMsNow) - t0} ms)")) |>.map fun t ↦ t.map fun r ↦ match r with
      | .ok v => v
      | .error _ => (false, s!"  {label}: failed")

/-- One check of `witnessCheck d s` by its parts (soundness's left out with `skipSound`): its lines and its verdict. -/
def runOne (skipSound : Bool) (label : String) (d : Spec.Recursion.Deployment) (s : Spec.LeanPcs.Commitment) :
    IO (List String × Bool) := do
  let p := planAt d.fold d.pi1Shape Spec.Pi1.Data.programIv s
  let parts := (witnessParts d s).filter fun c ↦ !(skipSound && c.1 == "soundness's setupCheck")
  let tasks ← parts.mapM fun (l, f) ↦ timed l f
  let results := tasks.map Task.get
  let ok := results.all (·.1)
  let plan := s!"  the plan: {p.state.producer.size} values, {p.given.size} given, 2^{p.layout.logN} positions"
  let verdict := if skipSound then s!"{label}: witnessCheck partial (setupCheck skipped), the rest {ok}"
    else s!"{label}: witnessCheck {ok}"
  return ([label, plan] ++ results.map (·.2) ++ [verdict], ok)

def main (args : List String) : IO UInt32 := do
  let skipSound := args.contains "--skip-sound"
  let points := args.contains "--points"
  let labels := args.filter fun a ↦ a != "--skip-sound" && a != "--points"
  let selected := runs.filter fun (label, _, _) ↦ labels.isEmpty || labels.any (label.startsWith ·)
  let checks := if points then selected.flatMap fun (label, d, s) ↦
      (otherSetups s).map fun (pl, s') ↦ (s!"{label}, π1's setup commitment: {pl}", d, s')
    else selected
  if selected.isEmpty then
    IO.println "FAIL no deployment matches"
    return 1
  let tasks ← checks.mapM fun (label, d, s) ↦ IO.asTask (prio := .dedicated) (runOne skipSound label d s)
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
  let isPartial := skipSound || points || selected.length < runs.length
  if isPartial then
    IO.println s!"partial: {selected.length} of {runs.length} deployments\
      {if skipSound then ", setupCheck skipped" else ""}{if points then ", at other commitments" else ""}"
  return if failed then 1 else if isPartial then 2 else 0
