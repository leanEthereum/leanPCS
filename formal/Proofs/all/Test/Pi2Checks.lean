import Pi2.Sound.Checks

/-!
# `pi2-checks`: π2's checks at the deployed setup commitments

For each fold and deployment (`Pi2.Sound.deployedSetups`: π1's recorded verifier at the reference shape and setup
commitment, and at the benchmark's), prints `Pi2.Sound.setupCheck`, the hypothesis of `Pi2.Sound.checks` (with
`Pi2.Sound.SetupUniform`), and, when it fails, its components. Arguments: label prefixes to run (default: all four).
-/

open Spec Spec.Pi2 Pi2.Circuit Pi2.Sound

def runs : List (String × Spec.Recursion.Deployment × LeanPcs.Commitment) :=
  [("D8t", Fold.values), ("S32", Fold.block)].flatMap fun (label, fold) ↦
    (deployedSetups fold).zip [" at 128 signatures", " at 8 signatures"] |>.map fun ((d, s), at_) ↦
      (label ++ at_, d, s)

def main (args : List String) : IO UInt32 := do
  let mut failed := false
  for (label, d, s) in runs do
    if !args.isEmpty && !args.any (label.startsWith ·) then continue
    let t0 ← IO.monoMsNow
    let ok := setupCheck d s
    let t1 ← IO.monoMsNow
    IO.println s!"{label}: setupCheck {ok} ({t1 - t0} ms)"
    (← IO.getStdout).flush
    if ok then continue
    failed := true
    let graph := Spec.Pi1.record d.pi1Shape s
    let iv := Spec.Pi1.contractIv d.pi1Shape Security.Recursion.programIv s
    let rows := d.fold.rows
    let L := compileLayout rows graph iv
    let C := adapt L
    let F := runFlow rows graph iv
    let tr := runTrace rows graph iv
    IO.println s!"  acceptsCheck {acceptsCheck rows graph iv}"
    IO.println s!"  logN {L.logN}, logWidth {L.logWidth}, fold {(VerifierSpec.of C).fold == d.fold}, reads {C.reads == [.hash, .hash, .hash]}, calls {L.calls.isEmpty}, hashed {L.hashed}, graph calls {graph.calls.length}, kappa {L.kappa.all (·.2 == 0)}"
    IO.println s!"  blocksOk {blocksOk L}, pairsOk {pairsOk L C}, shapeOk {shapeOk C}, sigmaOk {sigmaOk L}, portsOk {portsOk L}, streamOk {streamOk L F tr}"
  return if failed then 1 else 0
