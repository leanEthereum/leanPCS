import Pi2
import Spec.Recursion

/-!
# `pi2-circuit-check`: the checks π2's circuit facts take, on the deployed circuits

For each fold and shape (`Spec.Recursion.deploymentsAgree`'s four deployments), the circuit `Spec.Pi2.compileLayout`
makes of π1's recorded graph, and the certificates of the same run (`Pi2.Circuit.Cert`): prints each check's verdict.
-/

open Spec Spec.Pi2 Pi2.Circuit

def deployments : List (String × Spec.Recursion.Deployment × Spec.Pi1.Graph) :=
  [("D8t at 8 signatures", Spec.Recursion.bench8 .values, Spec.Pi1.Data.graph8),
   ("S32 at 8 signatures", Spec.Recursion.bench8 .sumcheck, Spec.Pi1.Data.graph8),
   ("D8t at 128 signatures", Spec.Recursion.reference .values, Spec.Pi1.Data.graph),
   ("S32 at 128 signatures", Spec.Recursion.reference .sumcheck, Spec.Pi1.Data.graph)]

def main (args : List String) : IO UInt32 := do
  let mut failed := false
  for (label, d, g) in deployments do
    if !args.isEmpty && !args.any (label.startsWith ·) then continue
    let t0 ← IO.monoMsNow
    let (c, s) := deployedRun d.fold.rows g d.inst.pi1Iv
    IO.println s!"{label}: log N {c.logN}, {c.blocks.length} blocks, {s.producer.size} values"
    let t1 ← IO.monoMsNow
    let f := flowOf c s
    let ok := f.ok c
    let t2 ← IO.monoMsNow
    IO.println s!"  flow ok: {ok} (compile {t1 - t0} ms, check {t2 - t1} ms)"
    if !ok then
      failed := true
      let bad := (List.range (Lay.size c)).filter (fun q ↦ !(f.placeOk c q)) |>.take 5
      IO.println s!"  first failing placements: {bad}"
  return if failed then 1 else 0
