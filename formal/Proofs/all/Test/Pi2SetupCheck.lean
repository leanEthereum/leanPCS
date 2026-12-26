module

public import Spec.Pi2.Prover
public import Test.Fast.Contracts
public import Spec.Recursion
public import Spec.Frame.Oracle

/-!
# `pi2-setup-check`: π2's setup commitments, computed in Lean

For the four deployments (D8t and S32, at 128 and 8 signatures: `Spec.Recursion.reference`, `bench8`): `σ` (the
compiler's, `Circuit.sigma`) against the written hash (`sigmaHashOf`), then `decide` of
`Security.Contracts.Pi2SetupHolds`: the setup's words (`Spec.Pi2.setupWords`) committed by leanPCS's prover over
Keccak-f[1600] at the circuit's `setupShape` are the deployed setup commitment the Rust writes (`Spec.Pi2.Data.setup*`,
`prover::Setup::new`). At 128 signatures that is the hypothesis `pi2Setups` of `EipFormal.RecursionHypotheses`.
Arguments: label prefixes to run (default: all four), checked by tasks, together; it exits `0` exactly when every
check run holds, and says so when not all four ran.
-/

open Spec.Pi2

def deployments : List (String × Spec.Recursion.Deployment) :=
  [("D8t at 8 signatures", Spec.Recursion.bench8 .values), ("S32 at 8 signatures", Spec.Recursion.bench8 .block),
   ("D8t at 128 signatures", Spec.Recursion.reference .values),
   ("S32 at 128 signatures", Spec.Recursion.reference .block)]

/-- One deployment's check: its lines and its verdict. -/
def runOne (label : String) (d : Spec.Recursion.Deployment) : IO (List String × Bool) := do
  let c := d.inst.circuit
  let t0 ← IO.monoMsNow
  let sigmaOk := c.sigma.size == 2 ^ c.logN && sigmaHashOf c.sigma == c.sigmaHash
  let t1 ← IO.monoMsNow
  let ok := decide (Security.Contracts.Pi2SetupHolds d)
  let t2 ← IO.monoMsNow
  let sigmaLine := if sigmaOk then "agrees with its hash" else "DISAGREES"
  return ([s!"{label}: σ ({c.sigma.size} tags) {sigmaLine} ({t1 - t0} ms)",
    s!"  Pi2SetupHolds (the setup commitment): {if ok then "agrees" else "DISAGREES"} ({t2 - t1} ms)"], sigmaOk && ok)

/-- The deployments checked by tasks, together; their lines printed in order. -/
public def main (args : List String) : IO UInt32 := do
  let selected := deployments.filter fun (label, _) ↦ args.isEmpty || args.any (label.startsWith ·)
  let tasks ← selected.mapM fun (label, d) ↦ IO.asTask (prio := .dedicated) (runOne label d)
  let mut failed := false
  for t in tasks do
    match ← IO.wait t with
    | .ok (lines, ok) =>
      for l in lines do IO.println l
      (← IO.getStdout).flush
      failed := failed || !ok
    | .error e =>
      IO.println s!"error: {e}"
      failed := true
  if selected.isEmpty then
    IO.println "FAIL no deployment matches"
    return 1
  if selected.length < deployments.length then
    IO.println s!"partial: {selected.length} of {deployments.length} deployments checked"
  return if failed then 1 else 0
