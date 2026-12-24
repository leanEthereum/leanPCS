module

public import Spec.Pi2.Prover
public import Test.Fast.Pi2
public import Spec.Pi2.Data.D8tCircuit
public import Spec.Pi2.Data.S32Circuit
public import Spec.Pi2.Data.Setup
public import Spec.Frame.Oracle

/-!
# `pi2-setup-check`: π2's setup commitments, computed in Lean

For the four deployed circuits (D8t and S32, at 128 and 8 signatures): `σ` (the compiler's, `Circuit.sigma`) against
the written hash (`sigmaHashOf`), then the setup's words (`Spec.Pi2.setupWords`) committed by leanPCS's prover over
Keccak-f[1600] at the circuit's `setupShape`, against the deployed setup commitment the Rust writes
(`Spec.Pi2.Data.setup*`, `prover::Setup::new`). Arguments: label prefixes to run (default: all four). Not part of
the proofs.
-/

open Spec Spec.Pi2

def circuits : List (String × Circuit × LeanPcs.Commitment) :=
  [("D8t at 8 signatures", Data.d8tCircuit8, Data.setupD8t8),
   ("S32 at 8 signatures", Data.s32Circuit8, Data.setupS32_8),
   ("D8t at 128 signatures", Data.d8tCircuit, Data.setupD8t),
   ("S32 at 128 signatures", Data.s32Circuit, Data.setupS32)]

public def main (args : List String) : IO UInt32 := do
  let mut failed := false
  for (label, c, setup) in circuits do
    if !args.isEmpty && !args.any (label.startsWith ·) then continue
    let t0 ← IO.monoMsNow
    let sigmaOk := c.sigma.size == 2 ^ c.logN && sigmaHashOf c.sigma == c.sigmaHash
    let t1 ← IO.monoMsNow
    IO.println s!"{label}: σ ({c.sigma.size} tags) {if sigmaOk then "agrees with its hash" else "DISAGREES"} ({t1 - t0} ms)"
    (← IO.getStdout).flush
    let words := setupWords c
    let w0 := words.toList.headD 0
    let t2 ← IO.monoMsNow
    IO.println s!"  setup words: first {w0.lane} ({t2 - t1} ms)"
    (← IO.getStdout).flush
    let com := (Id.run (LeanPcs.Prover.commit Frame.keccakPermutation c.setupShape words)).map (·.commitment)
    let ok := match com with
      | some com => LeanPcs.digestBytes com.root == LeanPcs.digestBytes setup.root && com.oodValue == setup.oodValue
      | none => false
    let t3 ← IO.monoMsNow
    IO.println s!"  setup commitment: {if ok then "agrees" else "DISAGREES"} ({t3 - t2} ms)"
    (← IO.getStdout).flush
    failed := failed || !sigmaOk || !ok
  return if failed then 1 else 0
