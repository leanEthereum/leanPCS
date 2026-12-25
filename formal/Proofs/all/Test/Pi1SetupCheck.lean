module

public import Test.Pi1Prover.Dump
public import Test.Fast.Contracts

/-!
# `pi1-setup-check`: π1's deployed setup commitments, from the program

`lake exe pi1-setup-check TRACE`: the program of leanVM's execution trace in the directory `TRACE` (its stacked
bytecode `bytecode.bin` and `meta.txt`'s `log_bytecode`, decoded as `pi1-prover-diff` decodes it,
`Pi1Prover.Dump.program`), and `decide` of `Security.Contracts.Pi1SetupsHold` at it: at both deployments
(`Security.Pi1.deployedSetups`) the program is in scope (`Security.Pi1.Deployment.Valid`: `2^18` instructions, the last
not a `JUMP`) and the deployed setup commitment is leanPCS's commitment with Keccak-f[1600] of its setup words. It exits
`0` exactly when that holds: the program is then a witness of the hypothesis `pi1Setups` of
`EipFormal.RecursionHypotheses` (`Security.Contracts.Pi1SetupsAreDeployed`). leanVM's traces at 8 and 128 signatures
hold the same bytecode.
-/

open Spec

public def main (args : List String) : IO UInt32 := do
  let [dir] := args | do IO.println "usage: pi1-setup-check TRACE"; return 2
  let d ← Pi1Prover.Dump.load dir
  let (program, decoded) ← d.program
  let last := program.code[2 ^ program.logSize - 1]?.map (·.opcode)
  IO.println s!"the program: {program.code.size} instructions (log size {program.logSize}), its slots \
    {if decoded then "re-encoded" else "NOT re-encoded"}; the last instruction's opcode: {repr last}"
  for p in Security.Pi1.deployedSetups do
    IO.println s!"  at log memory {p.1.logMemory}: in scope {decide (Security.Pi1.Deployment.mk p.1 program).Valid}"
  let t0 ← IO.monoMsNow
  let ok := decide (Security.Contracts.Pi1SetupsHold program)
  IO.println s!"Pi1SetupsHold: {ok} ({(← IO.monoMsNow) - t0} ms)"
  return if ok then 0 else 1
