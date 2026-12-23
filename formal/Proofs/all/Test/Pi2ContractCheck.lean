import Spec.Pi2.Contract
import Pi2.Contract.Data.D8tSpec
import Pi2.Contract.Data.S32Spec

/-!
# `pi2-contract-check`: the facts of π2's deployment the kernel does not evaluate

`Pi2.Contract.Deployed fold spec` for both folds: the instance's verifier view (`VerifierSpec.of` of the deployed
circuit, by `GF(2^64)` arithmetic the kernel runs out of memory on) is the written-out one
(`Pi2.Contract.Data.{d8tSpec,s32Spec}`), and the contract graph's seed prefix is the transcript's name and the
instance's IV (Keccak-256 of the circuit's encoding, minutes of kernel time). Evaluated here.

`lake exe pi2-contract-check`
-/

open Spec Spec.Pi2

deriving instance DecidableEq for VerifierSpec

def check (ok : IO.Ref Bool) (what : String) (b : Bool) : IO Unit := do
  IO.println s!"  {if b then "ok  " else "FAIL"} {what}"
  unless b do ok.set false

def main : IO UInt32 := do
  let ok ← IO.mkRef true
  for (fold, spec, name) in [(Fold.values, Pi2.Contract.Data.d8tSpec, "D8t"),
      (Fold.sumcheck, Pi2.Contract.Data.s32Spec, "S32")] do
    IO.println name
    check ok "the verifier view is the written-out one" (decide ((referenceInstance fold).spec = spec))
    check ok "the seed prefix is the name and the IV"
      (fold.graph.seedPrefix == spec.fold.name ++ (referenceInstance fold).iv)
  return if (← ok.get) then 0 else 1
