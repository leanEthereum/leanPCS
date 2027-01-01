import Test.Pi2Release
import Test.Hex
import Test.Common

/-!
# `pi2-differential`: π2's verifier and contract on real proofs

`lake exe pi2-differential CLASS DIR` reads `DIR/d8t.evm` and `DIR/s32.evm`, which
`crates/leanvm/rec_2/tests/lean_release_data.rs` writes for the deployment `CLASS` (`xmss`): the
contract's input on a real proof of the guest and on changed inputs, each with the return of the deployed bytecode on
revm. On each case of each fold it checks that the bytecode's return is the return of `Spec.Evm.run` of the released
contract (`Spec.Inner.Release.Class.contract`) and of `Instance.verifyFrame` of π2's instance on π1 at the released
roots (`Test.Pi2Release.deployed`), and that only the real proof gives its statement. A frame with another statement or
a revert fails `LEANPCS_VERIFIER`.
-/

open LeanPCS

open Spec Spec.Pi2

def classes : List (String × Spec.Inner.Data.Class × Spec.Inner.Release.Class) :=
  [("xmss", Spec.Inner.Data.xmss, Spec.Inner.Release.xmss)]

def folds : List (String × Fold) := [("d8t", .values), ("s32", .block)]

/-- The cases of a file of `evm-graph-diff`: the calldata and the return, `none` for a revert. -/
def casesOf (text : String) : Except String (List (Bytes × Option Bytes)) := do
  let lines := (text.splitOn "\n").map fun line ↦ (line.splitOn " ").filter (· ≠ "")
  let ["cases", count] :: rest := lines.dropWhile (·.head? != some "cases") | .error "no line `cases N`"
  let some count := count.toNat? | .error "cases N"
  let cases ← (rest.filter (· ≠ [])).mapM fun
    | [data, out] => .ok (Test.unhex data, if out = "-" then none else some (Test.unhex out))
    | _ => .error "a case"
  if cases.length = count then .ok cases else .error s!"{cases.length} cases, not {count}"

/-- The outcome of a case. -/
def outcome (honest out : Option Bytes) : String :=
  if out.isNone then "a revert" else if out == honest then "the real proof's statement" else "another statement"

/-- A line for the instance and for each case of a fold, with its verdict. The fold needs the real proof and a changed
input. -/
def runFold (m : Spec.Inner.Data.Class) (r : Spec.Inner.Release.Class) (fold : Fold)
    (cases : List (Bytes × Option Bytes)) : IO (List (String × Bool)) := do
  let t0 ← IO.monoMsNow
  let inst ← IO.lazyPure fun _ ↦ Test.Pi2Release.deployed m r fold
  let built := s!"{cases.length} cases, π2's instance on π1 at the released roots, 2^{inst.circuit.logN} positions"
  let header := (s!"{built} ({(← IO.monoMsNow) - t0} ms)", decide (cases.length ≥ 2))
  let honest := (cases.headD ([], none)).2
  let lines ← cases.zipIdx.mapM fun ((data, bytecode), i) ↦ do
    let t0 ← IO.monoMsNow
    let run := Spec.Evm.run (r.contract fold) data
    let frame ← IO.lazyPure fun _ ↦ inst.verifyFrame data
    let ok := run == bytecode && frame == bytecode && honest.isSome && (bytecode == honest) == (i == 0)
    let what := if i == 0 then "the real proof" else s!"changed input {i}"
    return (s!"{what}: {outcome honest bytecode} ({(← IO.monoMsNow) - t0} ms)", ok)
  return header :: lines

def main (args : List String) : IO UInt32 := do
  let [name, dir] := args | throw <| IO.userError "usage: pi2-differential CLASS DIR"
  let some (_, m, r) := classes.find? (·.1 == name) | throw <| IO.userError s!"{name} is not a deployed class"
  let tasks ← folds.mapM fun (label, fold) ↦ IO.asTask (prio := .dedicated) do
    let cases ← IO.ofExcept (casesOf (← IO.FS.readFile (System.FilePath.mk dir / s!"{label}.evm")))
    return (label, ← runFold m r fold cases)
  let mut ran := 0
  let mut failed := 0
  for t in tasks do
    let (label, lines) ← IO.ofExcept (← IO.wait t)
    for (line, ok) in lines do
      IO.println s!"  {if ok then "ok  " else "FAIL"} {name} {label}: {line}"
      unless ok do failed := failed + 1
    ran := ran + lines.length - 1
  Test.verdict "pi2-differential" [("cases", ran)] failed
