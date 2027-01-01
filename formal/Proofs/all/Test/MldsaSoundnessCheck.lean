-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Test.MldsaCircuitFast
public import Test.Fast.Contracts
public import Mldsa.Wire.Check
public import Plain.Check
public import LeanPCS.Security.MldsaIndex
import LeanPCS.Fast.Copy

/-!
# The hypotheses of ML-DSA-87's end theorems, evaluated

`lake exe mldsa-soundness-check` evaluates, in compiled Lean, every hypothesis of `Mldsa.Soundness`'s end theorems
(`Mldsa.Soundness.Checks`, `knowledgeSoundness`, `knowledgeSoundness_bytes`) on the circuit for OpenSSL's key:

- `deployedOkCheck ()` (the Rust's value-free assertions, `build`'s flag);
- `Mldsa.Wire.deployedWireCheck ()` (the wiring, for the valuation of the sources);
- `deployedKeyBoundCheck ()` (every `t̂[i][s] ≤ q`);
- `Plain.permCheck σ` and `Plain.poleCheck σ` on `σ = deployedSigma ()`, the Lean's padded wiring;
- `pkKeyCheck ()` (OpenSSL's public key `Data.pkHex` has `pkBytes` bytes and FIPS 204's `expandKey (pkDecode pk)` of
  it is the circuit's key);

and the hypothesis of `Mldsa.Soundness.indexIsDeployed`: `Security.Mldsa.deployedIndexCheck ()`
(`Security.Mldsa.IndexIsDeployed` decided, by `deployedIndexCheck_iff`: leanPCS's commitment with Keccak-f[1600] of
`plainIndexWords σ`, by the Lean's prover, is the deployed `Spec.Mldsa.Circuit.Data.indexCommitment`, which
`crates/mldsa/circuit/tests/lean_circuit_dump.rs` writes from `circuit::setup`). The check is defined in
`Security.MldsaIndex`, which imports neither `Security.Plain` nor `Security.Membership`: their compiled constants
would be evaluated, with the statement's slow forms, when this program starts.

The circuit `deployed ()` and `σ` are computed once: `deployedOkCheck ()`, `deployedSigma ()` and
`deployedIndexCheck ()` are, by definition, `(deployed ()).2`, `paddedSigma (deployed ()).1` and
`deployedIndexCheckOf (deployedSigma ())` (the `example`s below), which `main` evaluates on them. A control wiring
(the identity with rows `100` and `101`'s `X` cells on one cycle and their `C` cells on another: neither gate is ever
alone at a cell) must pass `permCheck` and fail `poleCheck`.

`Mldsa.Wire`'s definitions are copied with the fast forms (as `Test/MldsaWire.lean` does), the circuit's and the
key's by `Test/MldsaCircuitFast.lean`, leanPCS's prover and `keccakCommitment` by `Test/Fast/Contracts.lean`, then
the index's words (`Spec.Plain.Circuit`) and the check (`Security.MldsaIndex`). It prints each check's time and exits
`0` exactly when every check holds.
-/

open LeanPCS

@[expose] public section

fast_copy_modules_complete Mldsa.Wire

fast_copy_modules_complete Spec.Plain.Circuit Spec.Mldsa.Circuit.Index Security.MldsaIndex

end

open Spec.Membership Spec.Mldsa.Circuit

example : deployedOkCheck () = (deployed ()).2 := rfl
example : deployedSigma () = paddedSigma (deployed ()).1 := rfl
example : Security.Mldsa.deployedIndexCheck () = Security.Mldsa.deployedIndexCheckOf (deployedSigma ()) := rfl

/-- The control wiring: no term of rows `100`, `101` can be peeled. -/
def controlSigma (_ : Unit) : Array Nat :=
  ((((Array.range Spec.Plain.plainCells).set! 400 404).set! 404 400).set! 402 406).set! 406 402

/-- Evaluates a check, prints its result and time, and returns it. -/
def timedCheck (name : String) (f : Unit → Bool) : IO Bool := do
  let t0 ← IO.monoMsNow
  let ok := f ()
  IO.println s!"{if ok then "ok  " else "FAIL"} {name}: {(← IO.monoMsNow) - t0} ms"
  return ok

/-- Evaluates every hypothesis of `Mldsa.Soundness`'s end theorems. -/
public def main : IO UInt32 := do
  let results : List Bool := [
    ← timedCheck "pkKeyCheck ()" fun _ => pkKeyCheck (),
    ← timedCheck "deployedKeyBoundCheck ()" fun _ => deployedKeyBoundCheck (),
    ← timedCheck "deployedWireCheck ()" fun _ => Mldsa.Wire.deployedWireCheck ()]
  let t0 ← IO.monoMsNow
  let circuit := deployed ()
  IO.println s!"deployed (): {circuit.1.usedRows} rows used ({(← IO.monoMsNow) - t0} ms)"
  let ok ← timedCheck "deployedOkCheck ()" fun _ => circuit.2
  let t1 ← IO.monoMsNow
  let sigma := paddedSigma circuit.1
  IO.println s!"deployedSigma (): {sigma.size} successors ({(← IO.monoMsNow) - t1} ms)"
  let perm ← timedCheck "Plain.permCheck sigma" fun _ => Plain.permCheck sigma
  let pole ← timedCheck "Plain.poleCheck sigma" fun _ => Plain.poleCheck sigma
  let index ← timedCheck "deployedIndexCheck ()" fun _ => Security.Mldsa.deployedIndexCheckOf sigma
  let control := controlSigma ()
  let controlOk ← timedCheck "control wiring: permCheck, not poleCheck" fun _ =>
    Plain.permCheck control && !Plain.poleCheck control
  let failed := ((results ++ [ok, perm, pole, index, controlOk]).filter (! ·)).length
  IO.println s!"mldsa-soundness-check: {if failed == 0 then "every hypothesis holds" else s!"{failed} FAILED"}"
  return if failed == 0 then 0 else 1
