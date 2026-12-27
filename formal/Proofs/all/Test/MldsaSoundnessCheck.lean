-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Test.MldsaCircuitFast
public import Test.Fast.Contracts
public import Mldsa.Wire.Check
public import Plain.Check
public import Security.MldsaIndex
import Fast.Copy

/-!
# The hypotheses of ML-DSA-87's end theorems, evaluated

`lake exe mldsa-soundness-check` evaluates, in compiled Lean, every hypothesis of `Mldsa.Soundness`'s end theorems
(`Mldsa.Soundness.Checks`, `knowledgeSoundness`, `knowledgeSoundness_pk`, `knowledgeSoundness_bytes`) on the circuit
for OpenSSL's key:

- `deployedOkCheck ()` (the Rust's value-free assertions, `build`'s flag);
- `Mldsa.Wire.deployedWireCheck ()` (the wiring, for the valuation of the sources);
- `deployedKeyBoundCheck ()` (every `t̂[i][s] ≤ q`);
- `Plain.permCheck σ` and `Plain.poleCheck σ` on `σ = paddedSigma (deployed ()).1`, the Lean's padded wiring;
- `pkKeyCheck ()` (OpenSSL's public key `Data.pkHex` has `pkBytes` bytes and FIPS 204's `expandKey (pkDecode pk)` of
  it is the circuit's key);

and the hypothesis of `Mldsa.Soundness.modelIsDeployed`: `Security.Mldsa.deployedIndexCheck ()`
(`Security.Mldsa.IndexIsDeployed` decided, by `deployedIndexCheck_iff`: leanPCS's commitment with Keccak-f[1600] of
`plainIndexWords σ`, by the Lean's prover, is the deployed `Spec.Mldsa.Circuit.Data.indexCommitment`, which
`crates/mldsa/circuit/tests/lean_circuit_dump.rs` writes from `circuit::setup`). The check is defined in
`Security.MldsaIndex`, which imports neither `Security.Plain` nor `Security.Membership`: their compiled constants
would be evaluated, with the statement's slow forms, when this program starts.

`Mldsa.Wire`'s definitions are copied with the fast forms (as `Test/MldsaWire.lean` does), the circuit's and the
key's by `Test/MldsaCircuitFast.lean`, leanPCS's prover and `keccakCommitment` by `Test/Fast/Contracts.lean`, then
the index's words (`Spec.Plain.Circuit`) and the check (`Security.MldsaIndex`). It prints each check's time and exits
`0` exactly when every check holds.
-/

@[expose] public section

fast_copy_modules_complete Mldsa.Wire

fast_copy_modules_complete Spec.Plain.Circuit Spec.Mldsa.Circuit.Index Security.MldsaIndex

end

open Spec.Membership Spec.Mldsa.Circuit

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
    ← timedCheck "deployedOkCheck ()" fun _ => deployedOkCheck (),
    ← timedCheck "deployedWireCheck ()" fun _ => Mldsa.Wire.deployedWireCheck ()]
  let t0 ← IO.monoMsNow
  let sigma := paddedSigma (deployed ()).1
  IO.println s!"sigma: {sigma.size} successors ({(← IO.monoMsNow) - t0} ms)"
  let perm ← timedCheck "Plain.permCheck sigma" fun _ => Plain.permCheck sigma
  let pole ← timedCheck "Plain.poleCheck sigma" fun _ => Plain.poleCheck sigma
  let index ← timedCheck "deployedIndexCheck ()" fun _ => Security.Mldsa.deployedIndexCheck ()
  let failed := ((results ++ [perm, pole, index]).filter (! ·)).length
  IO.println s!"mldsa-soundness-check: {if failed == 0 then "every hypothesis holds" else s!"{failed} FAILED"}"
  return if failed == 0 then 0 else 1
