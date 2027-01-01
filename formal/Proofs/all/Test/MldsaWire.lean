module

public import Test.MldsaCircuitFast
public import Mldsa.Wire.Check
import LeanPCS.Fast.Copy

/-!
# The wiring's check on the circuit for OpenSSL's key

`lake exe mldsa-wire-check` evaluates `Mldsa.Wire.deployedWireCheck ()`, the hypothesis of
`Mldsa.Wire.deployed_sound`: on the padded wiring of the circuit for OpenSSL's key, `σ`'s cycles certified and every
cell the soundness argument reads on its source's cycle (the gadget rows, the equalities, the anchors and the packing
rows). `Mldsa.Wire`'s definitions are copied with the fast forms (as `Test/MldsaCircuitFast.lean` copies the
circuit's), so the gadgets' run computes the constants `g^e` with the proved fast product. When the check fails, each
of its parts is evaluated and printed. It exits `0` exactly when the check holds.
-/

open LeanPCS

@[expose] public section

fast_copy_modules_complete Mldsa.Wire

end

open Spec.Membership Spec.Mldsa.Circuit Mldsa.Wire

/-- Evaluates `deployedWireCheck ()`; on failure, its parts. -/
public def main : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let ok := deployedWireCheck ()
  IO.println s!"{if ok then "ok  " else "FAIL"} deployedWireCheck (): {(← IO.monoMsNow) - t0} ms"
  if ok then
    IO.println "mldsa-wire-check: the wiring holds"
    return 0
  let (pub, g) := deployedRun ()
  let sigma := paddedSigma (g.finish Spec.Mldsa.Circuit.logRows pub).1
  let (R, D) := cycleCert sigma
  IO.println s!"rows {g.rows.size}, equalities {g.equal.size}, cells {sigma.size}"
  IO.println s!"certOk {certOk sigma R D}, anchorsOk {anchorsOk R}, rowsOk {rowsOk R g}"
  IO.println s!"equalOk {equalOk R g}, packOk {packOk R g pub}"
  IO.println "mldsa-wire-check: FAILED"
  return 1
