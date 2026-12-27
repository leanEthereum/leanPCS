-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Plain.Check
public import Test.Common

/-!
# v5p's two checks of a circuit, evaluated

`lake exe plain-pole-check SIGMA` reads a padded wiring of `2^23` rows (the `4 · 2^23` successors, four little-endian
bytes each; `crates/mldsa/circuit/tests/lean_plain_sigma.rs` writes the ML-DSA-87 circuit's) and evaluates
`Plain.permCheck` and `Plain.poleCheck` on it: the hypotheses of `Plain.Soundness.knowledgeSoundness_of_checks`. It
fails unless both hold, and unless, on a control wiring (the identity with rows `100` and `101`'s `X` cells on one
cycle and their `C` cells on another: neither gate is ever alone at a cell), `permCheck` holds and `poleCheck` fails.
-/

/-- The control wiring: no term of rows `100`, `101` can be peeled. -/
def controlSigma : Array Nat :=
  ((((Array.range (2 ^ 25)).set! 400 404).set! 404 400).set! 402 406).set! 406 402

/-- The successors of the file's bytes. -/
def readSigma (bytes : ByteArray) : Array Nat := Id.run do
  let mut sigma : Array Nat := Array.mkEmpty (bytes.size / 4)
  for i in [0:bytes.size / 4] do
    let b (j : Nat) : Nat := (bytes.get! (4 * i + j)).toNat
    sigma := sigma.push (b 0 + 256 * (b 1 + 256 * (b 2 + 256 * b 3)))
  return sigma

public def main (args : List String) : IO UInt32 := do
  let some path := args.head? | do
    IO.eprintln "usage: plain-pole-check SIGMA"
    return 2
  let sigma := readSigma (← IO.FS.readBinFile path)
  IO.println s!"sigma: {sigma.size} successors (2^25 = {2 ^ 25})"
  let perm := Plain.permCheck sigma
  IO.println s!"permCheck: {perm}"
  let pole := Plain.poleCheck sigma
  IO.println s!"poleCheck: {pole}"
  let controlPerm := Plain.permCheck controlSigma
  let controlPole := Plain.poleCheck controlSigma
  IO.println s!"control: permCheck {controlPerm}, poleCheck {controlPole} (expected true, false)"
  let failed := (if sigma.size == 2 ^ 25 then 0 else 1) + (if perm then 0 else 1) + (if pole then 0 else 1) +
    (if controlPerm && !controlPole then 0 else 1)
  Test.verdict "plain-pole-check" [("checks", 4)] failed
