module

public import Test.MldsaCircuitFast
import Spec.Membership.Half
import Fast.Keccak

/-!
# ML-DSA-87's circuit, built in Lean and checked against the Rust's

`lake exe mldsa-circuit-check` builds the circuit for OpenSSL's key in Lean (`Spec.Mldsa.Circuit.deployed ()`, `build`
of `Data.key`; compiled with the fast forms, `Test/MldsaCircuitFast.lean`) and checks it is the Rust's
(`Spec/Mldsa/Circuit/Data.lean`, written by `crates/mldsa/circuit/tests/lean_circuit_dump.rs`): its rows count,
rows used, inputs and packing, and the digests of its rows, its inputs, its wiring and its padded wiring
(`Spec.Membership.paddedSigma`, `HalfCircuit::of`); then it checks the Rust's value-free assertions (`build`'s flag),
the pole condition and `peel`'s counts against the Rust's. Each digest is the
Keccak-256 of the Keccak-256 digests of runs of `2^12` items, an item's words four little-endian bytes (a row: its
sources coded `0, 1, 2` for the constants `0, 1, 3`, `3 + r` for row `r`, `3 + rows + i` for wire `i`,
`2^32 − 1` for a free cell). It exits `0` exactly when every check holds.
-/

open Spec Spec.Membership Spec.Mldsa.Circuit

namespace Test.MldsaCircuit

/-- A source as one word (the digest's code). -/
def srcCode (rows : Nat) : Src → Nat
  | .zero => 0
  | .one => 1
  | .three => 2
  | .row r => 3 + r
  | .wire i => 3 + rows + i
  | .free => 2 ^ 32 - 1

/-- A word as four little-endian bytes. -/
def le4 (w : Nat) : List UInt8 := [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

/-- Bytes in hexadecimal. -/
def hex (bytes : List UInt8) : String :=
  String.join (bytes.map fun b ↦
    let s := String.ofList (Nat.toDigits 16 b.toNat)
    if s.length = 1 then "0" ++ s else s)

/-- The digest of `count` items, item `i`'s words `item i`: the Keccak-256 of the Keccak-256 digests of runs of
`2^12` items, each word four little-endian bytes (Keccak-256 compiled as `LeanVM.Fast.Keccak`'s). -/
def digest (count : Nat) (item : Nat → List Nat) : String :=
  let run := 2 ^ 12
  let runs := (List.range ((count + run - 1) / run)).flatMap fun k ↦
    LeanVM.Protocol.KeccakHash.digestBytes (LeanVM.Protocol.KeccakHash.keccak256
      ((List.range' (k * run) (min run (count - k * run))).flatMap fun i ↦ (item i).flatMap le4))
  hex (LeanVM.Protocol.KeccakHash.digestBytes (LeanVM.Protocol.KeccakHash.keccak256 runs))

/-- Prints a check and returns it. -/
def check (name : String) (ok : Bool) (detail : String) : IO Bool := do
  IO.println s!"{if ok then "ok  " else "FAIL"} {name}: {detail}"
  return ok

end Test.MldsaCircuit

open Test.MldsaCircuit in
/-- Builds the circuit for OpenSSL's key and checks it against the Rust's. -/
public def main : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let (c, fine) := deployed ()
  IO.println s!"built: {c.rows.size} rows, {c.usedRows} used, {c.inputs.size} inputs ({(← IO.monoMsNow) - t0} ms)"
  let t1 ← IO.monoMsNow
  let rowsD := digest c.rows.size fun r ↦
    let row := c.rows.getD r idle
    [srcCode c.rows.size row.x, srcCode c.rows.size row.y, srcCode c.rows.size row.c]
  let inputsD := digest c.inputs.size fun i ↦ [c.inputs.getD i 0]
  let sigmaD := digest c.sigma.size fun i ↦ [c.sigma.getD i 0]
  let padded := paddedSigma c
  let paddedD := digest padded.size fun i ↦ [padded.getD i 0]
  IO.println s!"digests: {(← IO.monoMsNow) - t1} ms"
  let t2 ← IO.monoMsNow
  let p := peel padded
  IO.println s!"peel: {(← IO.monoMsNow) - t2} ms"
  let results : List (String × Bool × String) := [
    ("assertions", fine, "the Rust's value-free assertions hold"),
    ("counts", c.logRows == Data.logRows && c.rows.size == Data.rows && c.usedRows == Data.usedRows &&
      c.inputs.size == Data.inputs && c.packing == (Data.packingStart, Data.packingLen),
      s!"2^{c.logRows} rows, {c.usedRows} used, {c.inputs.size} inputs, packing {c.packing.1} {c.packing.2}"),
    ("wires", c.wires == Data.wires, s!"{c.wires} wires"),
    ("rows_digest", rowsD == Data.rowsDigest, rowsD),
    ("inputs_digest", inputsD == Data.inputsDigest, inputsD),
    ("sigma_digest", sigmaD == Data.sigmaDigest, sigmaD),
    ("padded_sigma_digest", paddedD == Data.paddedSigmaDigest, paddedD),
    ("pole condition", p.complete && [p.terms, p.resolved, p.atDoublePoles] ==
      [Data.peelTerms, Data.peelResolved, Data.peelDoubles],
      s!"peel: {p.terms} terms, {p.resolved} resolved, {p.atDoublePoles} at double poles")]
  let mut failed := 0
  for (name, ok, detail) in results do
    if !(← check name ok detail) then failed := failed + 1
  IO.println s!"mldsa-circuit-check: {if failed == 0 then "the circuit agrees" else s!"{failed} FAILED"}"
  return if failed == 0 then 0 else 1
