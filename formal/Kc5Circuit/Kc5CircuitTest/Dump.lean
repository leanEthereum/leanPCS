-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from this repository's `formal/Kc3Circuit/Kc3CircuitTest/Dump.lean`, for v5c's padded wiring.
import Kc5Circuit.Padded
import Kc5Circuit.Labels

/-!
# The differential test of v5c's wiring against the Rust's

`lake exe kc5-dump-circuit OUT` writes `Kc5Circuit.paddedSigma` (v5c's padded wiring of the deployed circuit, the wiring
`Kc5Circuit` proves its theorems about) and `Kc5Circuit.labelIndex` of every cell, in the format of
`crates/membership/quotient/examples/dump_v5z_circuit.rs` (little-endian `u32`s: the number of rows, the rows used,
the number of cells; the padded σ; the label indices). The two files must have the same SHA-256; the rows used must
be `V5zCore.usedRows = 3,878,615`. Not part of the proofs.

Measured 2026-12-17 (h4; `lake env lean --run`, 43 s): both files
`40f80f648170ba51cafb8080c434b332876e0e5c469adabcf89a2e9903a6334f` (4,194,304 rows, 3,878,615 used, 16,777,216 cells);
the Rust's `half::peel` on the same wiring: 4,194,315 terms, all resolved.
-/

open PcsQuotient

/-- Append a little-endian `u32`. -/
def pushU32 (b : ByteArray) (x : Nat) : ByteArray :=
  let x := x.toUInt32
  ((b.push x.toUInt8).push (x >>> 8).toUInt8 |>.push (x >>> 16).toUInt8).push (x >>> 24).toUInt8

def main (args : List String) : IO Unit := do
  let some path := args.head? | throw (IO.userError "usage: kc5-dump-circuit OUT")
  let c := membership 22
  let sigma := Kc5Circuit.paddedSigma
  let cells := 4 * c.rows.size
  IO.println s!"rows {c.rows.size} used {c.usedRows} cells {cells} sigma {sigma.size}"
  let mut buf := ByteArray.emptyWithCapacity (4 * (3 + 2 * cells))
  buf := pushU32 buf c.rows.size
  buf := pushU32 buf c.usedRows
  buf := pushU32 buf cells
  for s in sigma do
    buf := pushU32 buf s
  for i in [0:cells] do
    buf := pushU32 buf (Kc5Circuit.labelIndex i)
  IO.FS.writeBinFile path buf
