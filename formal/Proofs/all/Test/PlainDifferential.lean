-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import LeanPCS.Spec.Plain.Verifier
public import Test.Reduction
public import Test.Common

/-!
# The differential test of the v5p specification against the Rust

`lake exe plain-differential VECTORS` reads the vectors `crates/membership/quotient/examples/v5z_statement_vectors.rs`
writes (`cargo run --release -p quotient --example v5z_statement_vectors -- VECTORS --plain`) and checks
`Spec.Plain.plainVerify` against each `R` line: the plain reduction to the commitments and three claims (their points
and values), or its rejection, on random streams at `2^13` to `2^24` rows (the `2^22` rows of the deployment of
interest among them) and on an honest plain proof's stream on a `2^14`-row circuit and its changes. It prints the
count and fails if any line disagrees, or if there is none.
-/

open LeanPCS

open Spec Spec.Membership Spec.Field Spec.Plain

namespace PlainDifferential

/-- An `R` line, against `plainVerify`. -/
def checkR : Array String → Bool := Test.checkRWith plainVerify

end PlainDifferential

open PlainDifferential in
public def main (args : List String) : IO UInt32 := do
  let some path := args.head? | do
    IO.eprintln "usage: plain-differential VECTORS"
    return 2
  let lines := (← IO.FS.lines path).toList.filter fun l ↦ l.startsWith "R "
  -- The lines are independent: one task each.
  let tasks := lines.map fun line ↦ (line, Task.spawn fun _ ↦ checkR (line.splitOn " ").toArray)
  let mut failed := 0
  let mut accepted := 0
  for (line, task) in tasks do
    if task.get then
      if (line.splitOn " ").contains "ACCEPT" then accepted := accepted + 1
    else
      failed := failed + 1
      IO.eprintln s!"FAIL {String.ofList (line.toList.take 160)}"
  IO.println s!"R: {lines.length - failed} agree ({accepted} accepted), {failed} disagree"
  Test.verdict "plain-differential" [("R", lines.length)] failed
