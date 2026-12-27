-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Spec.Plain.Verifier
public import Test.Hex
public import Test.Common

/-!
# The differential test of the v5p specification against the Rust

`lake exe plain-differential VECTORS` reads the vectors `crates/membership/quotient/examples/v5z_statement_vectors.rs`
writes (`cargo run --release -p quotient --example v5z_statement_vectors -- VECTORS --plain`) and checks
`Spec.Plain.plainVerify` against each `R` line: the plain reduction to the commitments and three claims (their points
and values), or its rejection, on random streams at `2^13` to `2^24` rows (the `2^23` rows of the deployment of
interest among them) and on an honest plain proof's stream on a `2^14`-row circuit and its changes. It prints the
count and fails if any line disagrees, or if there is none.
-/

open Spec Spec.Membership Spec.Field Spec.Plain

namespace PlainDifferential

/-- A hexadecimal number. -/
def hexNat (s : String) : Nat := s.foldl (fun acc c ↦ 16 * acc + Test.hexDigit c) 0

/-- An element `c0:c1:c2` in hex. -/
def hexE (s : String) : E :=
  match s.splitOn ":" with
  | [a, b, c] => E.ofLimbs (K.ofLane (hexNat a).toUInt64) (K.ofLane (hexNat b).toUInt64) (K.ofLane (hexNat c).toUInt64)
  | _ => 0

/-- A claim's tokens: `n p_1 .. p_n value`, from position `at`. -/
def readClaim (t : Array String) (at_ : Nat) : Claim × Nat :=
  let n := (t.getD at_ "0").toNat!
  (⟨(List.range n).map fun i ↦ hexE (t.getD (at_ + 1 + i) ""), hexE (t.getD (at_ + 1 + n) "")⟩, at_ + n + 2)

/-- An `R` line: `log_rows index_root index_ood msg LEN stream VERDICT`. -/
def checkR (t : Array String) : Bool :=
  let logRows := (t.getD 1 "0").toNat!
  let index : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes (Test.unhex (t.getD 2 "")), hexE (t.getD 3 "")⟩
  let st : Statement := ⟨Test.unhex (t.getD 4 ""), List.replicate 32 0⟩
  let len := (t.getD 5 "0").toNat!
  let stream := (List.range len).map fun i ↦ hexE (t.getD (6 + i) "")
  let at_ := 6 + len
  match plainVerify index st stream logRows, t.getD at_ "" with
  | none, "REJECT" => true
  | some (cs, claims), "ACCEPT" =>
    let commitmentOk (k : Nat) (c : Spec.LeanPcs.Commitment) : Bool :=
      Spec.LeanPcs.digestBytes c.root == Test.unhex (t.getD (at_ + 1 + 2 * k) "") &&
          c.oodValue == hexE (t.getD (at_ + 2 + 2 * k) "")
    let (w, next) := readClaim t (at_ + 5)
    let (wi, next) := readClaim t next
    let (cp, _) := readClaim t next
    commitmentOk 0 cs.witness && commitmentOk 1 cs.table && claims.witness == w && claims.wiring == wi &&
      claims.copy == cp
  | _, _ => false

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
