-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Spec.Membership.Verifier
public import Test.Hex

/-!
# The reduction's `R` lines, for membership's and v5p's differential runners

`crates/membership/quotient/examples/v5z_statement_vectors.rs` writes, for membership's verifier and for v5p's
(`--plain`), `R` lines: `R log_rows index_root index_ood msg LEN stream VERDICT`, the verdict `REJECT`, or `ACCEPT`
followed by the two commitments (root, out-of-domain answer) and the three claims (`n p_1 … p_n value`). `checkRWith`
checks a reduction (`Spec.Membership.verify`, `Spec.Plain.plainVerify`) against one.
-/

@[expose] public section

namespace Test

open Spec Spec.Membership Spec.Field

/-- A claim's tokens: `n p_1 .. p_n value`, from position `at`. -/
def readClaim (t : Array String) (at_ : Nat) : Claim × Nat :=
  let n := (t.getD at_ "0").toNat!
  (⟨(List.range n).map fun i ↦ hexE (t.getD (at_ + 1 + i) ""), hexE (t.getD (at_ + 1 + n) "")⟩, at_ + n + 2)

/-- The head of an `R` (or `P`) line: `log_rows index_root index_ood msg LEN stream`, and where the rest starts. -/
def readHead (t : Array String) : Nat × Spec.LeanPcs.Commitment × Statement × List E × Nat :=
  let logRows := (t.getD 1 "0").toNat!
  let index : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes (unhex (t.getD 2 "")), hexE (t.getD 3 "")⟩
  let st : Statement := ⟨unhex (t.getD 4 ""), List.replicate 32 0⟩
  let len := (t.getD 5 "0").toNat!
  (logRows, index, st, (List.range len).map fun i ↦ hexE (t.getD (6 + i) ""), 6 + len)

/-- **An `R` line, checked against the reduction `verify`**: its rejection, or its commitments and claims. -/
def checkRWith (verify : Spec.LeanPcs.Commitment → Statement → List E → Nat → Option (Commitments × Claims))
    (t : Array String) : Bool :=
  let (logRows, index, st, stream, at_) := readHead t
  match verify index st stream logRows, t.getD at_ "" with
  | none, "REJECT" => true
  | some (cs, claims), "ACCEPT" =>
    let commitmentOk (k : Nat) (c : Spec.LeanPcs.Commitment) : Bool :=
      Spec.LeanPcs.digestBytes c.root == unhex (t.getD (at_ + 1 + 2 * k) "") &&
          c.oodValue == hexE (t.getD (at_ + 2 + 2 * k) "")
    let (w, next) := readClaim t (at_ + 5)
    let (wi, next) := readClaim t next
    let (cp, _) := readClaim t next
    commitmentOk 0 cs.witness && commitmentOk 1 cs.table && claims.witness == w && claims.wiring == wi &&
      claims.copy == cp
  | _, _ => false

end Test

end
