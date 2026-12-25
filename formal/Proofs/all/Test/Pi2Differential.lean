import Spec.Recursion
import Test.Fast.Pi2
import Test.Pi2Dropped

/-!
# `pi2-differential`: π2's Lean verifier against the Rust's real proofs

Reads the vectors `crates/leanvm/rec/tests/lean_statement_keccak.rs` writes (`Test/Pi2Vectors/*.txt`: π2's proof of
a committed π1 proof, in D8t's or S32's rows) and checks, for the matching instance of `Spec.Pi2` (the reference
shape at 128 signatures, the benchmark's at 8; and, as test data, the reference shape with `F`'s claim encoded by
the contract, `Test/Pi2Dropped.lean`): the circuit's digest and the IV; the claims the contract encodes
(`Instance.claims` of `Instance.verify`), byte-equal; the statement, and at the reference shape the deployed
contract's recorded graph (`Spec.Pi2.contract`, `Evm.run`) returning it too; the statement `Instance.verifyFrame`
returns on `claim ‖ transcript`, byte-equal; and no statement, or another, on the transcript cut or with a byte flipped.

`lake exe pi2-differential Test/Pi2Vectors/*.txt`
-/

open Spec Spec.Pi2

/-- A hex digit's value. -/
def hexDigit (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

/-- Bytes from hex. -/
def unhex (s : String) : Bytes :=
  let cs := s.toList
  (List.range (cs.length / 2)).map fun i ↦
      (16 * hexDigit (cs.getD (2 * i) '0') + hexDigit (cs.getD (2 * i + 1) '0')).toUInt8

/-- Hex of bytes. -/
def toHex (b : Bytes) : String :=
  String.join (b.map fun x ↦ let s := String.ofList (Nat.toDigits 16 x.toNat); if s.length = 1 then "0" ++ s else s)

/-- The vector's lines as (key, value). -/
def fields (text : String) : List (String × String) :=
  (text.splitOn "\n").filterMap fun line ↦
    match line.splitOn " " with
    | [k, v] => some (k, v)
    | _ => none

def check (ok : IO.Ref Bool) (what : String) (b : Bool) : IO Unit := do
  IO.println s!"  {if b then "ok  " else "FAIL"} {what}"
  unless b do ok.set false

def runVector (ok : IO.Ref Bool) (path : String) : IO Unit := do
  let fs := fields (← IO.FS.readFile path)
  let get := fun k ↦ (fs.find? (·.1 = k)).map (·.2) |>.getD ""
  let name := get "vector"
  let rows := get "rows"
  IO.println s!"{name} × {rows}"
  let fold : Fold := if rows = "s32" then .block else .values
  let inst := if name = "keccak8_rec4" then bench8Instance fold
    else if name = "keccak128_rec4_dropped" then Pi2Test.Dropped.dropped
    else referenceInstance fold
  let claim := unhex (get "claim")
  let stream := unhex (get "stream")
  let encoded := (fs.filter (·.1 = "encoded")).map (unhex ·.2)
  let statement := unhex (get "statement")
  check ok "the circuit's digest" (inst.circuit.digest == unhex (get "digest"))
  check ok "the IV" (inst.iv == unhex (get "iv"))
  match inst.verify claim stream with
  | none => check ok "the verifier accepts" false
  | some reduced =>
    let claims := inst.claims reduced
    check ok s!"the {claims.length} claims the contract encodes, byte-equal" (claims == encoded)
  let got := inst.verifyFrame (claim ++ stream)
  check ok s!"the statement {toHex statement}" (got == some statement)
  if name = "keccak128_rec4" then
    check ok "the deployed contract's graph returns it (`Evm.run`)" (contract fold (claim ++ stream) == some statement)
    let bad := stream.modify 200 (· ^^^ 4)
    check ok "the graph and the verifier agree with a byte flipped"
      (contract fold (claim ++ bad) == inst.verifyFrame (claim ++ bad))
  check ok "no statement on the transcript cut" (inst.verifyFrame (claim ++ stream.dropLast) == none)
  let flips := [0, 40, 120, stream.length / 2, stream.length - 1]
  for i in flips do
    let bad := stream.modify i (· ^^^ 1)
    check ok s!"not the statement with transcript byte {i} flipped" (inst.verifyFrame (claim ++ bad) != some statement)
  check ok "no statement with the message's last byte flipped"
    (inst.verifyFrame (claim.modify 65 (· ^^^ 0x80) ++ stream) != some statement)

def main (args : List String) : IO UInt32 := do
  let ok ← IO.mkRef true
  if args.isEmpty then
    IO.println "FAIL no vector file"
    ok.set false
  for path in args do runVector ok path
  if ← ok.get then
    IO.println "pi2-differential: all checks pass"
    return 0
  else
    IO.println "pi2-differential: FAILED"
    return 1
