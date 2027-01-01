import VerifierCircuit.Statement
import Spec.VerifierCircuit.Universal.Walk

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier VerifierCircuit LeanVM LeanVM.Protocol
open LeanVM.Semantics

private def wordsOfFile (p : System.FilePath) : IO (List UInt64) := do
  let bs ← IO.FS.readBinFile p
  unless bs.size % 8 = 0 do throw <| IO.userError s!"partial word in {p}"
  return (List.range (bs.size / 8)).map fun j => littleEndianLane (bs.extract (8*j) (8*j+8)).data.toList 0

private def readInput (p : System.FilePath) : IO (Vector UInt8 32) := do
  let raw ← IO.FS.readBinFile p
  if h : raw.data.size = 32 then pure ⟨raw.data, h⟩ else throw <| IO.userError "bad public input"

private def readShape (p : System.FilePath) : IO Shape := do
  let logMem :: rate :: heights ← wordsOfFile p | throw <| IO.userError "bad shape"
  return ⟨logMem.toNat, heights.map UInt64.toNat, rate.toNat⟩

private def extsOfLimbs : List UInt64 → List E
  | a :: b :: c :: rest => E.ofLimbs (K.ofLane a) (K.ofLane b) (K.ofLane c) :: extsOfLimbs rest
  | _ => []

/-- `Statement.satisfied` at the bytecode point that the witness's ports hold, the only point that can satisfy it. -/
private def satisfiedAt (code : List K) (c : Circuit) (input : Vector UInt8 32) (w : Array UInt64) : Bool :=
  let own := c.ports.toList.map (w.getD · 0)
  let point := extsOfLimbs ((own.drop 4).take (own.length - 7))
  2 ^ point.length == code.length && decide (c.Satisfied w
    (_root_.VerifierCircuit.Statement.publicWords input point (LeanVM.Protocol.Verifier.multilinearEval (code.map ofK)
                                                                point)))

/-- Each case of `cases.rs` at its class: the Lean stock verifier gives the Rust verdict, the Lean builder the Rust
witness, whether the cursors meet and whether the witness satisfies the circuit. The circuit accepts exactly what the
stock verifier accepts at this class. `range` gives the range of one class with the capacity of the honest class. -/
private def checkCases (dir : System.FilePath) (code : List K) (s : Shape) (range : Shape → Universal.Range)
    (c : Circuit) : IO Unit := do
  for line in (← IO.FS.readFile (dir / "rejected" / "list")).splitOn "\n" |>.filter (· ≠ "") do
    let [name, stock, read, satisfied] := line.splitOn " " | throw <| IO.userError s!"bad case {line}"
    let caseDir := dir / "rejected" / name
    let input ← readInput (caseDir / "input")
    let proof := (← IO.FS.readBinFile (caseDir / "proof")).data.toList
    let s' ← readShape (caseDir / "shape")
    let accepts := Id.run (LeanVM.Protocol.Verifier.verifyWith keccakPerm code (Security.Pi1.digest input) proof)
    unless (if accepts then "accept" else "reject") == stock do
      throw <| IO.userError s!"{name}: the Lean stock verifier differs"
    let some c := if s' == s then some c else (Universal.circuit code (range s')).map (·.1)
      | throw <| IO.userError s!"{name}: no circuit"
    let some r := Universal.run code (range s') input proof | throw <| IO.userError s!"{name}: builder rejected"
    unless r.circuit == c do throw <| IO.userError s!"{name}: recorded topology"
    unless r.witness.toList == (← wordsOfFile (caseDir / "witness")) do
      throw <| IO.userError s!"{name}: witness differs"
    let sat := satisfiedAt code c input r.witness
    unless toString r.consumed == read && toString sat == satisfied do
      throw <| IO.userError s!"{name}: Lean read {r.consumed} satisfied {sat}, Rust read {read} satisfied {satisfied}"
    unless (r.consumed && sat) == (accepts && s' == s) do
      throw <| IO.userError s!"{name}: the circuit and the stock verifier disagree"
    IO.println s!"{name}: stock {stock}, read {read}, satisfied {satisfied} on both sides"

def main (args : List String) : IO Unit := do
  let [folder] := args | throw <| IO.userError "expected fixture directory"
  let dir : System.FilePath := folder
  let s ← readShape (dir / "shape")
  let input ← readInput (dir / "input")
  let code := (← wordsOfFile (dir / "code")).map K.ofLane
  let proof := (← IO.FS.readBinFile (dir / "proof")).data.toList
  let some capacity := (s.layout code).map (·.stackLog) | throw <| IO.userError "the class is rejected"
  let range := fun (s : Shape) => (⟨s, s, capacity⟩ : Universal.Range)
  let some (c, e) := Universal.circuit code (range s) | throw <| IO.userError "fixed circuit"
  let some r := Universal.run code (range s) input proof | throw <| IO.userError "builder rejected"
  unless r.consumed && r.circuit == c do throw <| IO.userError "recorded topology or reader"
  unless r.witness.toList == (← wordsOfFile (dir / "witness")) do throw <| IO.userError "witness cells differ"
  let some (bytes, claim) := e.serialize r.witness | throw <| IO.userError "missing serialization wire"
  unless bytes == proof do throw <| IO.userError "serialization differs"
  let cs := claim.bytecodePoint ++ [claim.bytecodeValue]
  unless cs.flatMap (fun v => (words v).toList) == (← wordsOfFile (dir / "claim")) do
    throw <| IO.userError "bytecode claim differs"
  unless 2 ^ claim.bytecodePoint.length == code.length &&
      LeanVM.Protocol.Verifier.multilinearEval (code.map ofK) claim.bytecodePoint == claim.bytecodeValue do
    throw <| IO.userError "fixed bytecode evaluation differs"
  let pub := _root_.VerifierCircuit.Statement.publicWords input claim.bytecodePoint claim.bytecodeValue
  unless decide (c.Satisfied r.witness pub) do throw <| IO.userError "unsatisfied circuit"
  let digest := Security.Pi1.digest input
  unless LeanVM.Protocol.Verifier.verifyDeferred code (LeanVM.Protocol.Verifier.fiatShamirIv code) digest claim bytes
      && Id.run (LeanVM.Protocol.Verifier.verifyWith keccakPerm code digest bytes) do throw <| IO.userError
                                                                                       "stock verifier rejected"
  IO.println <| s!"{r.witness.size} witness cells agree, {bytes.length} bytes recovered, " ++
    "both stock verification modes accepted"
  let some wide := Universal.Range.ofCapacity code capacity | throw <| IO.userError "no range of the capacity"
  let some (wideCircuit, wideEncoding) := Universal.circuit code wide
    | throw <| IO.userError "no circuit of the capacity"
  unless wideEncoding.pool.openings.any (·.rowWords.entries.length > 1) do
    throw <| IO.userError "the range of the capacity has one row length"
  let some wideRun := Universal.run code wide input proof | throw <| IO.userError "builder rejected at the capacity"
  unless wideRun.consumed && wideRun.circuit == wideCircuit do
    throw <| IO.userError "recorded topology or reader at the capacity"
  let some (wideBytes, _) := wideEncoding.serialize wideRun.witness
    | throw <| IO.userError "missing serialization wire at the capacity"
  unless wideBytes == proof do throw <| IO.userError "serialization differs at the capacity"
  IO.println s!"the range of capacity {capacity} serializes the proof back"
  checkCases dir code s range c
