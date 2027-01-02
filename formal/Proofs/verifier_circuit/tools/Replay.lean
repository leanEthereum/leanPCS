import VerifierCircuit.Statement
import Spec.VerifierCircuit.Universal.Walk

namespace Spec.VerifierCircuit.Universal

open LeanVM.Parameters Transcript
open LeanVM.Protocol (Digest256)

/-- `run` with the IV of the bytecode given, so that one hash of the bytecode serves each run. -/
private def runAt (iv : Digest256) (code : List K) (r : Range) (input : Vector UInt8 32) (proof : List UInt8) :
    Option Recorded := do
  let l ← r.layout code
  let ((result, pool, t), b) ← (do
    let ws ← publicWords input
    let t ← Transcript.new proof iv ws
    let (result,t) ← (walk l r ws).run t
    let ((_, pool),t) ← (Whir.verifyWhir Merkle.openings result.opening).run t
    pure (result, pool, t) : Build _).run {}
  let f := b.finishWithWires
  return ⟨f.circuit, ⟨⟨⟨f.wires, t.front, #[], result.bytecodePoint, result.bytecodeValue⟩, t.units⟩, pool⟩,
    f.witness, t.cursor.finish⟩

private theorem runAt_fiatShamirIv (code : List K) (r : Range) (input : Vector UInt8 32) (proof : List UInt8) :
    runAt (LeanVM.Protocol.Verifier.fiatShamirIv code) code r input proof = run code r input proof := rfl

/-- `circuit` with the IV of the bytecode given. -/
private def circuitAt (iv : Digest256) (code : List K) (r : Range) : Option (Circuit × PoolEncoding) := do
  let recorded ← runAt iv code r (Vector.replicate 32 0) []
  return (recorded.circuit, recorded.encoding)

private theorem circuitAt_fiatShamirIv (code : List K) (r : Range) :
    circuitAt (LeanVM.Protocol.Verifier.fiatShamirIv code) code r = circuit code r := rfl

end Spec.VerifierCircuit.Universal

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

/-- `multilinearEval (words.map ofK) point`, with the value `value` of `code` at `known` given. -/
private def evalKnown (code : List K) (known : List E) (value : E) (words : List K) (point : List E) : E :=
  if words = code ∧ point = known then value else multilinearEval (words.map ofK) point

private theorem evalKnown_eq {code : List K} {known : List E} {value : E}
    (h : value = multilinearEval (code.map ofK) known) (words : List K) (point : List E) :
    evalKnown code known value words point = multilinearEval (words.map ofK) point := by
  unfold evalKnown
  split
  · next same => obtain ⟨rfl, rfl⟩ := same; exact h
  · rfl

/-- The check of the bytecode value by `eval`. -/
private def checkBy (eval : List K → List E → E) (words : List K) (point : List E) (value : E) :
    Compile.VerifierProgram Unit :=
  Compile.VerifierProgram.require (eval words point = value)

private theorem checkBy_evalKnown {code : List K} {known : List E} {value : E}
    (h : value = multilinearEval (code.map ofK) known) :
    checkBy (evalKnown code known value) = computedBytecodeValue := by
  funext words point claimed
  simp only [checkBy, evalKnown_eq h, computedBytecodeValue]

/-- `verifyWith keccakPerm` with the IV of the bytecode and the check of the bytecode value given. -/
private def verifyAt (iv : Digest256) (check : List K → List E → E → Compile.VerifierProgram Unit) (code : List K)
    (digest : Digest256) (proof : Compile.Proof) : Bool := Id.run do
  let seed ← keccakPerm (Compile.seedInput iv digest)
  Compile.runProof keccakPerm (verifyExecution check code digest) seed proof

private theorem verifyAt_fiatShamirIv (code : List K) (digest : Digest256) (proof : Compile.Proof) :
    verifyAt (fiatShamirIv code) computedBytecodeValue code digest proof =
      Id.run (verifyWith keccakPerm code digest proof) := rfl

/-- `Statement.satisfied` at the bytecode point that the witness's ports hold, the only point that can satisfy it.
`eval` is the multilinear extension of `code`. -/
private def satisfiedAt (code : List K) (eval : List E → E) (c : Circuit) (input : Vector UInt8 32)
    (w : Array UInt64) : Bool :=
  let own := c.ports.toList.map (w.getD · 0)
  let point := extsOfLimbs ((own.drop 4).take (own.length - 7))
  2 ^ point.length == code.length && decide (c.Satisfied w
    (_root_.VerifierCircuit.Statement.publicWords input point (eval point)))

/-- Each case of `cases.rs` at its class: the Lean stock verifier gives the Rust verdict, the Lean builder the Rust
witness, whether the cursors meet and whether the witness satisfies the circuit. The circuit accepts exactly what the
stock verifier accepts at this class. `range` gives the range of one class with the capacity of the honest class. Each
case runs in its own task and gives its line. -/
private def checkCases (dir : System.FilePath) (iv : Digest256) (eval : List K → List E → E) (code : List K)
    (s : Shape) (range : Shape → Universal.Range) (c : Circuit) : IO (List (Task (Except IO.Error String))) := do
  ((← IO.FS.readFile (dir / "rejected" / "list")).splitOn "\n" |>.filter (· ≠ "")).mapM fun line => IO.asTask do
    let [name, stock, read, satisfied] := line.splitOn " " | throw <| IO.userError s!"bad case {line}"
    let caseDir := dir / "rejected" / name
    let input ← readInput (caseDir / "input")
    let proof := (← IO.FS.readBinFile (caseDir / "proof")).data.toList
    let s' ← readShape (caseDir / "shape")
    let accepts := verifyAt iv (checkBy eval) code (Security.Pi1.digest input) proof
    unless (if accepts then "accept" else "reject") == stock do
      throw <| IO.userError s!"{name}: the Lean stock verifier differs"
    let some c := if s' == s then some c else (Universal.circuitAt iv code (range s')).map (·.1)
      | throw <| IO.userError s!"{name}: no circuit"
    let some r := Universal.runAt iv code (range s') input proof | throw <| IO.userError s!"{name}: builder rejected"
    unless r.circuit == c do throw <| IO.userError s!"{name}: recorded topology"
    unless r.witness.toList == (← wordsOfFile (caseDir / "witness")) do
      throw <| IO.userError s!"{name}: witness differs"
    let sat := satisfiedAt code (eval code) c input r.witness
    unless toString r.consumed == read && toString sat == satisfied do
      throw <| IO.userError s!"{name}: Lean read {r.consumed} satisfied {sat}, Rust read {read} satisfied {satisfied}"
    unless (r.consumed && sat) == (accepts && s' == s) do
      throw <| IO.userError s!"{name}: the circuit and the stock verifier disagree"
    return s!"{name}: stock {stock}, read {read}, satisfied {satisfied} on both sides"

def main (args : List String) : IO Unit := do
  let [folder] := args | throw <| IO.userError "expected fixture directory"
  let dir : System.FilePath := folder
  let s ← readShape (dir / "shape")
  let input ← readInput (dir / "input")
  let code := (← wordsOfFile (dir / "code")).map K.ofLane
  let proof := (← IO.FS.readBinFile (dir / "proof")).data.toList
  let some capacity := (s.layout code).map (·.stackLog) | throw <| IO.userError "the class is rejected"
  let range := fun (s : Shape) => (⟨s, s, capacity⟩ : Universal.Range)
  let rustClaim ← wordsOfFile (dir / "claim")
  let known := (extsOfLimbs rustClaim).dropLast
  let knownValue := Task.spawn fun _ => multilinearEval (code.map ofK) known
  let iv := fiatShamirIv code
  let wide := Task.spawn fun _ => Universal.Range.ofCapacity code capacity
  let wideFixed := wide.map (·.bind (Universal.circuitAt iv code ·))
  let wideHonest := wide.map (·.bind (Universal.runAt iv code · input proof))
  let some (c, e) := Universal.circuitAt iv code (range s) | throw <| IO.userError "fixed circuit"
  let eval := evalKnown code known (← IO.wait knownValue)
  let cases ← checkCases dir iv eval code s range c
  let some r := Universal.runAt iv code (range s) input proof | throw <| IO.userError "builder rejected"
  unless r.consumed && r.circuit == c do throw <| IO.userError "recorded topology or reader"
  unless r.witness.toList == (← wordsOfFile (dir / "witness")) do throw <| IO.userError "witness cells differ"
  let some (bytes, claim) := e.serialize r.witness | throw <| IO.userError "missing serialization wire"
  unless bytes == proof do throw <| IO.userError "serialization differs"
  let digest := Security.Pi1.digest input
  let stock := Task.spawn fun _ => verifyAt iv (checkBy eval) code digest bytes
  let cs := claim.bytecodePoint ++ [claim.bytecodeValue]
  unless cs.flatMap (fun v => (words v).toList) == rustClaim do
    throw <| IO.userError "bytecode claim differs"
  unless 2 ^ claim.bytecodePoint.length == code.length && eval code claim.bytecodePoint == claim.bytecodeValue do
    throw <| IO.userError "fixed bytecode evaluation differs"
  let pub := _root_.VerifierCircuit.Statement.publicWords input claim.bytecodePoint claim.bytecodeValue
  unless decide (c.Satisfied r.witness pub) do throw <| IO.userError "unsatisfied circuit"
  unless LeanVM.Protocol.Verifier.verifyDeferred code iv digest claim bytes && stock.get do
    throw <| IO.userError "stock verifier rejected"
  IO.println <| s!"{r.witness.size} witness cells agree, {bytes.length} bytes recovered, " ++
    "both stock verification modes accepted"
  unless wide.get.isSome do throw <| IO.userError "no range of the capacity"
  let some (wideCircuit, wideEncoding) := wideFixed.get | throw <| IO.userError "no circuit of the capacity"
  unless wideEncoding.pool.openings.any (·.rowWords.entries.length > 1) do
    throw <| IO.userError "the range of the capacity has one row length"
  let some wideRun := wideHonest.get | throw <| IO.userError "builder rejected at the capacity"
  unless wideRun.consumed && wideRun.circuit == wideCircuit do
    throw <| IO.userError "recorded topology or reader at the capacity"
  let some (wideBytes, _) := wideEncoding.serialize wideRun.witness
    | throw <| IO.userError "missing serialization wire at the capacity"
  unless wideBytes == proof do throw <| IO.userError "serialization differs at the capacity"
  IO.println s!"the range of capacity {capacity} serializes the proof back"
  for case in cases do IO.println (← IO.ofExcept (← IO.wait case))
