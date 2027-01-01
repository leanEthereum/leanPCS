module

public import LeanPCS.Spec.VerifierCircuit.Universal.Walk
public import LeanPCS.Security.Middle.Protocol

/-! # The verifier circuit is correct

The public words bind the input and the bytecode evaluation on the fixed table of M.

A reader reviews this file, `Spec.VerifierCircuit.Circuit` (`Circuit.Satisfied`), `Security.Middle` (`acceptsU`,
`Deferred`, `fits`) and `Spec.Verifier`. The builder (`Universal.Range.ofCapacity`, `Universal.circuit`) and
`Universal.PoolEncoding.serialize` are not trusted, because `CircuitCorrect` states that their output is correct.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Statement

open Spec Field LeanIsa VerifierCircuit
open LeanPCS.Security.Middle (Input)

/-- The four words of the input, then the three limbs of each coordinate of the point and of the value. The ports
read each eight bytes of the input as a big-endian word, and `Security.Middle.digest` reads them as a little-endian
word. Thus each port is the byte reversal of a lane of the digest. -/
def publicWords (i : Input) (point : List E) (value : E) : Array UInt64 :=
  (((List.range 4).map fun k => Keccak.littleEndianLane ((i.toList.drop (8*k)).take 8).reverse 0) ++
    (point ++ [value]).flatMap (fun v => (words v).toList)).toArray

/-- The witness satisfies the circuit for some point of the bytecode's length, with the input, the point and the
bytecode's value at the point as the public words. The stock proof selects the point, so the statement quantifies
it. The ports of the witness hold it, so at most one point is possible. -/
def satisfied (p : LeanIsaProgram) (c : Circuit) (i : Input) (w : Array UInt64) : Prop :=
  let code := bytecodeWords p
  ∃ point : List E, 2 ^ point.length = code.length ∧
    c.Satisfied w (publicWords i point (Verifier.multilinearEval (code.map ofK) point))

/-- The circuit of the capacity `cap`: the circuit of the range of classes that `Range.ofCapacity` gives. -/
def circuit (code : List K) (cap : Security.Middle.Capacity) : Option (Circuit × Universal.PoolEncoding) := do
  Universal.circuit code (← Universal.Range.ofCapacity code cap)

/-- The capacity is at most upstream's largest stack, and the smallest class of the program is within it. -/
def Admitted (p : LeanIsaProgram) (cap : Security.Middle.Capacity) : Prop :=
  cap ≤ Verifier.Whir.maxLogStack ∧
    ((Verifier.buildLayout (bytecodeWords p) LeanIsa.minLogMem (Verifier.tableLogFloors.map (2 ^ ·))).map
      (fun layout => decide (layout.stackLog ≤ cap))) = some true

/-- At each capacity that `Admitted` accepts, the builder gives a circuit and a serializer with two properties. Each
witness that satisfies the circuit serializes to a proof and a bytecode claim that the deferring stock verifier
accepts (`deferred`). Each proof that the stock verifier accepts with a stack of at most `2^cap` elements has a
satisfying witness that serializes back to the same proof (`replay`). The capacity bounds only the stack, so one circuit
covers each memory size, table height and rate within it. -/
def CircuitCorrect : Prop :=
  ∀ (p : LeanIsaProgram) (cap : Security.Middle.Capacity), Admitted p cap →
    ∃ c e, circuit (bytecodeWords p) cap = some (c, e) ∧
      Security.Middle.CircuitCorrect p cap (satisfied p c) e.serialize

end VerifierCircuit.Statement
