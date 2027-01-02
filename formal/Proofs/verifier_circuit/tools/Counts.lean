import Spec.VerifierCircuit.Walk
import Spec.VerifierCircuit.Universal.Walk

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier VerifierCircuit

namespace Counts

def summary (c : Circuit) : List Nat :=
  [c.permutations.size, c.gates.size, c.cells, c.constants.size, c.ports.size] ++
    c.shuffles.toList.map (·.src.length)

/-- The XOR bytecode at a small class. -/
def small : List K × Shape :=
  (LeanVM.bytecodeWords ⟨0, by decide, fun _ => .xor 0 0 0⟩, ⟨7, [2, 0, 0, 0, 0,
                                                                   LeanVM.Protocol.Verifier.keccakMinStepsLog], 2⟩)

private def wordsOfFile (p : System.FilePath) : IO (List UInt64) := do
  let bs ← IO.FS.readBinFile p
  unless bs.size % 8 = 0 do throw <| IO.userError s!"partial word in {p}"
  return (List.range (bs.size / 8)).map fun j =>
    (List.range 8).foldr (fun i w => (w <<< 8) ||| bs[8*j+i]!.toUInt64) 0

/-- The class in `dir` as `replay.rs` writes it. -/
def readShape (dir : System.FilePath) : IO Shape := do
  let logMem :: rate :: heights ← wordsOfFile (dir / "shape") | throw <| IO.userError "bad shape"
  return ⟨logMem.toNat, heights.map UInt64.toNat, rate.toNat⟩

/-- The program and the class in `dir`. -/
def readClass (dir : System.FilePath) : IO (List K × Shape) := do
  return ((← wordsOfFile (dir / "code")).map K.ofLane, ← readShape dir)

def publicInput : Vector UInt8 32 := Vector.ofFn (fun i => i.val.toUInt8)

/-- The classes between `low` and `high`, with the stack log of `high` as the capacity. -/
def between (code : List K) (low high : Shape) : Option Universal.Range := do
  return ⟨low, high, (← high.layout code).stackLog⟩

def counts (code : List K) (s : Shape) : Option (List Nat × Circuit) := do
  let (_, prefixCircuit, _) ← record do
    let input ← publicWords publicInput
    let t ← Transcript.new [] (LeanVM.Protocol.Verifier.fiatShamirIv code) input
    discard <| (readAnnounced s).run t
  let (c, _) ← Universal.circuit code (← between code s s)
  return (summary prefixCircuit ++ summary c, c)

/-- The range up to the class in the directory `bound`, or the range of the stack log capacity `bound`. -/
def readRange (code : List K) (low : Shape) (bound : String) : IO Universal.Range := do
  let range ← match bound.toNat? with
    | some capacity => pure (Universal.Range.ofCapacity code capacity)
    | none => between code low <$> readShape bound
  let some range := range | throw <| IO.userError "range rejected"
  return range


private def word (buf : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut buf := buf
  for i in [:8] do buf := buf.push (v >>> (8*i).toUInt64).toUInt8
  return buf

private def wires {n : Nat} (buf : ByteArray) (ws : Vector Word n) : ByteArray :=
  ws.toArray.foldl (fun b i => word b i.toUInt64) buf

def wiring (c : Circuit) : ByteArray := Id.run do
  let mut buf := ByteArray.empty
  for g in c.gates do
    buf := wires (wires (wires (wires buf g.a) g.b) g.c) g.d
  for p in c.permutations do buf := wires (wires buf p.input) p.output
  for s in c.shuffles do
    for (a,b) in s.src ++ s.dst do buf := wires (wires buf a) b
  for (i,v) in c.constants do buf := word (word buf i.toUInt64) v
  for i in c.ports do buf := word buf i.toUInt64
  return buf

end Counts

def main (args : List String) : IO Unit := do
  let (ns, c) ← match args with
    | [_, dir, bound] =>
      let (code, low) ← Counts.readClass dir
      let some (c, _) := Universal.circuit code (← Counts.readRange code low bound)
        | throw <| IO.userError "range rejected"
      pure (Counts.summary c, c)
    | _ =>
      let (code, s) ← if let [_, dir] := args then Counts.readClass dir else pure Counts.small
      let some (ns,c) := Counts.counts code s | throw <| IO.userError "shape or recorder rejected"
      pure (ns, c)
  if let path :: _ := args then IO.FS.writeBinFile path (Counts.wiring c)
  IO.println (String.intercalate " " (ns.map toString))
