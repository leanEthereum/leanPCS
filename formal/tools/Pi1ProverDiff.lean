import Spec.Pi1.Prover
import Pi1SetupFast
import Pi1ProverFast

/-!
# `pi1-prover-diff`: π1's Lean prover against the Rust prover

`lake exe pi1-prover-diff DIR` reads the sample that `crates/leanvm/rec_1/tests/circuit.rs` (`lean_prover_vector`)
writes: the serialized circuit, the witness, the bytecode, the shape's bytes, and the Rust prover's stream and three
openings. It makes the setup with `Spec.Pi1.Setup.new` at the root of `F`'s commitment, runs
`Spec.Pi1.Prover.prove` with Keccak-f[1600] on the witness, and checks that the stream and each opening are the
Rust's byte for byte.
-/

open Spec LeanVM.Parameters Spec.Pi1
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

def bytesOfFile (p : System.FilePath) : IO Bytes := return (← IO.FS.readBinFile p).data.toList

/-- Eight bytes a word, the low byte first. -/
def wordsOf (bytes : ByteArray) : List Nat :=
  (List.range (bytes.size / 8)).map fun j => (List.range 8).foldr (fun i w => w * 256 + bytes[8*j+i]!.toNat) 0

def wordsOfFile (p : System.FilePath) : IO (List Nat) := wordsOf <$> IO.FS.readBinFile p

abbrev Parse := StateT (List Nat) Option

def next : Parse Nat := do
  let w :: ws ← get | failure
  set ws
  return w

def many {α : Type} (n : Nat) (p : Parse α) : Parse (List α) := (List.range n).mapM fun _ => p

/-- The circuit of its serialization (`serialized`). -/
def circuitOf : Parse VerifierCircuit.Circuit := do
  let [cells, calls, gates, shuffles, pins, ports] ← many 6 next | failure
  let ext : Parse VerifierCircuit.Ext := return #v[← next, ← next, ← next]
  let lanes : Parse VerifierCircuit.Lanes := (Vector.replicate 25 ()).mapM fun _ => next
  let permutations ← many calls (return ⟨← lanes, ← lanes⟩)
  let gates ← many gates (return ⟨← ext, ← ext, ← ext, ← ext⟩)
  let shuffles ← many shuffles do
    let n ← next
    return ⟨← many n (return (← ext, ← ext)), ← many n (return (← ext, ← ext))⟩
  let constants ← many pins (return (← next, (← next).toUInt64))
  let ports ← many ports next
  return ⟨cells, gates.toArray, permutations.toArray, shuffles.toArray, constants.toArray, ports.toArray⟩

/-- The first byte where two byte lists differ, if they differ. -/
def firstDifference (a b : Bytes) : Option Nat :=
  if a == b then none else some (((a.zip b).findIdx? fun (x, y) => x != y).getD (min a.length b.length))

def check (ok : IO.Ref Bool) (what : String) (ours theirs : Bytes) : IO Unit := do
  match firstDifference ours theirs with
  | none => IO.println s!"  ok   {what}, {ours.length} bytes"
  | some at_ =>
    IO.println s!"  FAIL {what}: {ours.length} against {theirs.length} bytes, first difference at byte {at_}"
    ok.set false

def main (args : List String) : IO UInt32 := do
  let [dir] := args | throw <| IO.userError "usage: pi1-prover-diff DIR"
  let dir : System.FilePath := dir
  let some (c, []) := circuitOf.run (← wordsOfFile (dir / "circuit")) | throw <| IO.userError "no circuit"
  let witness := ((← wordsOfFile (dir / "witness")).map (·.toUInt64)).toArray
  let bytecode := (← wordsOfFile (dir / "bytecode")).map (·.toUInt64)
  let shape ← bytesOfFile (dir / "shape")
  let start ← IO.monoMsNow
  let some draft := Setup.new c bytecode shape [] | throw <| IO.userError "no setup"
  let fixedShape := Prover.stackShape draft.layout f
  let some fixed := Id.run (Spec.LeanPcs.Prover.commit keccakPerm fixedShape (Prover.stackVector fixedShape
      draft.fixed))
    | throw <| IO.userError "no commitment of F"
  let root := LeanPcs.digestBytes fixed.commitment.root
  let some st := Setup.new c bytecode shape root | throw <| IO.userError "no setup"
  IO.println s!"setup: {(← IO.monoMsNow) - start} ms"
  let input := ((Prover.ports c witness).take inputPorts).flatMap fun p => Chain.wordBe p.c0.lane
  let start ← IO.monoMsNow
  let some (stream, openings) := Id.run (Prover.prove keccakPerm keccakPerm st c witness st.iv input)
    | throw <| IO.userError "the Lean prover gives no proof"
  IO.println s!"Lean prover: {(← IO.monoMsNow) - start} ms"
  let ok ← IO.mkRef true
  check ok "the stream" stream (← bytesOfFile (dir / "stream"))
  for k in List.range 3 do
    check ok s!"opening {k}" (openings.toList.getD k ([], [])).2 (← bytesOfFile (dir / s!"opening{k}"))
  return if ← ok.get then 0 else 1
