import Spec.Pi1.Setup
import Spec.VerifierCircuit.Universal.Walk
import Spec.Inner.Deployment
import Spec.Inner.Program
import Spec.Inner.Release
import Pi1.Statement.Setup
import Pi1SetupFast
import Test.Capacity
import Test.Fast.Contracts

/-!
# `pi1-setup-diff`: π1's circuit and setup at the deployment

`lake exe pi1-setup-diff capacity DIR…` reads the classes that `crates/leanvm/rec_2/tests/lean_pi1_data.rs`
(`class`) writes, the stacked bytecode and the class of each guest. It builds the Lean circuit of the range of the
capacity (`Test.Capacity`, `Universal.Range.ofCapacity`, `Universal.circuit`) from the bytecode and checks that the
capacity is admitted, that the class of each directory's guest is in the range, that the range's bytes are the
deployment's, that the circuit is well formed (`Pi1.Statement.WellFormed`), that the program's IV
(`LeanVM.Protocol.Verifier.fiatShamirIv`) is the release's, that the Keccak-256 digest of `Spec.Pi1.serialized` is
    the deployment's
`circuitDigest`, and that `Spec.Pi1.Setup.new` at the deployment's root gives its layout and IV and the words of `F`
whose leanPCS commitment with Keccak-f[1600] is that root. A serialized circuit with one changed bit must fail the
digest, words of `F` with one changed bit must fail the root, and π1's IV at a range with one changed bit must not be the
deployment's. The bytecode must be the words of its decoded program (`Spec.Inner.programOf`), and one changed word must
fail.

`lake exe pi1-setup-diff sample DIR` checks `Setup.new` against the Rust's `Setup::new` on the sample that
`crates/leanvm/rec_1/tests/circuit.rs` (`lean_setup_vector`) writes, a circuit read back from its serialization: the
layout, the IV and F's root.
-/

open Spec LeanVM.Parameters Spec.Pi1
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

deriving instance DecidableEq for Keccak.Packs, Block, Records, Layout

instance (c : VerifierCircuit.Circuit) : Decidable (Pi1.Statement.WellFormed c) := by
  unfold Pi1.Statement.WellFormed; infer_instance

def bytesOfFile (p : System.FilePath) : IO Bytes := return (← IO.FS.readBinFile p).data.toList

/-- Eight bytes a word, the low byte first. -/
def wordsOf (bytes : ByteArray) : List Nat :=
  (List.range (bytes.size / 8)).map fun j => (List.range 8).foldr (fun i w => w * 256 + bytes[8*j+i]!.toNat) 0

def wordsOfFile (p : System.FilePath) : IO (List Nat) := wordsOf <$> IO.FS.readBinFile p

/-- The bytes of a class (`Shape::bytes`), each number as four bytes with the high byte first. -/
def shapeBytes (s : VerifierCircuit.Shape) : Bytes :=
  ([s.logMemory] ++ s.tableLogHeights ++ [s.logInvRate]).flatMap fun x =>
    (List.range 4).reverse.map fun i => (x >>> (8 * i)).toUInt8

abbrev Parse := StateT (List Nat) Option

def next : Parse Nat := do
  let w :: ws ← get | failure
  set ws
  return w

def ext : Parse VerifierCircuit.Ext := return #v[← next, ← next, ← next]

def many {α : Type} (n : Nat) (p : Parse α) : Parse (List α) := (List.range n).mapM fun _ => p

/-- The circuit of its serialization (`serialized`). -/
def circuitOf : Parse VerifierCircuit.Circuit := do
  let [cells, calls, gates, shuffles, pins, ports] ← many 6 next | failure
  let lanes : Parse VerifierCircuit.Lanes := (Vector.replicate 25 ()).mapM fun _ => next
  let permutations ← many calls (return ⟨← lanes, ← lanes⟩)
  let gates ← many gates (return ⟨← ext, ← ext, ← ext, ← ext⟩)
  let shuffles ← many shuffles do
    let n ← next
    return ⟨← many n (return (← ext, ← ext)), ← many n (return (← ext, ← ext))⟩
  let constants ← many pins (return (← next, (← next).toUInt64))
  let ports ← many ports next
  return ⟨cells, gates.toArray, permutations.toArray, shuffles.toArray, constants.toArray, ports.toArray⟩

/-- Each item's words after the count of the items. -/
def list {α : Type} (words : α → List Nat) (xs : List α) : List Nat := xs.length :: xs.flatMap words

def column (c : Column) : List Nat := [c.stack, c.offset, c.vars]

/-- π1's layout as words, the fields in order (`layout_words` of `crates/leanvm/rec_1/tests/lean/layout.rs`). -/
def layoutWords (l : Layout) : List Nat :=
  let block (b : Block) := [b.offset, b.vars] ++ list column b.value ++ column b.sigma ++ list column b.b ++
    list column b.q
  let r := l.records
  [l.packs.log, l.packs.overflow.toNat, l.packs.nested.toNat, l.gateVars] ++ list (list column) l.operands ++
    list column l.pack ++ list column l.masks ++
    list column l.quotient ++ list column l.lanes ++ list column l.raw ++ list block l.blocks ++ [r.vars] ++
    column r.lev ++ list (list column) r.fields ++ column r.ord ++ [r.offset] ++ list column r.b ++
    list column r.q ++ [l.«public»] ++ list (fun k => [k.lane.toNat]) l.ports ++ column l.bytecode ++
    list ([·]) l.stacks ++ list (fun b => [b.toNat]) l.fixed

def check (ok : IO.Ref Bool) (what : String) (b : Bool) : IO Unit := do
  IO.println s!"  {if b then "ok  " else "FAIL"} {what}"
  unless b do ok.set false

/-- F's root is leanPCS's commitment with Keccak-f[1600] of the setup's words of `F` at its stack's shape
(`Pi1.Statement.stackShape`). -/
def fixedRootHolds (st : Setup) (root : Bytes) : Bool :=
  decide (Security.Contracts.keccakCommitment (st.layout.stacks.getD f 0)
    (Vector.ofFn fun x => st.fixed.getD x 0) = some ⟨LeanPcs.digestOfBytes root⟩)

/-- `Setup.new` and its time. -/
def timedSetup (c : VerifierCircuit.Circuit) (bytecode : List UInt64) (shape root : Bytes) : IO (Option Setup) := do
  let start ← IO.monoMsNow
  let st := Setup.new c bytecode shape root
  IO.println s!"  Setup.new: {if st.isSome then "a setup" else "none"}, {(← IO.monoMsNow) - start} ms"
  return st

/-- The circuit `c` of the bytecode `code` and its setup against π1's data `cls` and π2's release `release`. -/
def setupCheck (ok : IO.Ref Bool) (lanes : List UInt64) (code : List K) (c : VerifierCircuit.Circuit)
    (cls : Inner.Data.Class) (release : Inner.Release.Class) : IO Unit := do
  check ok "the circuit is well formed" (decide (Pi1.Statement.WellFormed c))
  let bytes := serialized c
  check ok "the digest of the serialized circuit is the class's" (keccak256 bytes == cls.circuitDigest)
  check ok "a serialized circuit with one changed bit fails" (keccak256 (bytes.modify 0 (· ^^^ 1)) != cls.circuitDigest)
  check ok "the program's IV is the release's" (LeanVM.Protocol.Verifier.fiatShamirIv code == release.programIv)
  let isProgram (words : List K) : Bool := (Inner.programOf words).map LeanVM.bytecodeWords == some words
  let decodeStart ← IO.monoMsNow
  let decoded := isProgram code
  check ok s!"the bytecode is the words of a program (programOf, bytecodeWords), {(← IO.monoMsNow) - decodeStart} ms"
    decoded
  check ok "a bytecode with one changed word fails" (!isProgram (code.set 0 1))
  check ok "π1's IV at F's root, the shape and the digest is the class's"
    (Inner.iv cls.layout.fixed cls.shape cls.circuitDigest == cls.iv)
  let some st ← timedSetup c lanes cls.shape cls.layout.fixed | check ok "Setup.new gives a setup" false
  check ok "the setup's layout is the class's" (decide (st.layout = cls.layout))
  check ok "the setup's IV is the class's" (st.iv == cls.iv)
  check ok "F's root is the commitment of the setup's words" (fixedRootHolds st cls.layout.fixed)
  check ok "words of F with one changed bit fail" (!fixedRootHolds { st with fixed := st.fixed.modify 0 (· + 1) }
    cls.layout.fixed)

/-- The bytes of a range (`Range::bytes`): the bytes of its two bounds, then the capacity as four bytes with the high
byte first. -/
def rangeBytes (r : VerifierCircuit.Universal.Range) : Bytes :=
  shapeBytes r.low ++ shapeBytes r.high ++ (List.range 4).reverse.map fun i => (r.capacity >>> (8 * i)).toUInt8

/-- The capacity is at most upstream's largest stack, and the smallest class of the program is within it. -/
def capacityAdmitted (code : List K) (capacity : Nat) : Bool :=
  capacity ≤ LeanVM.Parameters.Whir.maxLogStack &&
    (LeanVM.Protocol.Verifier.buildLayout code LeanVM.Parameters.minLogMem (LeanVM.Protocol.Verifier.tableLogFloors.map
        (2 ^ ·))).any (·.stackLog ≤ capacity)

/-- The deployment at the capacity against `Test.Capacity`: the circuit of the range of the capacity of the program in
the first directory and its setup, and the class of each directory's guest of that program in the range. -/
def capacityCheck (ok : IO.Ref Bool) (dirs : List System.FilePath) : IO Unit := do
  let some first := dirs.head? | throw <| IO.userError "no directory"
  let lanes := (← wordsOfFile (first / "code")).map (·.toUInt64)
  let code := lanes.map K.ofLane
  let capacity := Test.Capacity.capacity
  let data := Test.Capacity.data
  check ok s!"the capacity {capacity} is admitted" (capacityAdmitted code capacity)
  let some r := VerifierCircuit.Universal.Range.ofCapacity code capacity | throw <| IO.userError "no range"
  for dir in dirs do
    let logMemory :: rate :: heights ← wordsOfFile (dir / "shape") | throw <| IO.userError s!"{dir}: no class"
    let s : VerifierCircuit.Shape := ⟨logMemory, heights, rate⟩
    check ok s!"{dir}: the program is the first directory's" ((← wordsOfFile (dir / "code")) == lanes.map (·.toNat))
    check ok s!"{dir}: the class is in the range, its stack log within the capacity"
      (r.has s && (s.layout code).any (·.stackLog ≤ capacity))
  let bytes := rangeBytes r
  check ok "the range's bytes are the deployment's" (bytes == data.shape)
  check ok "π1's IV at a range with one changed bit is not the deployment's"
    (Inner.iv data.layout.fixed (bytes.modify (bytes.length - 1) (· ^^^ 1)) data.circuitDigest != data.iv)
  let start ← IO.monoMsNow
  let some (c, _) := VerifierCircuit.Universal.circuit code r | throw <| IO.userError "no circuit"
  IO.println s!"the capacity {capacity}: {c.gates.size} gates, {(← IO.monoMsNow) - start} ms"
  IO.println s!"  {c.permutations.size} Keccak-f calls"
  check ok s!"the circuit has the {Test.Capacity.calls} Keccak-f calls of `Test.Capacity`"
    (c.permutations.size == Test.Capacity.calls)
  setupCheck ok lanes code c data Test.Capacity.release

/-- `Setup.new` on the sample against the Rust's setup. -/
def sampleCheck (ok : IO.Ref Bool) (dir : System.FilePath) : IO Unit := do
  let bytes ← IO.FS.readBinFile (dir / "circuit")
  let some (c, []) := circuitOf.run (wordsOf bytes) | throw <| IO.userError s!"{dir}: no circuit"
  check ok "the circuit reads back to its serialization" (serialized c == bytes.data.toList)
  let bytecode := (← wordsOfFile (dir / "bytecode")).map (·.toUInt64)
  let root ← bytesOfFile (dir / "root")
  let some st ← timedSetup c bytecode (← bytesOfFile (dir / "shape")) root | check ok "Setup.new gives a setup" false
  check ok "the layout is the Rust's" (layoutWords st.layout == (← wordsOfFile (dir / "layout")))
  check ok "the IV is the Rust's" (st.iv == (← bytesOfFile (dir / "iv")))
  check ok "F's root is the commitment of the setup's words" (fixedRootHolds st root)

def main (args : List String) : IO UInt32 := do
  let ok ← IO.mkRef true
  match args with
  | "capacity" :: dirs@(_ :: _) => capacityCheck ok (dirs.map System.FilePath.mk)
  | ["sample", dir] => sampleCheck ok dir
  | _ => throw <| IO.userError "usage: pi1-setup-diff capacity DIR… | sample DIR"
  return if ← ok.get then 0 else 1
