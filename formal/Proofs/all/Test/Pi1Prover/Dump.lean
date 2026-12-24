module

public import Spec.Pi1.Prover
public import Test.Fast.Pi1
public import Test.Hex

/-!
# π1's prover against the Rust: the dump

What `crates/leanvm/univariate/tests/lean_pi1_prover.rs` writes from a real trace (its module documentation lists
the files): the witness (the program, the memory, the step count, the public input), every intermediate of the Rust's
proof (the placed tables, `q_flock`, the three stacks, the heap, the challenges, the stream's offsets after each
phase, the combined claims) and the proof (the stream, the three claims and openings).
-/

@[expose] public section

namespace Pi1Prover

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics Spec.Pi1.Prover

/-- A line of `meta.txt`: its key and its words. -/
abbrev Meta := List (String × List String)

/-- **The dump**: its directory and `meta.txt`. -/
structure Dump where
  dir : System.FilePath
  lines : Meta

/-- The words of a key (the first line with it). -/
def Dump.field (d : Dump) (key : String) : List String := ((d.lines.find? (·.1 == key)).map (·.2)).getD []

/-- Every line of a key. -/
def Dump.fields (d : Dump) (key : String) : List (List String) := (d.lines.filter (·.1 == key)).map (·.2)

/-- A number field. -/
def Dump.nat (d : Dump) (key : String) : Nat := ((d.field key).headD "0").toNat!

/-- A hexadecimal number. -/
def hexNat (s : String) : Nat := s.foldl (fun acc c ↦ 16 * acc + Test.hexDigit c) 0

/-- An element `c0:c1:c2` in hex. -/
def hexE (s : String) : E :=
  match s.splitOn ":" with
  | [a, b, c] => E.ofLimbs (K.ofLane (hexNat a).toUInt64) (K.ofLane (hexNat b).toUInt64) (K.ofLane (hexNat c).toUInt64)
  | _ => 0

/-- An element as `c0:c1:c2` in hex. -/
def showE (x : E) : String :=
  let h := fun (k : K) ↦ String.ofList (Nat.toDigits 16 k.lane.toNat)
  s!"{h x.c0}:{h x.c1}:{h x.c2}"

/-- The challenges of a `challenges NAME …` line. -/
def Dump.challenges (d : Dump) (name : String) : List E :=
  (((d.fields "challenges").find? (·.headD "" == name)).map (·.drop 1)).getD [] |>.map hexE

/-- The stream's length after a phase (`offset NAME BYTES`). -/
def Dump.offset (d : Dump) (name : String) : Nat :=
  ((((d.fields "offset").find? (·.headD "" == name)).map (·.drop 1)).getD [] |>.headD "0").toNat!

/-- Read `meta.txt`. -/
def Dump.load (dir : System.FilePath) : IO Dump := do
  let text ← IO.FS.readFile (dir / "meta.txt")
  let lines := (text.splitOn "\n").filterMap fun line ↦
    match (line.splitOn " ").filter (· ≠ "") with
    | key :: words => some (key, words)
    | [] => none
  pure ⟨dir, lines⟩

/-- A file of little-endian 64-bit words. -/
def Dump.words (d : Dump) (file : String) : IO (Array UInt64) := do
  let bytes ← IO.FS.readBinFile (d.dir / file)
  pure (Array.ofFn (n := bytes.size / 8) fun i ↦
    (List.range 8).foldl (fun acc k ↦ acc ||| (bytes.get! (8 * i.val + k)).toUInt64 <<< (8 * k).toUInt64) 0)

/-- A file of words as `K`. -/
def Dump.kWords (d : Dump) (file : String) : IO (Array K) := (·.map K.ofLane) <$> d.words file

/-- A file's bytes. -/
def Dump.bytes (d : Dump) (file : String) : IO Bytes := (·.toList) <$> IO.FS.readBinFile (d.dir / file)

/-- The shape. -/
def Dump.shape (d : Dump) : Shape :=
  ⟨d.nat "log_mem", d.nat "log_bytecode", (d.field "rows").map String.toNat!⟩

/-- The public input. -/
def Dump.publicInput (d : Dump) : Bytes := Test.unhex ((d.field "public").headD "")

/-- The program's IV. -/
def Dump.programIv (d : Dump) : Bytes := Test.unhex ((d.field "program_iv").headD "")

/-- The setup commitment. -/
def Dump.setup (d : Dump) : LeanPcs.Commitment :=
  ⟨LeanPcs.digestOfBytes (Test.unhex ((d.field "setup_root").headD "")), hexE ((d.field "setup_ood").headD "")⟩

/-- **An instruction** from its sixteen slots (`KeccakVm.encodeSlots`' inverse on encodings; checked by the caller). -/
def decodeInstr (s : Nat → K) : KeccakVm.Instr :=
  let code := s 3
  let op := ((List.range 6).find? fun k ↦ KeccakVm.gk k == code).getD 0
  match op with
  | 0 => .xor (s 4) (s 5) (s 6)
  | 1 => .mulNative (s 4) (s 5) (s 6)
  | 2 => .setConstant (s 4) ⟨s 5, s 6, s 7⟩
  | 3 => .deref (s 4) (s 5) (s 6) (if s 7 == 1 then .pc else if s 8 == 1 then .fp else .cell)
  | 4 => .jump (s 4) (s 5) (s 6)
  | _ => .sha3 (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10)

/-- **The program** of leanVM's stacked bytecode (word `instruction + 2^logBytecode · slot`), and whether every
instruction's slots `3 … 15` are its decoding's (`encodeSlots`). -/
def Dump.program (d : Dump) : IO (KeccakVm.Program × Bool) := do
  let words ← d.kWords "bytecode.bin"
  let lb := d.nat "log_bytecode"
  let n := 2 ^ lb
  let slot := fun (i s : Nat) ↦ words.getD (i + n * s) 0
  let code := Array.ofFn (n := n) fun i ↦ decodeInstr (slot i.val)
  let ok := (List.range n).all fun i ↦
    let enc := KeccakVm.encodeSlots (code.getD i default)
    (List.range' 3 13).all fun s ↦ enc.getD s 0 == slot i s
  pure (⟨lb, code⟩, ok)

/-- **The witness**: the memory (three limbs a word) and the step count. -/
def Dump.witness (d : Dump) : IO KeccakVm.Witness := do
  let words ← d.kWords "memory.bin"
  let lm := d.nat "log_mem"
  let memory := Array.ofFn (n := 2 ^ lm) fun i ↦
    E.ofLimbs (words.getD (3 * i.val) 0) (words.getD (3 * i.val + 1) 0) (words.getD (3 * i.val + 2) 0)
  pure ⟨lm, memory, d.nat "steps"⟩

/-- The index of the first difference of two lists (their common length if none). -/
def firstDifference {α : Type} [BEq α] (a b : List α) : Nat :=
  ((a.zip b).findIdx? fun (x, y) ↦ x != y).getD (min a.length b.length)

/-- Report a comparison: `ok` or the first difference. -/
def report {α : Type} [BEq α] [ToString α] (label : String) (lean rust : List α) : IO Bool := do
  if lean == rust then
    IO.println s!"ok   {label} ({rust.length})"
    pure true
  else
    let i := firstDifference lean rust
    IO.println s!"FAIL {label}: lengths {lean.length} (Lean) {rust.length} (Rust), first difference at {i}: \
      {(lean[i]?).map toString} vs {(rust[i]?).map toString}"
    pure false

end Pi1Prover

end
