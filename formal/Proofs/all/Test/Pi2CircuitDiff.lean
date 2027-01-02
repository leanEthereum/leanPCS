import Spec.Pi2.Compile
import Test.Fast.Pi2
import Spec.Recursion
import Test.Common

/-!
# `pi2-circuit-diff`: the Lean compiler against the Rust's

Reads the vectors `crates/leanvm/rec/tests/{lean_circuit_keccak,lean_d8_circuit,lean_pad_counts}.rs` write
(`LEAN_CIRCUIT_OUT`), runs the Lean transcription (`Spec.Pi2.Compile`) and prints its circuit as
`tests/support/mod.rs`'s `circuit_text` prints the Rust's: the regions, blocks, ports, calls, hashed claims, `κ`,
`σ` (by an FNV-1a hash and its Keccak-256) and the digest of `Spec.Pi2.adapt`'s circuit. Every line must
be equal.

- `pi2-circuit-diff graph G C…`: π1's recording `G` (`<vector>.graph`) compiled at each circuit file's width.
- `pi2-circuit-diff sponge C…`: the sponge circuits, SHAKE256's `sponge_<W>_<n>_<lanes>.circuit` and the chain's
  `chain_<W>_<n>_<lanes>.circuit`.
- `pi2-circuit-diff pad P`: `layout::pad_counts`'s vectors.
- `pi2-circuit-diff deployed`: `Spec.Recursion.deploymentsAgree`, the compiler's circuits of π1's recorded graphs
  (`Spec.Pi1.Data.graph`, `graph8`) = the generated instances' (`Spec.Pi2.Data`), their encoded claims too, and π1's
  contract IVs = `Spec.Pi1.contractIv` (`Deployment.pi1IvAgrees`), both folds at 128 and 8 signatures.
-/

open Spec Spec.Pi2 Spec.Pi2.Compile Spec.Pi2.Layout LeanVM.Parameters

namespace Pi2CircuitDiff

/-! ## Text -/

def hexNat (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- `s` without its first `k` characters. -/
def dropS (s : String) (k : Nat) : String := String.ofList (s.toList.drop k)

def hexK (k : K) : String := hexNat k.lane.toNat

def hexBytes (b : Bytes) : String :=
  String.join (b.map fun x ↦ let s := hexNat x.toNat; if s.length < 2 then "0" ++ s else s)

/-- A 32-byte word without its leading zeros (`word_hex`). -/
def wordHex (b : Bytes) : String :=
  let t := String.ofList ((hexBytes b).toList.dropWhile (· == '0'))
  if t.isEmpty then "0" else t

def formulaText : Layout.Formula → String
  | .forward => "F"
  | .expr p =>
    let lin := String.join (p.linear.map fun (c, k) ↦ s!" {c}:{hexK k}")
    let quad := String.join (p.quadratic.map fun (a, b, k) ↦ s!" {a}:{b}:{hexK k}")
    let c := if p.constant = 0 then "" else s!" C{hexK p.constant}"
    s!"E {p.linear.length}{lin} {p.quadratic.length}{quad}{c}"
  | .port limbs => s!"P {limbs.length}{String.join (limbs.map (s!" {·}"))}"

def sourceText : Source → String
  | .statement => "S"
  | .root i => s!"R {i}"
  | .element i => s!"E {i}"
  | .zero => "Z"
  | .pad => "P"
  | .claimHash i => s!"H {i}"

def callWordText : CallWord → String
  | .const b => s!" C{wordHex b}"
  | .root i => s!" R{i}"
  | .rootTail i => s!" T{i}"
  | .element i => s!" E{i}"
  | .pair e c => s!" Q{e}:{c}"

/-- `σ`'s FNV-1a-style hash, as the Rust prints it. -/
def fnv (sigma : Array Nat) : UInt64 :=
  sigma.foldl (fun h s ↦ (h ^^^ s.toUInt64) * 0x00000100000001b3) 0xcbf29ce484222325

/-- The circuit's text (`circuit_text`). -/
def circuitText (c : Layout.Circuit) : List String :=
  let list := fun (l : List Nat) ↦ String.join (l.map (s!" {·}"))
  ["circuit", s!"log_n {c.logN} log_width {c.logWidth}", s!"regions {c.regions.length}"] ++
    c.regions.flatMap (fun r ↦ s!"region {r.name}" :: r.roles.map (" " ++ formulaText ·)) ++
    [s!"blocks {c.blocks.length}"] ++ c.blocks.map (fun b ↦ s!"block {b.row} {b.logRows} {b.region}") ++
    [s!"ports {c.ports.length}"] ++ c.ports.map (fun p ↦ s!"port {p.position} {sourceText p.source}") ++
    [s!"calls {c.calls.length}"] ++ c.calls.map (fun w ↦ s!"call {w.length}{String.join (w.map callWordText)}") ++
    [s!"hashed {c.hashed.length}{list c.hashed}", s!"kappa {c.kappa.length}"] ++
      c.kappa.map (fun (i, k) ↦ s!"k {i} {hexK k}") ++
    [s!"sigma {c.sigma.size} {hexNat (fnv c.sigma).toNat}", s!"sigma_keccak {hexBytes (sigmaHashOf c.sigma)}",
      s!"digest {hexBytes (adapt c).digest}", "end"]

/-! ## Parsing -/

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

def parseHex (s : String) : Nat := s.foldl (fun n c ↦ 16 * n + hexDigit c) 0

def hexToBytes (s : String) : Bytes :=
  (List.range (s.length / 2)).map fun i ↦ (parseHex (String.ofList ((s.toList.drop (2 * i)).take 2))).toUInt8

def words (l : String) : List String := (l.splitOn " ").filter (· ≠ "")

def nat (s : String) : Nat := s.toNat!

def parseNode (l : String) : Node :=
  match words l with
  | ["C", a, b, c] => .const (nat a).toUInt64 (nat b).toUInt64 (nat c).toUInt64
  | ["S", k] => .statement (nat k)
  | ["I", o, n] => .input (nat o) (nat n)
  | ["A", a, b] => .add (nat a) (nat b)
  | ["M", a, b] => .mul (nat a) (nat b)
  | ["D"] => .seed
  | ["H", s, f, t] => .hash (nat s) (nat f) (nat t)
  | ["L", h] => .low (nat h)
  | ["V", h, k] => .wide (nat h) (nat k)
  | ["B", v, s, w] => .bits (nat v) (nat s) (nat w)
  | ["W", k, n] => .ringWeight (nat k) (nat n)
  | _ => .seed

def parseWord (w : String) : Compile.Word :=
  match w.front with
  | 'n' => .node (nat (dropS w 1))
  | 'c' => .const (beBytes 32 (parseHex (dropS w 1)))
  | _ => .stream (nat (dropS w 1))

/-- The recording's text (`lean_circuit_keccak.rs`'s `graph_text`). -/
def parseGraph (lines : Array String) : Pi1Record := Id.run do
  let mut r : Pi1Record := default
  let mut nodes : Array Node := #[]
  let mut kernels : Array (List Nat) := #[]
  let mut calls : Array (List Compile.Word) := #[]
  for l in lines do
    let ws := words l
    match ws with
    | "iv" :: [h] => r := { r with iv := hexToBytes h }
    | "stream_len" :: [n] => r := { r with streamLen := nat n }
    | "roots_at" :: _ :: rest => r := { r with rootsAt := rest.map nat }
    | "hashable" :: _ :: rest => r := { r with hashable := rest.map nat }
    | "zero" :: _ :: rest => r := { r with zero := rest.map nat }
    | "nonzero" :: _ :: rest => r := { r with nonzero := rest.map nat }
    | "kernel" :: _ :: rest => kernels := kernels.push (rest.map nat)
    | "call" :: _ :: rest => calls := calls.push (rest.map parseWord)
    | ["graph"] | ["end"] | "nodes" :: _ | "kernels" :: _ | "calls" :: _ => pure ()
    | _ => nodes := nodes.push (parseNode l)
  return { r with nodes, kernels, calls := calls.toList }

/-! ## Comparing -/

/-- Compare the Lean's lines with the Rust's file; print the first difference. -/
def compare (what : String) (lean : List String) (path : String) : IO Bool := do
  let rust := (← IO.FS.lines path).toList
  let ok := lean == rust
  if ok then IO.println s!"{what}: equal ({rust.length} lines)"
  else
    let k := ((lean.zip rust).findIdx? fun (a, b) ↦ a ≠ b).getD (min lean.length rust.length)
    IO.println s!"{what}: DIFFERENT at line {k + 1} (Lean {lean.length} lines, Rust {rust.length})"
    IO.println s!"  Lean: {lean.getD k "<none>"}"
    IO.println s!"  Rust: {rust.getD k "<none>"}"
  return ok

/-- The log width a circuit file names (`log_n … log_width W`). -/
def logWidthOf (path : String) : IO Nat := do
  let lines ← IO.FS.lines path
  match words (lines.getD 1 "") with
  | [_, _, _, w] => return nat w
  | _ => return 3

/-- `lean_d8_circuit.rs`'s sponge: `n` message bits (every third a fresh constant, `1` at even `i`, then a one and a
zero), `lanes` lanes read, finished; SHAKE256's, or the chain's when `chain`. -/
def spongeCircuit (logWidth n lanes : Nat) (chain : Bool) : Layout.Circuit :=
  let run : BM Finished := do
    initSponge
    let mut msg : Array Compile.Bit := #[]
    for i in [0:n] do
      msg := msg.push (← match i % 3 with
        | 0 => do pure (Compile.Bit.v (← fresh (i % 2 == 0)))
        | 1 => pure .one
        | _ => pure .zero)
    let _ ← if chain then chainLanes msg lanes else shake256Lanes msg lanes
    closeFused
    finish
  (run.run (emptySt logWidth)).1.circuit

/-- `layout::pad_counts`'s vectors: `case <n> | <count> <exprs> <forwards> <port> … | <padded> …`. -/
def padCase (l : String) : Bool :=
  match l.splitOn "|" with
  | [_, ins, outs] =>
    let xs := (words ins).map nat
    let regions := (List.range (xs.length / 4)).map fun r ↦
      let (e, f, p) := (xs.getD (4 * r + 1) 0, xs.getD (4 * r + 2) 0, xs.getD (4 * r + 3) 0)
      (⟨"", List.replicate e (.expr ⟨[], [], 0⟩) ++ List.replicate f .forward ++
        (if p == 1 then [.port [0]] else [])⟩ : Region)
    let count := (List.range (xs.length / 4)).map fun r ↦ xs.getD (4 * r) 0
    (padCounts count.toArray regions.toArray).toList == (words outs).map nat
  | _ => false

end Pi2CircuitDiff

open Pi2CircuitDiff in
def main (args : List String) : IO UInt32 := do
  match args with
  | "graph" :: g :: circuits =>
    let pi1 := parseGraph (← IO.FS.lines g)
    IO.println s!"{g}: {pi1.nodes.size} nodes, {pi1.calls.length} claims, stream {pi1.streamLen} bytes"
    Test.runCases "pi2-circuit-diff graph" circuits fun c ↦ do
      let w ← logWidthOf c
      let rows : Rows := if w == 5 then .thirtyTwo else .eight
      let start ← IO.monoMsNow
      let ok ← compare c (circuitText (compileLayout rows pi1)) c
      IO.println s!"  ({(← IO.monoMsNow) - start} ms)"
      return ok
  | "sponge" :: circuits =>
    Test.runCases "pi2-circuit-diff sponge" circuits fun c ↦ do
      let file := (c.splitOn "/").getLast!
      let name : String := String.ofList (file.toList.take (file.length - ".circuit".length))
      match name.splitOn "_" with
      | [kind, w, n, lanes] =>
        compare c (circuitText (spongeCircuit (Nat.log2 w.toNat!) n.toNat! lanes.toNat! (kind == "chain"))) c
      | _ => return false
  | ["pad", p] =>
    let lines ← IO.FS.lines p
    let bad := lines.toList.filter (! padCase ·)
    for l in bad.take 3 do IO.println s!"  {l}"
    Test.verdict "pi2-circuit-diff pad" [("cases", lines.size)] bad.length
  | ["deployed"] =>
    Test.runCases "pi2-circuit-diff deployed" (Spec.Recursion.deploymentsAgree ()) fun (what, agrees) ↦ do
      IO.println s!"{what}: {if agrees then "equal" else "DIFFERENT"}"
      return agrees
  | _ =>
    IO.println "usage: pi2-circuit-diff graph G C… | sponge C… | pad P | deployed"
    return 2
