module

public import Spec.Membership.Prover
public import Test.Fast.Membership
public import Spec.Membership.Contract
public import Spec.Membership.Data.Circuit
public import Spec.Membership.Data.Layout
public import Std.Data.HashMap
public import Test.Hex

/-!
# The differential test of the membership specification against the Rust

`lake exe membership-differential VECTORS [--prover] [--index] [--evm FILE]` reads the vectors
`crates/membership/quotient/examples/v5z_statement_vectors.rs` writes (`cargo run --release -p quotient --example
v5z_statement_vectors -- VECTORS [--index] [--full]`) and checks the Lean's `Spec.Membership` against each line:

* `R`: `verify` (the reduction to the commitments and three claims), or its rejection;
* `F`: `verifyFrameAt` (the PIOP contract's function: the statement, or revert);
* `P`: the verifier and leanPCS's verifier (`Spec.LeanPcs.verifyBytesWith`) on whole proofs, honest and tampered;
* `I`: the circuits `small14`, `toy` (`--index`: `membership` too), their size, and `indexCommitment`;
* `K`: `peel`'s counts on the padded and plain wirings (`membership` with `--index`);
* `C`: `Chacha.words`;
* with `--evm FILE` (`crates/membership/evm/src/lean_evm.rs`'s `LEAN_EVM_GRAPH` file: calldata and what the
  deployed bytecode returns on revm, at the deployed index commitment): `verifyFrame` and `contract` (`Evm.run` of
  `Data.graph`) return exactly what the bytecode returns, or revert where it reverts;
* `Q`: the KDF's key of the honest prover (`Chacha.kdf`, `cellsDigest`, `label`), and with `--prover` its whole
  proof: the transcript and the three openings, byte for byte (with `--full` vectors, on the deployed circuit too, its
  statement the witness's, `witnessOfInputs`).

It prints the counts of each kind and fails if any line disagrees.
-/

open Spec Spec.Membership Spec.Field Spec.Keccak Spec.LeanIsa

namespace MembershipDifferential

/-- A hexadecimal number. -/
def hexNat (s : String) : Nat := s.foldl (fun acc c ↦ 16 * acc + Test.hexDigit c) 0

/-- Hex bytes. -/
def hexBytes (s : String) : Bytes := Test.unhex s

/-- An element `c0:c1:c2` in hex. -/
def hexE (s : String) : E :=
  match s.splitOn ":" with
  | [a, b, c] => E.ofLimbs (K.ofLane (hexNat a).toUInt64) (K.ofLane (hexNat b).toUInt64) (K.ofLane (hexNat c).toUInt64)
  | _ => 0

/-- Keccak-f[1600] as a permutation in `Id`. -/
def perm (s : KeccakState) : Id KeccakState := pure (keccakF1600 s)

/-! ## The vectors' small circuits -/

/-- `small14`: 320 inputs `x`, XORs and χ's, `y` the first `24` bytes of `x`, `root = x`, `2^14` rows. -/
def small14 : Circuit :=
  let build : BuildM (List Src) := do
    let x ← (List.range 320).mapM fun _ ↦ Build.input
    let mut acc := x.getD 0 .zero
    for i in [1:320] do
      let bit := x.getD i .zero
      acc ← if i % 3 = 0 then Build.chi acc bit (x.getD ((i * 7) % 320) .zero) else Build.xor acc bit
    let _ ← Build.not acc
    return x
  let r := (build.run Builder.new).run
  finish 14 (publicWordWires r.1 r.1) r.2

/-- `toy`: one node of the tree, `root = h40("membership-node", x ‖ x)` (`x` 40 bytes), `y` the first `24` bytes of
`x`, `2^17` rows. -/
def toy : Circuit :=
  let build : BuildM (List Src × List Src) := do
    let x ← (List.range 320).mapM fun _ ↦ Build.input
    let digest ← Build.shake320 (tagBlock nodeTag ++ x ++ x)
    return (x, digest)
  let r := (build.run Builder.new).run
  finish 17 (publicWordWires r.1.1 r.1.2) r.2

/-- A circuit by name. -/
def circuitNamed : String → Option Circuit
  | "small14" => some small14
  | "toy" => some toy
  | "membership" => some (membership logRows)
  | _ => none

/-- `n` bytes from their bits, a byte's low bit first (`bitsOfBytes` inverted). -/
def bytesOfBits (n : Nat) (bits : List Bool) : Bytes :=
  (List.range n).map fun j ↦ (List.range 8).foldl
    (fun acc k ↦ if bits.getD (8 * j + k) false then acc ||| ((1 : UInt8) <<< k.toUInt8) else acc) (0 : UInt8)

/-- The witness whose free inputs are `inputs` (`membershipInputs` inverted): `x`'s 256 bits, then each level's
sibling's 320 bits and its direction. -/
def witnessOfInputs (inputs : List Bool) : Witness :=
  let level (i : Nat) := inputs.drop (256 + 321 * i)
  ⟨bytesOfBits 32 inputs, (List.range depth).map fun i ↦ bytesOfBits 40 (level i),
    (List.range depth).foldl (fun acc i ↦ if (level i).getD 320 false then acc ||| (1 <<< i) else acc) 0⟩

/-- The statement of an honest `Q` case, `x` the first 40 bytes of the inputs: `small14`'s `y` the first 24 bytes of
`x` and `root = x`, `toy`'s `y` likewise and `root = h40("membership-node", x ‖ x)`, `membership`'s the statement of
the witness its inputs spell (`secret.statement()`, an empty `piop_key`). -/
def statementNamed (name : String) (inputs : List Bool) (x : Bytes) : Statement :=
  if name = "toy" then ⟨x.take 24, pair x x, List.replicate 32 0⟩
  else if name = "membership" then (witnessOfInputs inputs).statementFor (List.replicate 32 0)
  else ⟨x.take 24, x, List.replicate 32 0⟩

/-! ## The lines -/

/-- A claim's tokens: `n p_1 .. p_n value`, from position `at`. -/
def readClaim (t : Array String) (at_ : Nat) : Claim × Nat :=
  let n := (t.getD at_ "0").toNat!
  (⟨(List.range n).map fun i ↦ hexE (t.getD (at_ + 1 + i) ""), hexE (t.getD (at_ + 1 + n) "")⟩, at_ + n + 2)

/-- The head of `R`, `P`: `log_rows index_root index_ood y root LEN stream`, and where the rest starts. -/
def readHead (t : Array String) : Nat × Spec.LeanPcs.Commitment × Statement × List E × Nat :=
  let logRows := (t.getD 1 "0").toNat!
  let index : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes (hexBytes (t.getD 2 "")), hexE (t.getD 3 "")⟩
  let st : Statement := ⟨hexBytes (t.getD 4 ""), hexBytes (t.getD 5 ""), List.replicate 32 0⟩
  let len := (t.getD 6 "0").toNat!
  (logRows, index, st, (List.range len).map fun i ↦ hexE (t.getD (7 + i) ""), 7 + len)

/-- An `R` line. -/
def checkR (t : Array String) : Bool :=
  let (logRows, index, st, stream, at_) := readHead t
  match verify index st stream logRows, t.getD at_ "" with
  | none, "REJECT" => true
  | some (cs, claims), "ACCEPT" =>
    let commitmentOk (k : Nat) (c : Spec.LeanPcs.Commitment) : Bool :=
      Spec.LeanPcs.digestBytes c.root == hexBytes (t.getD (at_ + 1 + 2 * k) "") &&
          c.oodValue == hexE (t.getD (at_ + 2 + 2 * k) "")
    let (w, next) := readClaim t (at_ + 5)
    let (wi, next) := readClaim t next
    let (cp, _) := readClaim t next
    commitmentOk 0 cs.witness && commitmentOk 1 cs.table && claims.witness == w && claims.wiring == wi &&
      claims.copy == cp
  | _, _ => false

/-- An `F` line. -/
def checkF (t : Array String) : Bool :=
  let logRows := (t.getD 1 "0").toNat!
  let index : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes (hexBytes (t.getD 2 "")), hexE (t.getD 3 "")⟩
  match (Id.run (verifyFrameAt perm index logRows (hexBytes (t.getD 4 "")))).map Frame.pcsStatement, t.getD 5 "" with
  | none, "REJECT" => true
  | some statement, "ACCEPT" => statement == hexBytes (t.getD 6 "")
  | _, _ => false

/-- A `P` line: the reduction, then each opening by leanPCS's verifier. -/
def checkP (t : Array String) : Bool :=
  let (logRows, index, st, stream, at_) := readHead t
  let openings := (List.range 3).map fun k ↦ hexBytes (t.getD (at_ + 2 * k + 1) "")
  let accepts := match verify index st stream logRows with
    | none => false
    | some (cs, claims) =>
      ((claims.pcsClaims index cs).zip openings).all fun (claim, opening) ↦
        Id.run (Spec.LeanPcs.verifyBytesWith perm Frame.logInvRate claim opening)
  t.getD (at_ + 6) "" == (if accepts then "ACCEPT" else "REJECT")

/-- An `I` line. -/
def checkI (t : Array String) (index : Bool) : Option Bool := do
  let name := t.getD 1 ""
  if name == "membership" && !index then none
  let c ← circuitNamed name
  let com := indexCommitment (Index.of c)
  return c.logRows == (t.getD 2 "").toNat! && c.usedRows == (t.getD 3 "").toNat! &&
    c.inputs.size == (t.getD 4 "").toNat! && Spec.LeanPcs.digestBytes com.root == hexBytes (t.getD 5 "") &&
    com.oodValue == hexE (t.getD 6 "")

/-- A `K` line. -/
def checkK (t : Array String) (index : Bool) : Option Bool := do
  let name := t.getD 1 ""
  if name == "membership" && !index then none
  let c ← circuitNamed name
  let p := peel (if t.getD 2 "" = "padded" then paddedSigma c else c.sigma)
  return p.terms == (t.getD 3 "").toNat! && p.resolved == (t.getD 4 "").toNat! &&
    p.atDoublePoles == (t.getD 5 "").toNat!

/-- A `C` line. -/
def checkC (t : Array String) : Bool :=
  let count := (t.getD 3 "0").toNat!
  Chacha.words (hexBytes (t.getD 1 "")) (hexNat (t.getD 2 "")).toUInt64 count ==
    (List.range count).map fun i ↦ K.ofLane (hexNat (t.getD (4 + i) "")).toUInt64

/-- `Chacha.words` computed block by block (the same words; `Chacha.words` is the specification's list form). -/
def drawFast (key : Bytes) (stream : UInt64) (count : Nat) : List K := Id.run do
  let mut out : Array K := Array.mkEmpty count
  for c in [0:(count + 7) / 8] do
    let block := (Chacha.block key stream c.toUInt64).toArray
    for i in [0:8] do
      if out.size < count then
        out := out.push (K.ofLane ((List.range 8).foldl
          (fun acc k ↦ acc ||| ((block.getD (8 * i + k) 0).toUInt64 <<< (8 * k).toUInt64)) 0))
  return out.toList

/-- A `Q` line: the key, and with `prover` the whole proof. -/
def checkQ (t : Array String) (prover : Bool) : Option Bool := do
  let name := t.getD 1 ""
  let c ← circuitNamed name
  if name == "membership" && !prover then none
  let nInputs := (t.getD 2 "0").toNat!
  let nBytes := (nInputs + 7) / 8
  let inputBytes := (List.range nBytes).map fun i ↦ hexBytes (t.getD (3 + i) "") |>.headD 0
  let inputs := (List.range nInputs).map fun i ↦ (inputBytes.getD (i / 8) 0 >>> (i % 8).toUInt8) &&& 1 == 1
  let at_ := 3 + nBytes
  let seed := hexBytes (t.getD at_ "")
  let key := hexBytes (t.getD (at_ + 1) "")
  let st := statementNamed name inputs (inputBytes.take 40)
  let index := Index.of c
  let cells := c.cellsOf inputs
  let keyOk := Chacha.kdf seed (label (indexCommitment index) st) (cellsDigest cells) == key
  if !prover then return keyOk
  let len := (t.getD (at_ + 2) "0").toNat!
  let stream := (List.range len).map fun i ↦ hexE (t.getD (at_ + 3 + i) "")
  let openingsAt := at_ + 3 + len
  let openings := (List.range 3).map fun k ↦ hexBytes (t.getD (openingsAt + 2 * k + 1) "")
  let transcript := (halvesRoot (stream.getD 0 0, stream.getD 1 0)).getD [] ++
    (halvesRoot (stream.getD 3 0, stream.getD 4 0)).getD [] ++
    ([2, 5, 6, 7, 8, 9, 10].map (stream.getD · 0)).flatMap elementBytes
  let proof := Id.run (proveCellsWith perm (fun stream count ↦ pure (drawFast key stream count)) index st cells)
  return keyOk && match proof with
    | none => false
    | some p => p.transcript == transcript && p.openings.map (·.2) == openings

/-- The verdict on one line (`none`: not checked). -/
def check (prover index : Bool) (line : String) : Option Bool :=
  let t := (line.splitOn " ").toArray
  match t.getD 0 "" with
  | "R" => some (checkR t)
  | "F" => some (checkF t)
  | "P" => some (checkP t)
  | "I" => checkI t index
  | "K" => checkK t index
  | "C" => some (checkC t)
  | "Q" => checkQ t prover
  | _ => none

end MembershipDifferential

open MembershipDifferential in
public def main (args : List String) : IO UInt32 := do
  let some path := args.head? | do
    IO.eprintln "usage: membership-differential VECTORS [--prover] [--index] [--evm FILE]"
    return 2
  let prover := args.contains "--prover"
  let index := args.contains "--index"
  let lines := (← IO.FS.lines path).filter (· ≠ "")
  -- The lines are independent: one task each.
  let tasks := lines.map fun line ↦ (line, Task.spawn fun _ ↦ check prover index line)
  let mut passed : Std.HashMap String Nat := {}
  let mut failed : Std.HashMap String Nat := {}
  for (line, task) in tasks do
    let kind := (line.splitOn " ").headD ""
    match task.get with
    | some true => passed := passed.insert kind (passed.getD kind 0 + 1)
    | some false =>
      failed := failed.insert kind (failed.getD kind 0 + 1)
      IO.eprintln s!"FAIL {String.ofList (line.toList.take 160)}"
    | none => pure ()
  -- The deployed contract's cases: what the bytecode returns, the specification's verifier and graph.
  match args.dropWhile (· ≠ "--evm") with
  | _ :: file :: _ =>
    let evmLines := (← IO.FS.lines file).toList
    let cases := (evmLines.dropWhile fun l ↦ !l.startsWith "cases ").drop 1
    for c in cases do
      let kind := "E"
      let ok := match c.splitOn " " with
        | [calldata, output] =>
          let expected := if output = "-" then none else some (hexBytes output)
          verifyFrame (hexBytes calldata) == expected && contract (hexBytes calldata) == expected
        | _ => false
      if ok then passed := passed.insert kind (passed.getD kind 0 + 1)
      else
        failed := failed.insert kind (failed.getD kind 0 + 1)
        IO.eprintln s!"FAIL E {String.ofList (c.toList.take 160)}"
  | _ => pure ()
  for kind in ["R", "F", "P", "I", "K", "C", "Q", "E"] do
    IO.println s!"{kind}: {passed.getD kind 0} agree, {failed.getD kind 0} disagree"
  -- Every kind the arguments ask for has at least one case: an empty or cut file fails.
  let required := ["R", "F", "P", "I", "C", "Q"] ++ (if index then ["K"] else []) ++
    (if args.contains "--evm" then ["E"] else [])
  let missing := required.filter fun kind ↦ passed.getD kind 0 + failed.getD kind 0 = 0
  if !missing.isEmpty then
    IO.println s!"FAIL no case of {missing}"
    return 1
  return if failed.isEmpty then 0 else 1
