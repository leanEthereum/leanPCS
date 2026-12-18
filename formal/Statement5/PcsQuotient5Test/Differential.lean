-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- The parser is `formal/Statement/PcsQuotientTest/Differential.lean`'s.
import PcsQuotient5.Prover
import PcsQuotient5.Random

/-!
# v5z's differential test

`lake exe membership-v5z-differential VECTORS`: the Lean transcription of v5z (`PcsQuotient5`) on the vectors
`crates/membership/quotient/examples/v5z_statement_vectors.rs` writes, each with the Rust's outcome, and a count of
the agreements. Exit code `1` on any disagreement or unreadable line. With `--skip-q`, the `Q` lines (the Lean
prover, the slowest) are skipped; with `--only KINDS` (e.g. `--only RK`), only those kinds are run.

* `R` lines: the reduction alone (`reduce5`): the Rust's two commitments and three claims are the Lean's, or both
  reject.
* `P` lines: a whole proof, its three openings in their raw form (`verify5`): both accept, or both reject.
* `I` lines: a circuit's size, inputs and v5z index commitment (`indexCommitmentWith5`), which the Lean builder and
  commitment reproduce.
* `K` lines: the pole condition's peeling (`peel`), `seeded`, `doublePoles` on the padded and the plain wiring.
* `Q` lines: the honest prover's inputs, seed and key, its stream and its three openings in raw form: the Lean KDF
  gives the key (`kdfKey`), the Lean prover (`proveWith5`, its randomness `RunCoins.ofKey`) the Rust's stream, and the
  Lean verifier accepts its proof (counted as `Q`); and each of the Lean prover's three openings (`proveClaimWith`:
  witness, wiring, copy) is the Rust's (`v5z::verifier::open`), scalar for scalar, row word for row word and digest
  for digest (counted as `Q opening`, three a line; on a difference, the first is printed).
  The nonces of the proofs of work agree by their rule, the smallest that passes (`grind_pow`, leanVM's
  `fiat_shamir`); the Lean prover tries the first `2^25` (`fuel`) and fails past them, where the Rust searches on: a
  grind of WHIR's `17` bits finds none below `2^25` with probability `(1 − 2^-17)^(2^25) < e^-256 < 2^-369`, and a
  Lean failure would show here as a disagreement.
* `C` lines: ChaCha12 words (`randomFill`).
-/

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile PcsQuotient PcsQuotient5

namespace PcsQuotient5Test

/-- The first index where two lists of the same length differ. -/
def firstDiff {α : Type} [DecidableEq α] (xs ys : List α) : Option ℕ :=
  ((xs.zip ys).zipIdx.find? fun ((a, b), _) ↦ !decide (a = b)).map (·.2)

/-- The first place two openings in raw form differ, or `none` if they are equal: their scalars, then their
paths (a path's leaf words, then its siblings). -/
def openingDiff (lean rust : Compile.Proof) : Option String :=
  if lean.stream.length ≠ rust.stream.length then
    some s!"{lean.stream.length} scalars against the Rust's {rust.stream.length}"
  else if let some i := firstDiff lean.stream rust.stream then some s!"scalar {i}"
  else if lean.openings.length ≠ rust.openings.length then
    some s!"{lean.openings.length} paths against the Rust's {rust.openings.length}"
  else
    let pathDiff := (lean.openings.zip rust.openings).zipIdx.findSome? fun ((a, b), i) ↦
      if a.leaf.length ≠ b.leaf.length then some s!"path {i}: {a.leaf.length} leaf words against {b.leaf.length}"
      else if let some j := firstDiff a.leaf b.leaf then some s!"path {i}: leaf word {j}"
      else if a.path.length ≠ b.path.length then some s!"path {i}: {a.path.length} siblings against {b.path.length}"
      else if let some j := firstDiff a.path b.path then some s!"path {i}: sibling {j}"
      else none
    pathDiff

/-- A parser of a line's tokens. -/
abbrev Parse := StateT (List String) (Except String)

def token : Parse String := do
  match ← get with
  | [] => throw "the line ended early"
  | t :: ts => set ts; pure t

def hexDigit (c : Char) : Option ℕ :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def hexNat (s : String) : Except String ℕ :=
  s.toList.foldlM (fun acc c ↦ match hexDigit c with
    | some d => pure (16 * acc + d)
    | none => throw s!"not hex: {s}") 0

def nat : Parse ℕ := do
  let t ← token
  match t.toNat? with
  | some n => pure n
  | none => throw s!"not a number: {t}"

def kWord : Parse K := do
  pure (K.ofLane (UInt64.ofNat (← hexNat (← token))))

def eElem : Parse E := do
  match (← token).splitOn ":" with
  | [a, b, c] =>
    let limb (s : String) : Except String K := (fun n ↦ K.ofLane (UInt64.ofNat n)) <$> hexNat s
    pure (E.ofLimbs (← limb a) (← limb b) (← limb c))
  | _ => throw "not an element of E"

def bytes32 : Parse (Vector UInt8 32) := do
  let t ← token
  if t.length ≠ 64 then throw s!"not 32 bytes: {t}"
  let bytes ← (List.range 32).mapM fun i ↦ hexNat ((t.drop (2 * i)).take 2).toString
  pure (Vector.ofFn fun i : Fin 32 ↦ UInt8.ofNat (bytes.getD i.val 0))

/-- A hash's bytes as a digest: four little-endian words. -/
def digest : Parse Digest := do
  let b ← bytes32
  pure (Vector.ofFn fun i : Fin 4 ↦ (List.range 8).foldl
    (fun acc k ↦ acc ||| ((b.toList.getD (8 * i.val + k) 0).toUInt64 <<< (8 * k).toUInt64)) 0)

def many {α : Type} (p : Parse α) : Parse (List α) := do
  let n ← nat
  (List.range n).mapM fun _ ↦ p

def claim : Parse Claim := do
  let point ← many eElem
  let value ← eElem
  pure ⟨point, value⟩

def openingProof : Parse Compile.Proof := do
  let stream ← many eElem
  let openings ← many do
    let leaf ← many kWord
    let path ← many digest
    pure (⟨leaf, path⟩ : Compile.Opening)
  pure ⟨stream, openings⟩

def commitment : Parse Commitment := do
  let root ← digest
  let ood ← eElem
  pure ⟨root, ood⟩

/-- The common head of a line: the size, the index commitment, the statement, the stream. -/
def lineHead : Parse (ℕ × Commitment × Statement × List E) := do
  let logRows ← nat
  let index ← commitment
  let y ← bytes32
  let root ← bytes32
  let stream ← many eElem
  pure (logRows, index, ⟨y, root⟩, stream)

/-- `small13` (`v5z_statement_vectors.rs`): `256` inputs, XORs and χs folding them, the inputs as both public
values; `2^13` rows. -/
def smallBuilder : BuildM (List Src × List Src) := do
  let x ← (List.range 256).mapM fun _ ↦ Build.input
  let mut acc := x.getD 0 .zero
  for i in [1:256] do
    acc ← if i % 3 = 0 then Build.chi acc (x.getD i .zero) (x.getD (i * 7 % 256) .zero)
      else Build.xor acc (x.getD i .zero)
  let _ ← Build.not acc
  return (x, x)

/-- `toy`: one Keccak-256 of `x ‖ x`; `2^17` rows. -/
def toyBuilder : BuildM (List Src × List Src) := do
  let x ← (List.range 256).mapM fun _ ↦ Build.input
  let digest ← Build.keccak256Block (x ++ x)
  return (x, digest)

/-- The circuits the vectors name. -/
def circuitNamed : String → Option Circuit
  | "small13" => let ((y, r), b) := smallBuilder.run Builder.new; some (finish 13 (publicWordWires y r) b)
  | "toy" => let ((y, r), b) := toyBuilder.run Builder.new; some (finish 17 (publicWordWires y r) b)
  | "membership" => some (membership 22)
  | _ => none

/-- The 32 bytes of `x` read from input bits, bit `8j + k` bit `k` of byte `j`. -/
def bytesOfBits (bits : List Bool) : Vector UInt8 32 :=
  Vector.ofFn fun j ↦ (List.range 8).foldl
    (fun acc k ↦ if bits.getD (8 * j.val + k) false then acc ||| (1 <<< k.toUInt8) else acc) 0

/-- The statement of a `Q` line's circuit and inputs, as the vectors make it. -/
def statementOf (name : String) (bits : List Bool) : Statement :=
  if name = "membership" then (secretOfInputs bits).statement
  else
    let x := bytesOfBits bits
    if name = "toy" then ⟨x, pair x x⟩ else ⟨x, x⟩

def keccak : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState :=
  fun s ↦ pure (LeanVM.Semantics.keccakF1600 s)

/-- Check one line: its checks, each a kind, whether Lean and Rust agree, and where they differ if known. -/
def checkLine (line : String) : Except String (List (String × Bool × String)) := do
  let tokens := (line.splitOn " ").filter (· ≠ "")
  let (kind, rest) := match tokens with
    | k :: r => (k, r)
    | [] => ("", [])
  match kind with
  | "R" =>
    let ((logRows, index, stmt, stream), rest) ← lineHead.run rest
    let lean := (ofStream5 stream).bind (reduce5 logRows index stmt)
    let (rust, _) ← (do
        match ← token with
        | "REJECT" => pure none
        | "ACCEPT" =>
          let w ← commitment
          let t ← commitment
          let c1 ← claim
          let c2 ← claim
          let c3 ← claim
          pure (some ((⟨w, t⟩ : Commitments), (⟨c1, c2, c3⟩ : Claims)))
        | t => throw s!"unknown verdict {t}" : Parse _).run rest
    let agree := match lean, rust with
      | none, none => true
      | some r, some (cs, c) => decide (r.commitments = cs) && decide (r.claims = c)
      | _, _ => false
    pure [("R", agree, "")]
  | "P" =>
    let ((logRows, index, stmt, stream), rest) ← lineHead.run rest
    let ((os, verdict), _) ← (do
        let os ← (List.range 3).mapM fun _ ↦ openingProof
        let v ← token
        pure (os, v) : Parse _).run rest
    let lean := match ofStream5 stream, os with
      | some p, [oW, oσ, oT] => verify5 logRows index stmt ⟨p, ⟨oW, oσ, oT⟩⟩
      | _, _ => false
    pure [("P", lean == (verdict == "ACCEPT"), "")]
  | "I" =>
    let ((name, logRows, used, inputs, index), _) ← (do
        let name ← token
        let logRows ← nat
        let used ← nat
        let inputs ← nat
        let index ← commitment
        pure (name, logRows, used, inputs, index) : Parse _).run rest
    match circuitNamed name with
    | none => throw s!"unknown circuit {name}"
    | some c =>
      let hc := HalfCircuit.of c
      let lean := Id.run (hc.indexCommitmentWith5 (m := Id) keccak)
      pure [("I", c.logRows == logRows && c.usedRows == used && c.inputs.size == inputs &&
        decide (lean = index), "")]
  | "K" =>
    let ((name, variant, counts), _) ← (do
        let name ← token
        let variant ← token
        let counts ← (List.range 5).mapM fun _ ↦ nat
        pure (name, variant, counts) : Parse _).run rest
    match circuitNamed name with
    | none => throw s!"unknown circuit {name}"
    | some c =>
      let sigma := if variant = "padded" then paddedSigma c else c.sigma
      let p := peel sigma
      pure [("K", [p.terms, p.resolved, p.atDoublePoles, seeded sigma, doublePoles sigma] == counts, "")]
  | "C" =>
    let ((key, stream, words), _) ← (do
        let key ← bytes32
        let stream ← hexNat (← token)
        let words ← many kWord
        pure (key, stream, words) : Parse _).run rest
    pure [("C", (randomFill key.toList (UInt64.ofNat stream) words.length).toList == words, "")]
  | "Q" =>
    let ((name, bits, seed, key, stream, rustOpenings), _) ← (do
        let name ← token
        let count ← nat
        let bytes ← (List.range ((count + 7) / 8)).mapM fun _ ↦ do pure (← hexNat (← token))
        let bits := (List.range count).map fun i ↦ (bytes.getD (i / 8) 0).testBit (i % 8)
        let seed ← bytes32
        let key ← bytes32
        let stream ← many eElem
        let os ← (List.range 3).mapM fun _ ↦ openingProof
        pure (name, bits, seed, key, stream, os) : Parse _).run rest
    match circuitNamed name with
    | none => throw s!"unknown circuit {name}"
    | some c =>
      let hc := HalfCircuit.of c
      let stmt := statementOf name bits
      let cells := c.cells bits
      let index := Id.run (hc.indexCommitmentWith5 (m := Id) keccak)
      let kdf := kdfKey seed.toList (label5 index stmt) cells
      let coins := RunCoins.ofKey key.toList hc.cellVars hc.padRows
      match Id.run (proveWith5 (m := Id) keccak (2 ^ 25) hc stmt cells coins) with
      | none => pure [("Q", false, "the Lean prover failed")]
      | some proof =>
        let names := ["witness", "wiring", "copy"]
        let leanOpenings := [proof.openings.witness, proof.openings.wiring, proof.openings.copy]
        let openingChecks := ((names.zip leanOpenings).zip rustOpenings).map fun ((n, l), r) ↦
          match openingDiff l r with
          | none => ("Q opening", true, "")
          | some d => ("Q opening", false, s!"the {n} opening differs: {d}")
        pure (("Q", kdf == key.toList && decide (stream5 proof.reduction = stream) &&
          verify5 c.logRows index stmt proof, "") :: openingChecks)
  | k => throw s!"unknown line kind {k}"

end PcsQuotient5Test

open PcsQuotient5Test in
def main (args : List String) : IO UInt32 := do
  let path := (args.filter (!·.startsWith "--")).headD "vectors.txt"
  let only : Option String := match args.dropWhile (· ≠ "--only") with
    | _ :: kinds :: _ => some kinds
    | _ => none
  let skipQ := args.contains "--skip-q"
  let lines := ((← IO.FS.readFile path).splitOn "\n").filter (· ≠ "")
  let mut agreed : Std.HashMap String ℕ := {}
  let mut failures : ℕ := 0
  let mut checked : ℕ := 0
  for (line, n) in lines.zipIdx do
    let kind := (line.take 1).toString
    if skipQ && kind = "Q" then continue
    if let some ks := only then
      if !ks.contains (kind.get 0) then continue
    checked := checked + 1
    match checkLine line with
    | .ok checks =>
      for (kind, ok, note) in checks do
        if ok then agreed := agreed.insert kind (agreed.getD kind 0 + 1)
        else
          failures := failures + 1
          IO.println s!"line {n + 1} ({kind}): Lean and Rust disagree{if note = "" then "" else s!": {note}"}"
    | .error e =>
      failures := failures + 1
      IO.println s!"line {n + 1}: unreadable: {e}"
    (← IO.getStdout).flush
  for (kind, count) in agreed.toList do
    IO.println s!"{kind}: {count} vectors, Lean and Rust agree"
  IO.println s!"{checked} vectors checked, {failures} disagreements"
  return if failures = 0 then 0 else 1
