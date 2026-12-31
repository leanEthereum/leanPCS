module

public import Spec.Mldsa.Fips204
public import Fast.Keccak
public import Test.Hex
public import Test.Common
import Fast.Copy

/-!
# The differential test of ML-DSA-87's verification (FIPS 204) against the Rust

`lake exe mldsa-fips204-diff [DATA] [OPENSSL]` reads OpenSSL 3.6.2's key, message and signatures (`OPENSSL`, by
default `../../../crates/mldsa/circuit/tests/vectors/openssl_mldsa87.txt`) and the values the Rust computes on them
(`DATA`, by default `Test/Data/mldsa_fips204.txt`, written by `crates/mldsa/circuit/tests/lean_fips204_vectors.rs`),
and checks `Spec.Mldsa.Fips204` against them:

* `key`: pkDecode's `t1`, ExpandA's `Â`, `t̂ = NTT(t1 · 2^d)`, `tr` and `μ` (empty context);
* `sig`: sigDecode of OpenSSL's two signatures (`c̃`, `z`, the hint);
* `trace`: Verify_internal's trace on them (`c`, `w'_approx`, `w'1`, `c̃'` the signature's `c̃`, w1Encode), and both
  accepted (`verifyMu`, `verifyMuTrace`, `verify`);
* `verify`: `verify` on bytes = the Rust's verdict: OpenSSL's signatures, another message, a context, a flipped
  key, a flipped byte of `c̃`, of `z`, of the hint's indices and counts, a cut or extended signature, an unsorted
  hint, `z` at the norm's bound; and a context of 256 bytes rejected (the Rust asserts it away);
* `sigenc`: sigEncode (Lean only, the Rust has none) inverts sigDecode on OpenSSL's signatures and on every `verify`
  line's signature of `sigBytes` bytes that sigDecode decodes (sigDecode is one to one there);
* `vmu`: `verifyMu` = the Rust's `verify_mu` on decoded signatures: another `μ`, a hint of more than `ω` ones, `z` at
  `γ1`, a flipped `c̃`;
* `shake`, `ntt`, `ball`, `decompose`, `w1enc`: SHAKE128 and SHAKE256 (across block boundaries), the NTT and its
  inverse, SampleInBall, Decompose and UseHint, w1Encode, on pseudo-random inputs.

It prints the counts of each kind and fails if any disagrees or if a kind has no case.

`Spec.Mldsa.Fips204`'s definitions that reach Keccak-f[1600] (its SHAKE128 and SHAKE256) are copied here, after
`Fast/Keccak.lean`, so that the runner computes them with the proved fast permutation (`Fast/Copy.lean`).
-/

@[expose] public section

fast_copy_modules_complete Spec.Mldsa.Fips204

end

open Spec Spec.Mldsa.Fips204

namespace Test.MldsaFips204

/-- A byte string of the vectors: hexadecimal, `-` for the empty one. -/
def bytesOf (s : String) : Bytes := if s = "-" then [] else Test.unhex s

/-- Integers separated by spaces. -/
def intsOf (tokens : List String) : List Int := tokens.filterMap String.toInt?

/-- The lines of the vectors, as their tokens, comments and empty lines left out. -/
def tokenLines (text : String) : List (List String) :=
  (text.splitOn "\n").filterMap fun line ↦
    let tokens := (line.splitOn " ").filter (· ≠ "")
    if line.startsWith "#" ∨ tokens.isEmpty then none else some tokens

/-- The tokens after the line whose first tokens are `pre`. -/
def lookup (lines : List (List String)) (pre : List String) : Option (List String) :=
  (lines.find? fun l ↦ l.take pre.length == pre).map (·.drop pre.length)

/-- The integers after the line whose first tokens are `pre` (empty if absent). -/
def intsAt (lines : List (List String)) (pre : List String) : List Int := intsOf ((lookup lines pre).getD [])

/-- The bytes after the line whose first tokens are `pre`. -/
def bytesAt (lines : List (List String)) (pre : List String) : Bytes :=
  bytesOf (((lookup lines pre).getD []).headD "")

/-- A field of OpenSSL's vectors (`name = HEX`). -/
def opensslField (text : String) (name : String) : Bytes :=
  match (text.splitOn "\n").find? (·.startsWith s!"{name} = ") with
  | some line => Test.unhex (String.ofList (line.toList.drop (name.length + 3)))
  | none => []

/-- A hint's indices of polynomial `i`. -/
def hintIndices (h : Hint) (i : Nat) : List Int :=
  ((List.range 256).filter fun j ↦ h[i]![j]!).map Int.ofNat

/-- Whether a decoded signature equals the Rust's lines under `name`. -/
def sigMatches (lines : List (List String)) (name : String) (sig : Signature) : Bool :=
  sig.ctilde == bytesAt lines ["sig_ctilde", name] &&
    (List.range 7).all (fun i ↦ sig.z[i]!.toList == intsAt lines ["sig_z", name, toString i]) &&
    (List.range 8).all fun i ↦ hintIndices sig.h i == intsAt lines ["sig_h", name, toString i]

/-- A key's or signature's bytes (`lean_fips204_vectors.rs`'s `edit`): hexadecimal, or `BASE[:EDIT,…]`, `BASE` one
of OpenSSL's (`pk`, `det`, `hedged`), each `EDIT` `^I` (byte `I`'s low bit flipped), `~I` (bytes `I` and `I + 1`
swapped), `<` (the last byte dropped) or `>` (a zero byte appended). -/
def edited (base : String → Option Bytes) (spec : String) : Bytes :=
  match spec.splitOn ":" with
  | [] => []
  | head :: rest =>
    match base head with
    | none => bytesOf head
    | some b =>
      (rest.flatMap (·.splitOn ",")).foldl (fun b e ↦
        let arg := (String.ofList (e.toList.drop 1)).toNat?.getD 0
        match e.toList.head? with
        | some '^' => b.modify arg (· ^^^ 1)
        | some '~' => (b.set arg (b.getD (arg + 1) 0)).set (arg + 1) (b.getD arg 0)
        | some '<' => b.dropLast
        | some '>' => b ++ [0]
        | _ => b) b

/-- The hint with bits set in order (polynomial by polynomial, coefficient by coefficient) until it has more than `ω`
ones (the Rust's `heavy` edit). -/
def heavy (h : Hint) : Hint :=
  ((List.range 8).foldl (fun (h, ones) i ↦ (List.range 256).foldl (fun (h, ones) j ↦
      if ones > omega ∨ h[i]![j]! = true then (h, ones) else (h.setIfInBounds i (h[i]!.setIfInBounds j true), ones + 1))
    (h, ones)) (h, hintWeight h)).1

/-- A decoded signature with an edit of `vmu` lines: `-`, `heavy`, `z:I:J:V`, `c:I:X`. -/
def editSig (sig : Signature) (spec : String) : Signature :=
  match spec.splitOn ":" with
  | ["heavy"] => { sig with h := heavy sig.h }
  | ["z", i, j, v] =>
    let (i, j) := (i.toNat?.getD 0, j.toNat?.getD 0)
    { sig with z := sig.z.setIfInBounds i (sig.z[i]!.setIfInBounds j (v.toInt?.getD 0)) }
  | ["c", i, x] =>
    let i := i.toNat?.getD 0
    { sig with ctilde := sig.ctilde.modify i (· ^^^ (x.toNat?.getD 0).toUInt8) }
  | _ => sig

/-- A polynomial of a list of 256 integers. -/
def polyOf (xs : List Int) : Poly := Vector.ofFn fun i ↦ xs.getD i 0

end Test.MldsaFips204

open Test.MldsaFips204 in
public def main (args : List String) : IO UInt32 := do
  let dataPath := args.headD "Test/Data/mldsa_fips204.txt"
  let opensslPath := (args.drop 1).headD "../../../crates/mldsa/circuit/tests/vectors/openssl_mldsa87.txt"
  let lines := tokenLines (← IO.FS.readFile dataPath)
  let openssl ← IO.FS.readFile opensslPath
  let (pkBytes, msg) := (opensslField openssl "pk", opensslField openssl "msg")
  let sigNames := [("sig_deterministic", "det"), ("sig_hedged", "hedged")]
  let mut ran : Array (String × Nat) := #[]
  let mut failed := 0
  let report (kind : String) (cases : List (String × Bool)) : IO Nat := do
    for (name, ok) in cases do
      if !ok then IO.eprintln s!"FAIL {kind} {name}"
    return (cases.filter (!·.2)).length
  -- The key.
  let pk := pkDecode pkBytes
  let some key := expandKey pk | do IO.eprintln "FAIL key: ExpandA reached its limit"; return 1
  let trBytes := tr pkBytes
  let mu0 := mu trBytes (messagePrime msg [])
  let keyCases :=
    ((List.range 8).map fun r ↦ (s!"t1 {r}", pk.t1[r]!.toList == intsAt lines ["t1", toString r])) ++
    ((List.range 8).flatMap fun r ↦ (List.range 7).map fun s ↦
      (s!"ahat {r} {s}", key.aHat[r]![s]!.toList == intsAt lines ["ahat", toString r, toString s])) ++
    ((List.range 8).map fun r ↦ (s!"that {r}", key.tHat[r]!.toList == intsAt lines ["that", toString r])) ++
    [("tr", trBytes == bytesAt lines ["tr"]), ("mu", mu0 == bytesAt lines ["mu"])]
  failed := failed + (← report "key" keyCases)
  ran := ran.push ("key", keyCases.length)
  -- OpenSSL's signatures: decoded, their traces, accepted.
  let mut sigCases : List (String × Bool) := []
  let mut traceCases : List (String × Bool) := []
  let mut decoded : List (String × Signature) := []
  for (name, _) in sigNames do
    let sigma := opensslField openssl name
    match sigDecode sigma with
    | none => sigCases := sigCases ++ [(name, false)]
    | some sig =>
      decoded := decoded ++ [(name, sig)]
      sigCases := sigCases ++ [(name, sigMatches lines name sig)]
      let ok := match trace key mu0 sig with
        | none => false
        | some t =>
          t.c.toList == intsAt lines ["trace_c", name] &&
          (List.range 8).all (fun r ↦ t.w[r]!.toList == intsAt lines ["trace_w", name, toString r]) &&
          (List.range 8).all (fun r ↦ t.w1[r]!.toList == intsAt lines ["trace_w1", name, toString r]) &&
          t.ctilde == bytesAt lines ["sig_ctilde", name] &&
          w1Encode t.w1 == bytesAt lines ["w1encode", name]
      traceCases := traceCases ++ [(s!"{name} trace", ok),
        (s!"{name} verifyMu", verifyMu key mu0 sig), (s!"{name} verifyMuTrace", (verifyMuTrace key mu0 sig).isSome),
        (s!"{name} verify", verify pkBytes msg [] sigma)]
  failed := failed + (← report "sig" sigCases) + (← report "trace" traceCases)
  ran := (ran.push ("sig", sigCases.length)).push ("trace", traceCases.length)
  -- `verify` on bytes.
  let base (s : String) : Option Bytes :=
    if s = "pk" then some pkBytes
    else (sigNames.find? (·.2 == s)).map fun (name, _) ↦ opensslField openssl name
  let verifyCases := (lines.filter (·.headD "" == "verify")).map fun l ↦
    match l with
    | [_, name, verdict, pkSpec, m, ctx, sigSpec] =>
      (name, verify (edited base pkSpec) (bytesOf m) (bytesOf ctx) (edited base sigSpec) == (verdict == "1"))
    | _ => (String.intercalate " " (l.take 2), false)
  let leanOnly := [("context_256 (Lean only)", !verify pkBytes msg (List.replicate 256 7)
    (opensslField openssl "sig_deterministic"))]
  failed := failed + (← report "verify" (verifyCases ++ leanOnly))
  ran := ran.push ("verify", verifyCases.length)
  -- sigEncode inverts sigDecode.
  let sigmas := (sigNames.map fun (name, _) ↦ (name, opensslField openssl name)) ++
    (lines.filter (·.headD "" == "verify")).filterMap fun l ↦
      match l with
      | [_, name, _, _, _, _, sigSpec] => some (name, edited base sigSpec)
      | _ => none
  let sigencCases := sigmas.filterMap fun (name, sigma) ↦
    if sigma.length == sigBytes then (sigDecode sigma).map fun sig ↦ (name, sigEncode sig == sigma) else none
  failed := failed + (← report "sigenc" sigencCases)
  ran := ran.push ("sigenc", sigencCases.length)
  -- `verifyMu` on decoded signatures.
  let vmuCases := (lines.filter (·.headD "" == "vmu")).map fun l ↦
    match l with
    | [_, name, verdict, m, sigName, spec] =>
      match decoded.find? (·.1 == sigName) with
      | some (_, sig) => (name, verifyMu key (bytesOf m) (editSig sig spec) == (verdict == "1"))
      | none => (name, false)
    | _ => (String.intercalate " " (l.take 2), false)
  failed := failed + (← report "vmu" vmuCases)
  ran := ran.push ("vmu", vmuCases.length)
  -- The pieces.
  let shakeCases := (lines.filter fun l ↦ l.headD "" == "shake128" ∨ l.headD "" == "shake256").map fun l ↦
    match l with
    | [kind, data, len, out] =>
      let f := if kind == "shake128" then shake128 else shake256
      (s!"{kind} {(bytesOf data).length} {len}", f (bytesOf data) (len.toNat?.getD 0) == bytesOf out)
    | _ => (String.intercalate " " (l.take 1), false)
  failed := failed + (← report "shake" shakeCases)
  ran := ran.push ("shake", shakeCases.length)
  let nttCases := (lines.filter fun l ↦ l.headD "" == "ntt" ∨ l.headD "" == "intt").map fun l ↦
    let (input, output) := (l.drop 1).span (· ≠ ":")
    let p := polyOf (intsOf input)
    let got := if l.headD "" == "ntt" then ntt p else intt p
    (l.headD "", got.toList == intsOf (output.drop 1))
  failed := failed + (← report "ntt" nttCases)
  ran := ran.push ("ntt", nttCases.length)
  let ballCases := (lines.filter (·.headD "" == "ball")).map fun l ↦
    match l with
    | _ :: seed :: c => (seed, (sampleInBall (bytesOf seed)).map (·.toList) == some (intsOf c))
    | _ => ("ball", false)
  failed := failed + (← report "ball" ballCases)
  ran := ran.push ("ball", ballCases.length)
  let decCases := (lines.filter (·.headD "" == "decompose")).map fun l ↦
    match intsOf (l.drop 1) with
    | [r, r1, r0, u0, u1] => (toString r, decompose r == (r1, r0) && useHint false r == u0 && useHint true r == u1)
    | _ => ("decompose", false)
  failed := failed + (← report "decompose" decCases)
  ran := ran.push ("decompose", decCases.length)
  let w1Cases := (lines.filter (·.headD "" == "w1enc")).map fun l ↦
    let (input, output) := (l.drop 1).span (· ≠ ":")
    let xs := intsOf input
    let w1 : Vector Poly 8 := Vector.ofFn fun r ↦ polyOf (xs.drop (256 * r.val))
    ("w1enc", w1Encode w1 == bytesOf ((output.drop 1).headD ""))
  failed := failed + (← report "w1enc" w1Cases)
  ran := ran.push ("w1enc", w1Cases.length)
  Test.verdict "mldsa-fips204-diff" ran.toList failed
