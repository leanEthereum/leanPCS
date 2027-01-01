module

public import LeanPCS.Spec.Pi2.Prover
public import Test.Fast.Pi2
public import Test.Hex
public import Test.Common

/-!
# `pi2-prover-diff`: π2's Lean honest prover against the Rust's

Reads the vectors `crates/leanvm/rec_2/tests/lean_pi2_prover.rs` writes (`Test/Pi2ProverVectors/*.txt`):

* **an example** (`lean_pi2_prover_vectors`: the compiler's example circuit, `2^10` and `2^11` positions, a variant
  with a hashed claim): the layout is read and adapted (`Spec.Pi2.adapt`), the setup committed by
  leanPCS's prover (its root against the Rust's), the IV; then `Spec.Pi2.proveWitnessWith` at Keccak-f[1600] on the
  vector's witness and public reads: the stream, π2's claims and their openings, byte for byte.

`lake exe pi2-prover-diff Test/Pi2ProverVectors/example.txt`
-/

open LeanPCS

open Spec Spec.Pi2 Test Spec.Field

/-- The vector's lines, `(key, rest)`. -/
def fieldsOf (text : String) : List (String × String) :=
  (text.splitOn "\n").filterMap fun line ↦
    match line.splitOn " " with
    | [] | [""] => none
    | k :: rest => some (k, " ".intercalate rest)

/-- Hex of bytes. -/
def toHex (b : Bytes) : String :=
  String.join (b.map fun x ↦ let s := String.ofList (Nat.toDigits 16 x.toNat); if s.length = 1 then "0" ++ s else s)

/-- The words of a space-separated list. -/
def words (s : String) : List String := (s.splitOn " ").filter (· ≠ "")

/-- The first index where two byte strings differ (their common length if none). -/
def firstDiff (a b : Bytes) : Nat := ((a.zip b).findIdx? fun (x, y) ↦ x != y).getD (min a.length b.length)

def check (ok : IO.Ref Bool) (what : String) (b : Bool) : IO Unit := do
  IO.println s!"  {if b then "ok  " else "FAIL"} {what}"
  (← IO.getStdout).flush
  unless b do ok.set false

/-! ## The example's layout -/

def parsePoly (s : String) : Layout.Poly :=
  match s.splitOn ";" with
  | [lin, quad, k] =>
    let lin := (lin.splitOn ",").filter (· ≠ "") |>.map fun t ↦ match t.splitOn ":" with
      | [c, k] => (c.toNat!, K.ofBits (hexNat k))
      | _ => (0, 0)
    let quad := (quad.splitOn ",").filter (· ≠ "") |>.map fun t ↦ match t.splitOn ":" with
      | [a, b, k] => (a.toNat!, b.toNat!, K.ofBits (hexNat k))
      | _ => (0, 0, 0)
    ⟨lin, quad, K.ofBits (hexNat k)⟩
  | _ => default

def parseFormula (t : String) : Layout.Formula :=
  match t.toList with
  | 'F' :: _ => .forward
  | 'E' :: rest => .expr (parsePoly (String.ofList rest))
  | 'P' :: rest => .port (((String.ofList rest).splitOn ",").filter (· ≠ "") |>.map String.toNat!)
  | _ => .forward

def parseSource (t : String) : Layout.Source :=
  match t.toList with
  | 'S' :: _ => .statement
  | 'R' :: i => .root (String.ofList i).toNat!
  | 'L' :: i => .element (String.ofList i).toNat!
  | 'H' :: i => .claimHash (String.ofList i).toNat!
  | 'Z' :: _ => .zero
  | _ => .pad

def parseCallWord (t : String) : Layout.CallWord :=
  match t.toList with
  | 'C' :: h => .const (unhex (String.ofList h))
  | 'R' :: i => .root (String.ofList i).toNat!
  | 'T' :: i => .rootTail (String.ofList i).toNat!
  | 'L' :: i => .element (String.ofList i).toNat!
  | 'P' :: rest => match (String.ofList rest).splitOn ":" with
    | [e, k] => .pair e.toNat! k.toNat!
    | _ => .const []
  | _ => .const []

def parseRead (t : String) : Read :=
  match t.toList with
  | 'I' :: b => .integer (String.ofList b).toNat!
  | 'R' :: _ => .root
  | 'S' :: _ => .scalar
  | _ => .hash

/-- The example's layout from its vector's lines. -/
def layoutOf (fs : List (String × String)) : Layout.Circuit :=
  let get := fun k ↦ ((fs.find? (·.1 = k)).map (·.2)).getD ""
  let all := fun k ↦ (fs.filter (·.1 = k)).map (·.2)
  let shape := words (get "SHAPE")
  { logN := (shape.getD 0 "0").toNat!, logWidth := (shape.getD 1 "0").toNat!
    regions := (all "REGION").map fun r ↦ ⟨"", (words r).map parseFormula⟩
    blocks := (all "BLOCK").map fun b ↦ match words b with
      | [r, l, g] => ⟨r.toNat!, l.toNat!, g.toNat!⟩
      | _ => default
    sigma := ((words (get "SIGMA")).map String.toNat!).toArray
    kappa := (all "KAPPA").map fun k ↦ match words k with
      | [i, v] => (i.toNat!, K.ofBits (hexNat v))
      | _ => (0, 0)
    ports := (all "PORT").map fun p ↦ match words p with
      | [q, s] => ⟨q.toNat!, parseSource s⟩
      | _ => default
    calls := (all "CALL").map fun c ↦ (words c).map parseCallWord
    hashed := (words (get "HASHED")).map String.toNat! }

/-- The openings' lines: each claim's bytes, its opening's length and Keccak-256. -/
def openingsOf (fs : List (String × String)) : List (Bytes × Nat × Bytes) :=
  (fs.filter (·.1 = "OPENING")).map fun (_, v) ↦ match words v with
    | [c, n, h] => (unhex c, n.toNat!, unhex h)
    | _ => ([], 0, [])

def compareOpenings (ok : IO.Ref Bool) (got : List (Bytes × Bytes)) (want : List (Bytes × Nat × Bytes)) : IO Unit := do
  check ok s!"{got.length} claims (π2's own)" (got.length == want.length)
  for ((gc, gp), (wc, wn, wh), k) in (got.zip want).zipIdx.map (fun ((a, b), k) ↦ (a, b, k)) do
    check ok s!"claim {k}, byte-equal" (gc == wc)
    check ok s!"opening {k} ({wn} bytes), byte-equal (its Keccak-256)" (gp.length == wn && keccak256 gp == wh)

def runExample (ok : IO.Ref Bool) (fs : List (String × String)) : IO Unit := do
  let get := fun k ↦ ((fs.find? (·.1 = k)).map (·.2)).getD ""
  let layout := layoutOf fs
  let c := adapt layout
  check ok "the reads" (c.reads == (words (get "READS")).map parseRead)
  let setup := (Id.run (Spec.LeanPcs.Prover.commit Frame.keccakPermutation c.setupShape (setupWords c))).map
    (·.commitment)
  match setup with
  | none => check ok "the setup commitment" false
  | some setup =>
    check ok "the setup's root" (Spec.LeanPcs.digestBytes setup.root == unhex (get "SETUPROOT"))
    let inst : Instance := ⟨c, setup, List.replicate 40 0x11, layout.calls⟩
    check ok "the IV" (inst.iv == unhex (get "IV"))
    let w := ((words (get "WITNESS")).map fun x ↦ K.ofBits (hexNat x)).toArray
    let reads := unhex (get "READBYTES")
    match Id.run (proveWitnessWith keccakPerm inst (unhex (get "CLAIM")) reads w) with
    | none => check ok "a proof" false
    | some proof =>
      let want := unhex (get "STREAM")
      let d := firstDiff proof.transcript want
      check ok s!"the stream ({proof.transcript.length} bytes), byte-equal (first difference at {d})"
        (proof.transcript == want)
      compareOpenings ok proof.openings (openingsOf fs)

public def main (args : List String) : IO UInt32 := do
  -- The vectors: the example's several, each from its `VECTOR` line to its `END`.
  let mut vectors : Array (String × List (String × String)) := #[]
  for path in args do
    for block in (← IO.FS.readFile path).splitOn "END\n" do
      let fs := fieldsOf block
      if fs.any (·.1 = "VECTOR") then vectors := vectors.push (path, fs)
  Test.runCases "pi2-prover-diff" vectors.toList fun (path, fs) ↦ do
    IO.println s!"{path}: {((fs.find? (·.1 = "VECTOR")).map (·.2)).getD ""}"
    let ok ← IO.mkRef true
    runExample ok fs
    ok.get
