import Spec.Pi1.Data.Graph
import Test.Fast.Pi1
import Spec.Pi1.Data.Graph8
import Spec.Pi1.Data.Shapes

/-!
# π1-rec4: the Lean verifier against the Rust's

`lake exe pi1-differential VECTORS TABLES BLOCK` (`TABLES`, `BLOCK`: the outputs of
`crates/leanvm/statement/tests/lean_keccak_{tables,block}.rs`). `VECTORS` is the file of
`crates/leanvm/univariate/tests/lean_keccak_vectors.rs` (random, accepting, mutated and the committed real proofs at 8,
128 and 400 signatures). For each vector the Lean verifier (`Spec.Pi1.reduce` on `E` with the SHAKE256 chain) must
give the Rust's contract IV, error, every challenge drawn, every value required zero, verdict, relations' count,
out-of-domain answers, stacks' variables and claims (point and value); on the real proofs `Spec.Pi1.verify`'s claims
must be the vector's leanPCS claims byte for byte; and the graph `Spec.Pi1.record` records at the vector's shape, run on
the vector (`Graph.run`: the wide draws and the ring-switch weight included), must give what `verify` gives.
The terminal vectors check the Keccak-f block's structured and walked terminals. Then `record` at the reference and
benchmark shapes must be the Rust's recorded graphs (`Data/Graph.lean`, `Data/Graph8.lean`), node for node.
-/

open Spec.Field Spec.Keccak Spec.LeanIsa Spec Spec.Pi1

namespace Pi1Differential

/-! ## A logging channel -/

/-- The verifier's monad on `E` with every challenge logged below the errors (as the Rust test's `Logging`
channel, which keeps the challenges drawn before an error). -/
def LogM := ChannelM (StateT (Array E) Id)

instance : Monad LogM := inferInstanceAs (Monad (ChannelM (StateT (Array E) Id)))

/-- An action of the unlogged channel. -/
def base {α : Type} (x : ChannelM (StateT (Array E) Id) α) : LogM α := x

/-- Log challenges. -/
def logging (xs : List E) : LogM Unit :=
  base (monadLift (modify (· ++ xs.toArray) : StateT (Array E) Id Unit))

/-- A draw, logged. -/
def drawn (x : ChannelM (StateT (Array E) Id) (List E)) : LogM (List E) := do
  let xs ← base x
  logging xs
  pure xs

instance : Channel E LogM where
  const x := base (Channel.const x)
  add a b := base (Channel.add a b)
  mul a b := base (Channel.mul a b)
  bits x shift width := base (Channel.bits x shift width)
  ringWeight p o m := base (Channel.ringWeight p o m)
  same a b := a == b
  nextScalar := base (Channel.nextScalar (S := E))
  nextRoot := base (Channel.nextRoot (S := E))
  nextInteger n := base (Channel.nextInteger (S := E) n)
  sample := do pure (← drawn (do pure [← Channel.sample (S := E)]))[0]!
  sampleWide n := drawn (Channel.sampleWide (S := E) n)
  requireZero x := base (Channel.requireZero x)
  reject e := base (throw e)

/-- The logged run: the reduction or its error, the challenges, the values required zero. -/
def runLogged (shape : Shape) (iv publicInput stream : Bytes) : Except Error (Reduced E) × Array E × Array E :=
  let run : LogM (Reduced E) := do
    let reduced ← reduce shape (publicWords publicInput)
    base (do
      let c ← getThe KeccakChannel
      if c.cursor ≠ c.stream.size then throw Error.streamNotConsumed)
    pure reduced
  let channel := KeccakChannel.init name iv publicInput stream
  let ((result, c), challenges) := Id.run (((((show ChannelM (StateT (Array E) Id) (Reduced E) from run).run
    fun st ↦ pure (keccakF1600 st)).run).run channel).run #[])
  (result, challenges, c.zeros)

/-! ## Parsing -/

def hexDigit (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def hexNat (s : String) : Nat := s.foldl (fun acc c ↦ acc * 16 + hexDigit c) 0

def hexBytes (s : String) : Bytes :=
  let cs := s.toList
  (List.range (cs.length / 2)).map fun i ↦ (hexDigit cs[2 * i]! * 16 + hexDigit cs[2 * i + 1]!).toUInt8

def element (s : String) : E :=
  match s.splitOn ":" with
  | [a, b, c] => eNew (hexNat a).toUInt64 (hexNat b).toUInt64 (hexNat c).toUInt64
  | _ => 0

def hexOf (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def showE (x : E) : String := s!"{hexOf x.c0.lane.toNat}:{hexOf x.c1.lane.toNat}:{hexOf x.c2.lane.toNat}"

/-- A counted list of elements: `n e₁ … eₙ`, and the words after it. -/
def elements : List String → List E × List String
  | n :: rest => ((rest.take n.toNat!).map element, rest.drop n.toNat!)
  | [] => ([], [])

def errorName : Error → String
  | .streamExhausted => "StreamExhausted"
  | .streamNotConsumed => "StreamNotConsumed"
  | .invalidShape => "InvalidShape"

def commitmentName : Commitment → String
  | .c1 => "C1"
  | .c2 => "C2"
  | .setup => "Setup"

/-- One vector's lines, by key (the first word), in order. -/
abbrev Lines := List (String × List String)

def field (v : Lines) (key : String) : List String := ((v.find? (·.1 == key)).map (·.2)).getD []

/-- The first index where two arrays differ. -/
def firstDifference {α : Type} [BEq α] (a b : List α) : Nat :=
  ((List.range (max a.length b.length)).find? fun i ↦ !(a[i]? == b[i]?)).getD 0

/-! ## The checks -/

/-- Check one verifier vector: its failures. -/
def checkVector (v : Lines) : List String := Id.run do
  let shapeWords := (field v "SHAPE").map String.toNat!
  let shape : Shape := ⟨shapeWords.getD 0 0, shapeWords.getD 1 0, shapeWords.drop 2⟩
  let programIv := hexBytes ((field v "PROGRAMIV").headD "")
  let setupWords := field v "SETUPROOTS"
  let setup : Spec.LeanPcs.Commitment :=
    ⟨Spec.LeanPcs.digestOfBytes (hexBytes (setupWords.headD "")), element (setupWords.getD 1 "")⟩
  let iv := hexBytes ((field v "IV").headD "")
  let publicInput := hexBytes ((field v "PUBLIC").headD "")
  let stream := hexBytes ((field v "STREAM").getD 1 "")
  let mut fails : List String := []
  if contractIv shape programIv setup ≠ hexBytes ((field v "CONTRACTIV").headD "") then
    fails := fails ++ ["contract IV"]
  let (result, challenges, zeros) := runLogged shape iv publicInput stream
  match result, field v "RESULT" with
  | .ok _, ["OK"] => pure ()
  | .error e, ["ERR", n] => if errorName e ≠ n then fails := fails ++ [s!"error {errorName e} ≠ {n}"]
  | .ok _, r => fails := fails ++ [s!"result OK ≠ {r}"]
  | .error e, r => fails := fails ++ [s!"result {errorName e} ≠ {r}"]
  let (rustChallenges, _) := elements (field v "CHALLENGES")
  if challenges.toList ≠ rustChallenges then
    fails := fails ++ [s!"challenges ({challenges.size} vs {rustChallenges.length}, first difference " ++
      s!"{firstDifference challenges.toList rustChallenges})"]
  let (rustZeros, _) := elements (field v "ZEROS")
  if zeros.toList ≠ rustZeros then
    fails := fails ++ [s!"zeros ({zeros.size} vs {rustZeros.length}, first difference " ++
      s!"{firstDifference zeros.toList rustZeros})"]
  let accepts := (reduceWithK4 shape iv publicInput stream).isSome
  if accepts ≠ (field v "ACCEPT" == ["1"]) then fails := fails ++ ["verdict"]
  if let .ok r := result then
    if [toString r.relations] ≠ field v "RELATIONS" then fails := fails ++ ["relations"]
    let (oods, _) := elements (field v "OODS")
    if oods ≠ [r.oods.1, r.oods.2] then fails := fails ++ ["oods"]
    let vars := r.stackVars.flatMap fun (c, n) ↦ [commitmentName c, toString n]
    if (toString r.stackVars.length) :: vars ≠ field v "STACKVARS" then fails := fails ++ ["stack variables"]
    let openings := (v.filter (·.1 == "OPENING")).map (·.2)
    if openings.length ≠ r.openings.length then fails := fails ++ ["openings' count"]
    for ((c, point, value), words) in r.openings.zip openings do
      match words with
      | n :: "POINT" :: rest =>
        let (p, rest) := elements rest
        if n ≠ commitmentName c ∨ p ≠ point ∨ rest ≠ ["VALUE", showE value] then
          fails := fails ++ [s!"opening {n}"]
      | _ => fails := fails ++ ["opening's format"]
  let verified := verify shape setup programIv publicInput stream
  if verified.isSome ≠ accepts then fails := fails ++ ["verify's verdict"]
  let pcsClaims := (v.filter (·.1 == "PCSCLAIM")).map fun (_, w) ↦ hexBytes (w.headD "")
  if !pcsClaims.isEmpty && verified ≠ some pcsClaims then fails := fails ++ ["leanPCS claims"]
  if (record shape setup).run iv publicInput stream ≠ verified then fails := fails ++ ["the recorded graph's run"]
  return fails

/-- A terminal vector: the structured and the walked terminal at `E`. -/
def checkTerminal (words : List String) : List String := Id.run do
  let k := (words.headD "0").toNat!
  let words := words.drop 1
  let (zSkip, words) := match words with
    | "-" :: rest => ((none : Option E), rest)
    | z :: rest => (some (element z), rest)
    | [] => (none, [])
  let (rowLow, words) := elements words
  let (chiIn, words) := elements words
  let (chiInPrime, words) := elements words
  let (s, words) := elements words
  let alpha := element (words.headD "")
  let eval := fun (m : ChannelM Id E) ↦ match Id.run (((m.run keccakPerm).run).run default) with
    | (.ok x, _) => some x
    | (.error _, _) => none
  let mut fails := []
  if eval (structuredTerminal zSkip rowLow chiIn chiInPrime s alpha) ≠ some (element (words.getD 1 "")) then
    fails := fails ++ [s!"structured terminal at skip {k}"]
  if eval (walkedTerminal zSkip rowLow chiIn chiInPrime s alpha) ≠ some (element (words.getD 2 "")) then
    fails := fails ++ [s!"walked terminal at skip {k}"]
  return fails

/-- The recorded graph against the Rust's: the first difference, if any. -/
def checkGraph (label : String) (lean rust : Graph) : List String :=
  if lean == rust then []
  else
    let k := firstDifference lean.nodes.toList rust.nodes.toList
    [s!"{label}: graphs differ ({lean.nodes.size} vs {rust.nodes.size} nodes, first difference at node {k}: " ++
      s!"{repr lean.nodes[k]?} vs {repr rust.nodes[k]?}; zero {lean.zero == rust.zero}, kernels " ++
      s!"{lean.kernels == rust.kernels}, calls {lean.calls == rust.calls}, stream {lean.streamLen} vs " ++
      s!"{rust.streamLen})"]

/-! ## The tables and the block's rows (`crates/leanvm/statement/tests/lean_keccak_{tables,block}.rs`) -/

/-- A form as `lean_keccak_tables.rs` prints it. -/
def formText (f : KeccakVm.Form) : String :=
  if f.terms.isEmpty then "0"
  else " ".intercalate (f.terms.map fun (m, c) ↦
    (if m.isEmpty then "c" else ".".intercalate (m.map toString)) ++ "=" ++ showE c)

/-- The tables as `lean_keccak_tables.rs` prints them. -/
def tablesText : List String :=
  KeccakVm.tables.flatMap fun t ↦
    [s!"table {t.opcode} {t.width}"] ++
    t.columns.map (fun n ↦ s!"col {n} {((KeccakVm.keccakSlot n).map toString).getD "-"} " ++
      hexOf (KeccakVm.keccakSlotOffset n).toNat) ++
    ([("push", t.flushes.push), ("pull", t.flushes.pull)].flatMap fun (side, tuples) ↦
      tuples.zipIdx.map fun (tuple, k) ↦ s!"{side} {k} " ++ " ; ".intercalate (tuple.map formText))

/-- `xorshift64`. -/
def xorshift (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

/-- The block's rows `(A w, B w)` at the weights `lean_keccak_block.rs` draws for `seed`. -/
def blockRows (seed : Nat) : Array E × Array E :=
  let (w, _) := (List.range (2 ^ Keccak.logSize)).foldl (fun (acc, st) _ ↦
    let a := xorshift st
    (acc.push (eK a), a)) ((#[] : Array E), (0x9e3779b97f4a7c15 : UInt64) ^^^ seed.toUInt64)
  match Id.run ((((rowValues w : ChannelM Id _).run keccakPerm).run).run default) with
  | (.ok rows, _) => rows
  | (.error _, _) => (#[], #[])

/-- The digest `lean_keccak_block.rs` prints of limb 0 of a row vector. -/
def rowDigest (v : Array E) : UInt64 := v.foldl (fun h e ↦ h * 0x100000001b3 ^^^ e.c0.lane) 0xcbf29ce484222325

/-- A 64-bit word as 16 hex digits. -/
def hex16 (w : UInt64) : String :=
  let s := hexOf w.toNat
  String.ofList (List.replicate (16 - s.length) '0') ++ s

end Pi1Differential

open Pi1Differential in
/-- `pi1-differential FILE…`: each file's lines by their first word: the verifier's and the terminals' vectors
(`lean_keccak_vectors.rs`), the tables (`lean_keccak_tables.rs`: `table`, `col`, `push`, `pull`), the block's rows and
terminals (`lean_keccak_block.rs`: `seed`, `row`, `terminal`); then the recorded graphs. -/
def main (args : List String) : IO UInt32 := do
  let mut failed := 0
  let mut vectors := 0
  let mut terminals := 0
  let mut tableLines : Array String := #[]
  let mut rows : List (Nat × Array E × Array E) := []
  let fail := fun (msg : String) ↦ IO.println s!"FAIL {msg}"
  for path in args do
    let text ← IO.FS.readFile path
    let mut current : Lines := []
    let mut label := ""
    for line in text.splitOn "\n" do
      let words := (line.splitOn " ").filter (· ≠ "")
      -- The test harness may print `test <name> ... ` before a test's first line of output.
      let words := if words.headD "" == "test" then (words.dropWhile (· ≠ "...")).drop 1 else words
      match words with
      | "TERMINAL" :: rest =>
        terminals := terminals + 1
        for f in checkTerminal rest do
          fail s!"terminal: {f}"
          failed := failed + 1
      | "VECTOR" :: rest =>
        current := []
        label := " ".intercalate rest
      | ["END"] =>
        vectors := vectors + 1
        let fails := checkVector current.reverse
        for f in fails do fail s!"vector {label}: {f}"
        if !fails.isEmpty then failed := failed + 1
      | key :: rest =>
        if key ∈ ["table", "col", "push", "pull"] then tableLines := tableLines.push (" ".intercalate (key :: rest))
        else if key = "seed" then
          let seed := (rest.headD "0").toNat!
          let (l, r) := blockRows seed
          rows := (seed, l, r) :: rows
          if [hex16 (rowDigest l), hex16 (rowDigest r)] ≠ rest.drop 1 then
            fail s!"block rows' digests at seed {seed}"
            failed := failed + 1
        else if key = "row" then
          let (seed, k) := ((rest.headD "0").toNat!, (rest.getD 1 "0").toNat!)
          if let some (_, l, r) := rows.find? (·.1 == seed) then
            if [hex16 (l.getD k 0).c0.lane, hex16 (r.getD k 0).c0.lane] ≠ rest.drop 2 then
              fail s!"block row {k} at seed {seed}"
              failed := failed + 1
        else if key = "terminal" then
          -- `lean_keccak_block.rs`'s terminals at fixed seeds: the `TERMINAL` vectors check both terminals.
          pure ()
        else current := (key, rest) :: current
      | [] => pure ()
  if !tableLines.isEmpty && tableLines.toList ≠ tablesText then
    fail s!"tables: first difference at line {firstDifference tableLines.toList tablesText}"
    failed := failed + 1
  for f in checkGraph "reference" (record Spec.Pi1.Data.reference Spec.Pi1.Data.setupReference)
      Spec.Pi1.Data.graph do
    fail f
    failed := failed + 1
  for f in checkGraph "bench8" (record Spec.Pi1.Data.bench8 Spec.Pi1.Data.setupBench8) Spec.Pi1.Data.graph8 do
    fail f
    failed := failed + 1
  -- Each input is required: an absent or empty file fails.
  if vectors = 0 then
    fail "no vector"
    failed := failed + 1
  if terminals = 0 then
    fail "no terminal vector"
    failed := failed + 1
  if tableLines.isEmpty then
    fail "no table line"
    failed := failed + 1
  if rows.isEmpty then
    fail "no row seed"
    failed := failed + 1
  IO.println (s!"pi1-differential: {vectors} vectors, {terminals} terminal vectors, {tableLines.size} table lines, " ++
    s!"{rows.length} row seeds, 2 graphs; {failed} failures")
  return if failed = 0 then 0 else 1
