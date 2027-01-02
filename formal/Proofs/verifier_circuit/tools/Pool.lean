import Spec.VerifierCircuit.Universal.SerializePool

/-! The cases of the pool test that `pool.rs` writes, recorded by the Spec of the pool. For each case the Lean circuit
and witness must be the Rust ones, the verdicts must agree, and the serializer must give the stock opening of each tree
that the class has in a satisfied case. -/

open LeanPCS Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM LeanVM.Protocol
open LeanVM.Semantics VerifierCircuit Universal

namespace PoolCases

abbrev Parse := StateT (List (String × List Nat)) IO

def fail {α : Type} (message : String) : IO α := throw (IO.userError message)

def expect (label : String) : Parse (List Nat) := do
  let (found, numbers) :: rest ← get | fail s!"expected {label} at the end"
  unless found = label do fail s!"expected {label}, found {found}"
  set rest
  return numbers

def digest : List Nat → Digest256
  | [a, b, c, d] => #v[a.toUInt64, b.toUInt64, c.toUInt64, d.toUInt64]
  | _ => default

def groups : List Nat → List (List Nat)
  | a :: b :: c :: d :: rest => [a, b, c, d] :: groups rest
  | _ => []

def entry : Parse Merkle.Entry := do
  let slot :: «repeat» :: index :: leafLength :: _ :: rest ← expect "entry" | fail "a short entry"
  let leaf := (rest.take leafLength).map fun n => K.ofLane n.toUInt64
  return ⟨slot, «repeat» = 1, ⟨index, leaf, (groups (rest.drop leafLength)).map digest⟩⟩

def node : Parse Merkle.Node := do
  let ns ← expect "node"
  let [index, level] := ns.drop 8 | fail "a short node"
  return ⟨#v[digest (ns.take 4), digest ((ns.drop 4).take 4)], index.toUInt64, level.toUInt64⟩

structure Tree where
  number : Nat
  heights : Nat × Nat × Nat × Nat
  rows : Nat × Nat × Nat × Nat
  leafWords : Nat
  queries : List Nat
  root : Digest256
  proof : List UInt8
  edited : Option (List Merkle.Entry × List Merkle.Node)

def tree : Parse Tree := do
  let [number, hl, hh, h, hv, rl, rh, r, rv, leafWords] ← expect "tree" | fail "a short tree"
  let queries ← expect "queries"
  let root := digest (← expect "root")
  let proof := (← expect "proof").map Nat.toUInt8
  let edited ← if (← expect "edited") = [1] then do
      let [n] ← expect "entries" | fail "a count of entries"
      let entries ← (List.range n).mapM fun _ => entry
      let [m] ← expect "nodes" | fail "a count of nodes"
      pure (some (entries, ← (List.range m).mapM fun _ => node))
    else pure none
  return ⟨number, (hl, hh, h, hv), (rl, rh, r, rv), leafWords, queries, root, proof, edited⟩

structure Case where
  sizes : Merkle.Sizes
  active : Bool
  trees : List Tree
  /-- `none` where the Rust recording panics. -/
  satisfied : Option Bool

def case : Parse Case := do
  let [units, frees, sinks] ← expect "sizes" | fail "the sizes"
  let active := (← expect "active") == [1]
  let mut trees := #[]
  while (← get).head?.map (·.1) == some "tree" do trees := trees.push (← tree)
  let satisfied ← if (← get).head?.map (·.1) == some "panics" then pure none
    else pure (some ((← expect "satisfied") == [1]))
  return ⟨⟨units, frees, sinks⟩, active, trees.toList, satisfied⟩

/-- The fold of a row in the test is its first three words as one element plus the other words. -/
def fold (row : List Word) : Build Val := do
  let a :: b :: c :: rest := row | failure
  (Val.fromLimbs #v[a, b, c]).add (← sum (rest.map Val.ofWord))

/-- The recording of a case runs each tree through the pool, makes its cells public, and closes the pool. -/
def recordCase (c : Case) : Option (Merkle.Pool × Finished) := do
  let (pool, b) ← (show Build Merkle.Pool from do
    let [active] ← booleans [c.active] | failure
    Word.expose (← active.limbs)[0]
    let mut pool : Merkle.Pool := {}
    for tc in c.trees do
      let t ← Transcript.new tc.proof default #v[0, 0, 0, 0]
      let (hl, hh, h, hv) := tc.heights
      let (rl, rh, r, rv) := tc.rows
      let height := { ← OneHot.new hl hh h with value := hv }
      let rows := { ← OneHot.new rl rh r with value := rv }
      let queries ← tc.queries.mapM fun q => Val.free (E.ofLimbs (K.ofLane q.toUInt64) 0 0)
      let tree : Merkle.Tree :=
        ⟨tc.number, ← tc.root.mapM Word.free, height, if tc.number = 2 then active else .constant 1⟩
      -- An edit of a cheating prover replaces the entries and the units between `entries` and `opening`.
      let merkle : Whir.Openings := { Merkle.openings with «open» := match tc.edited with
        | none => Merkle.openings.open
        | some (entries, nodes) => fun pool tree queries rowWords leafWords fold => do
          let (_, pool) ← Merkle.entries pool tree queries rowWords.value leafWords
          Merkle.opening { pool with nodes := nodes.toArray } tree queries entries rowWords leafWords fold }
      let ((opened, next), t) ← (Whir.rows merkle pool tree queries rows tc.leafWords fold).run t
      guard t.cursor.finish
      pool := next
      for v in height.entries ++ rows.entries ++ queries ++ opened do
        for w in (← v.limbs).toList do Word.expose w
      for w in tree.root.toList do Word.expose w
    pool.close c.sizes).run {}
  return (pool, b.finishWithWires)

private def word (buf : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut buf := buf
  for i in [:8] do buf := buf.push (v >>> (8*i).toUInt64).toUInt8
  return buf

private def wires {n : Nat} (buf : ByteArray) (ws : Vector Word n) : ByteArray :=
  ws.toArray.foldl (fun b i => word b i.toUInt64) buf

/-- The wiring of `tools/Counts.lean`. -/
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

def check (dir : System.FilePath) (name : String) : IO Unit := do
  let lines := (← IO.FS.readFile (dir / "case")).splitOn "\n" |>.filter (· ≠ "")
  let parsed ← lines.mapM fun line => do
    let label :: numbers := line.splitOn " " |>.filter (· ≠ "") | fail "an empty line"
    return (label, ← numbers.mapM fun n => match n.toNat? with
      | some n => pure n
      | none => fail s!"not a number {n}")
  let (c, _) ← case.run parsed
  let some satisfied := c.satisfied | do
    if (recordCase c).isSome then fail s!"{name}: the Rust panics and the Lean records"
    IO.println s!"{name}: both reject the recording"
  let some (pool, f) := recordCase c | fail s!"{name}: the Lean recording fails"
  unless wiring f.circuit == (← IO.FS.readBinFile (dir / "wiring")) do fail s!"{name}: the wiring differs"
  let witness := (← IO.FS.readBinFile (dir / "witness")).data.toList
  unless f.witness.toList.flatMap wordBytes == witness do fail s!"{name}: the witness differs"
  let leanSatisfied := decide (f.circuit.Satisfied f.witness (f.circuit.ports.map (f.witness.getD · 0)))
  unless leanSatisfied == satisfied do fail s!"{name}: Lean satisfied {leanSatisfied}, Rust {satisfied}"
  let mut trees := 0
  if satisfied then
    let front : VerifierCircuit.Encoding := ⟨f.wires, #[], #[], [], zeroExt⟩
    let e : PoolEncoding := ⟨⟨front, #[]⟩, pool⟩
    for (o, tc) in pool.openings.toList.zip c.trees do
      let some tokens := e.treeTokens f.witness o | fail s!"{name}: no tokens of tree {tc.number}"
      unless tokens.isEmpty do
        unless serializeTokens tokens == tc.proof do fail s!"{name}: the bytes of tree {tc.number} differ"
        trees := trees + 1
  IO.println s!"{name}: circuit and witness agree ({f.circuit.gates.size} gates, \
    {f.circuit.permutations.size} Keccak-f, {f.circuit.cells} cells), satisfied {satisfied}, \
    {trees} stock openings recovered"

end PoolCases

def main (args : List String) : IO Unit := do
  let [folder] := args | PoolCases.fail "expected the folder of the cases"
  let dir : System.FilePath := folder
  for line in (← IO.FS.readFile (dir / "list")).splitOn "\n" |>.filter (· ≠ "") do
    let folder :: words := line.splitOn " " | PoolCases.fail "a bad list"
    PoolCases.check (dir / folder) (" ".intercalate words)
