module

public import Spec.VerifierCircuit.Finish

@[expose] public section

namespace Spec.VerifierCircuit

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM LeanVM.Protocol LeanVM.Semantics

abbrev Build := StateT Builder Option

def record {α : Type} (f : Build α) : Option (α × Circuit × Array UInt64) := do
  let (r, b) ← f.run {}
  return (r, b.finish)

def Word.free (v : UInt64) : Build Word := do
  let b ← get
  let i := b.values.size
  set { b with values := b.values.push v, parent := b.parent.push i }
  return i

def Word.constant (v : UInt64) : Build Word := do
  if let some i := (← get).constants[v]? then return i
  let i ← Word.free v
  modify fun b => { b with constants := b.constants.insert v i }
  return i

def Word.value (i : Word) : Build UInt64 := do liftM ((← get).values[i]?)

def Word.expose (i : Word) : Build Unit :=
  modify fun b => { b with circuit.ports := b.circuit.ports.push i }

def join (x y : Word) : Build Unit := modify fun b =>
  let a := root b.parent x
  let d := root b.parent y
  { b with parent := b.parent.set! (max a d) (min a d) }

def words (v : E) : Vector UInt64 3 := #v[v.c0.lane, v.c1.lane, v.c2.lane]

def gate (a b c : Ext) : Build Ext := do
  let read := readExt ((← get).values[·]!)
  let out := read a * read b + read c
  let d ← if inK a && inK b && inK c then do pure #v[← Word.free out.c0.lane, 0, 0]
    else (words out).mapM Word.free
  modify fun s => { s with circuit.gates := s.circuit.gates.push ⟨a, b, c, d⟩ }
  return d

structure Val where
  cells : Option Ext
  offset : E
  deriving Inhabited

namespace Val

def constant (v : E) : Val := ⟨none, v⟩
def fromLimbs (v : Ext) : Val := ⟨some v, 0⟩
def ofWord (i : Word) : Val := fromLimbs #v[i, 0, 0]
def free (v : E) : Build Val := fromLimbs <$> (words v).mapM Word.free

def assigned (v : Val) (read : Word → UInt64) : E := v.cells.elim 0 (readExt read) + v.offset

def value (v : Val) : Build E := do
  return v.assigned ((← get).values[·]!)

def limbs (v : Val) : Build Ext := do
  match v.cells with
  | none => (words v.offset).mapM Word.constant
  | some x =>
    if v.offset = 0 then return x
    gate x oneExt (← (words v.offset).mapM Word.constant)

def add (a b : Val) : Build Val := do
  let cells ← match a.cells, b.cells with
    | some x, some y => if x == y then pure none else some <$> gate x oneExt y
    | x, none | none, x => pure x
  return ⟨cells, a.offset + b.offset⟩

def scale (x : Ext) (k l : E) : Build Val := do
  if l = 0 then return constant 0
  if l = 1 then return ⟨some x, k⟩
  return ⟨some (← gate x (← (constant l).limbs) zeroExt), k * l⟩

def mul (a b : Val) : Build Val := do
  let (k, l) := (a.offset, b.offset)
  match a.cells, b.cells with
  | none, none => return constant (k * l)
  | some x, none => scale x k l
  | none, some y => scale y l k
  | some x, some y =>
    if k = 0 && l = 1 then return fromLimbs (← gate x y x)
    if k = 1 && l = 0 then return fromLimbs (← gate x y y)
    let x ← a.limbs
    if l = 1 then return fromLimbs (← gate x y x)
    return fromLimbs (← gate x (← b.limbs) zeroExt)

def assertEq (a b : Val) : Build Unit := do
  let k := a.offset + b.offset
  let (l, r) ← match a.cells, b.cells with
    | none, none => guard (k = 0); return
    | some x, none | none, some x => pure (x, ← (constant k).limbs)
    | some x, some y => pure (x, ← (Val.mk (some y) k).limbs)
  for (x, y) in l.toList.zip r.toList do join x y

def assertNonzero (a : Val) : Build Unit := do
  let inv ← free (← a.value)⁻¹
  (← mul a inv).assertEq (constant 1)

end Val

def keccak_f (input : Lanes) : Build Lanes := do
  let b ← get
  let out := keccakF1600 (input.map (b.values[·]!))
  if input.toList.all (fun i => b.constants[b.values[i]!]? == some i) then
    return ← out.mapM Word.constant
  let output ← out.mapM Word.free
  modify fun s => { s with circuit.permutations := s.circuit.permutations.push ⟨input, output⟩ }
  return output

def shuffleHints (rows : List (Val × Val)) (dest : List Nat) (read : Word → UInt64) : List (E × E) := Id.run do
  let mut values := Array.replicate rows.length ((0 : E), (0 : E))
  for ((a,b), i) in rows.zip dest do values := values.set! i (a.assigned read, b.assigned read)
  return values.toList

def recordShuffle (src dst : List (Val × Val)) : Build Unit := do
  let ext := fun (x : Val × Val) => do pure (← x.1.limbs, ← x.2.limbs)
  let s : Shuffle := ⟨← src.mapM ext, ← dst.mapM ext⟩
  modify fun b => { b with circuit.shuffles := b.circuit.shuffles.push s }

def freeRecord (p : E × E) : Build (Val × Val) := do return (← Val.free p.1, ← Val.free p.2)

def assignShuffle (rows : List (Val × Val)) (values : List (E × E)) : Build (List (Val × Val)) := do
  let dst ← values.mapM freeRecord
  recordShuffle rows dst
  return dst

def shuffle (rows : List (Val × Val)) (dest : List Nat) : Build (List (Val × Val)) := do
  assignShuffle rows (shuffleHints rows dest ((← get).values[·]!))

def groupsOfThree {α : Type} : List α → List (List α)
  | a :: b :: c :: rest => [a, b, c] :: groupsOfThree rest
  | [] => []
  | xs => [xs]

def booleans (values : List Bool) : Build (List Val) := do
  let bits ← values.mapM fun b => Word.free (if b then 1 else 0)
  for group in groupsOfThree bits do
    let a := group.getD 0 0
    let b := group.getD 1 0
    let c := group.getD 2 0
    let v := Val.fromLimbs #v[a, b, c]
    let sum ← (← v.mul v).add (.fromLimbs #v[a, c, b])
    sum.assertEq (.fromLimbs #v[0, 0, c])
  return bits.map Val.ofWord

def pack (bits : List Val) (start : Nat) : Build Val := do
  guard (start + bits.length ≤ 64)
  let x := fun j => Val.constant (ofK (K.ofBits (2 ^ j)))
  let mut acc := Val.constant 0
  for (group, t) in (groupsOfThree bits).zipIdx do
    let ws ← group.mapM fun b => do pure (← b.limbs)[0]
    let v := Val.fromLimbs #v[ws.getD 0 0, ws.getD 1 0, ws.getD 2 0]
    acc ← acc.add (← v.mul (x (start + 3 * t)))
  let ws ← acc.limbs
  let lo ← (Val.ofWord ws[0]).add (← (Val.ofWord ws[1]).mul (x 1))
  lo.add (← (Val.ofWord ws[2]).mul (x 2))

def bits (word : Word) (start : Nat) : Build (List Val) := do
  let v ← Word.value word
  let bs ← booleans ((List.range (64 - start)).map fun j => v.toNat.testBit (start + j))
  (← pack bs start).assertEq (.ofWord word)
  return bs

/-- One gate `m * x + p` on the word `x`, with a fresh output even where the operators would fold it. -/
def laneGate (m : Val) (x : Word) (p : Val) : Build Word := do
  let a ← m.limbs
  let c ← p.limbs
  let d ← gate a #v[x,0,0] c
  return d[0]

end Spec.VerifierCircuit
