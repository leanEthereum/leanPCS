module

public import LeanPCS.Spec.VerifierCircuit.Circuit
public import Std.Data.TreeMap

@[expose] public section

namespace LeanPCS.Spec.VerifierCircuit

def zeroExt : Ext := #v[0, 0, 0]
def oneExt : Ext := #v[1, 0, 0]

def inK (x : Ext) : Bool := x[1] == 0 && x[2] == 0

def renumber (c : Circuit) (f : Word → Word) : Circuit :=
  let records := List.map (Prod.map (Vector.map f) (Vector.map f))
  { gates := c.gates.map fun g => ⟨g.a.map f, g.b.map f, g.c.map f, g.d.map f⟩
    permutations := c.permutations.map fun p => ⟨p.input.map f, p.output.map f⟩
    shuffles := c.shuffles.map fun s => ⟨records s.src, records s.dst⟩
    ports := c.ports.map f }

def uses (c : Circuit) (cells : Nat) : Array Nat :=
  c.slots.foldl (fun u i => u.modify i (· + 1)) (Array.replicate cells 0)

def ownsOutput (g : Gate) (pinned : Array Bool) (u : Array Nat) (reads : Nat) : Bool :=
  (List.finRange 3).all fun i =>
    let id := g.d[i]
    if pinned[id]! then i != 0 && id == 0 && inK g.a && inK g.b && inK g.c
    else u[id]! == 1 + reads

def live (c : Circuit) (pinned : Array Bool) : Array Gate := Id.run do
  let mut u := uses c pinned.size
  let mut keep := []
  for g in c.gates.toList.reverse do
    if ownsOutput g pinned u 0 then
      for id in g.a.toList ++ g.b.toList ++ g.c.toList ++ g.d.toList do
        u := u.modify id (· - 1)
    else keep := g :: keep
  return keep.toArray

def fuse (c : Circuit) (pinned : Array Bool) : Array Gate := Id.run do
  let u := uses c pinned.size
  let mut products : Std.TreeMap (Array Word) Nat := {}
  for (g, i) in c.gates.toList.zipIdx do
    if g.c == zeroExt then products := products.insert g.d.toArray i
  let mut gs := c.gates.map some
  for i in [:gs.size] do
    let g := gs[i]!.get!
    if g.b == oneExt then
      for (read, other) in [(g.a, g.c), (g.c, g.a)] do
        if let some j := products[read.toArray]? then
          if let some p := gs[j]! then
            if ownsOutput p pinned u 1 then
              gs := (gs.set! j none).set! i (some ⟨p.a, p.b, other, g.d⟩)
              break
  return gs.filterMap id

/-- The least cell of a copy class. Each join points downwards. -/
def root (parent : Array Word) (cell : Word) : Word :=
  let p := parent[cell]!
  if p < cell then root parent p else cell
termination_by cell

structure Builder where
  circuit : Circuit := {}
  values : Array UInt64 := #[0, 1]
  constants : Std.TreeMap UInt64 Word := ({} : Std.TreeMap UInt64 Word).insert 0 0 |>.insert 1 1
  parent : Array Word := #[0, 1]

/-- A raw wire survives as a compact cell or as a pin. Other erased wires have no address. -/
inductive Wire where
  | cell (i : Word)
  | pin (value : UInt64)

structure Finished where
  circuit : Circuit
  witness : Array UInt64
  wires : Array (Option Wire)

def Builder.finishWithWires (b : Builder) : Finished := Id.run do
  let roots := b.parent.map (root b.parent)
  let mut c := renumber b.circuit (roots[·]!)
  let pins := b.constants.toList.map fun (v, i) => (roots[i]!, v)
  let pinned := pins.foldl (fun p kv => p.set! kv.1 true) (Array.replicate b.values.size false)
  c := { c with gates := live c pinned }
  c := { c with gates := fuse c pinned }
  let u := uses c b.values.size
  let mut index := Array.replicate u.size 0
  let mut witness := #[]
  for i in [:u.size] do
    if u[i]! > 0 then
      index := index.set! i witness.size
      witness := witness.push b.values[i]!
  let pinMap : Std.TreeMap Word UInt64 := pins.foldl (fun (m : Std.TreeMap Word UInt64) (i,v) => m.insert i v) {}
  let wires := roots.map fun r =>
    if u[r]! > 0 then some (Wire.cell index[r]!) else Wire.pin <$> pinMap[r]?
  let pins := pins.filterMap fun (i, v) => if u[i]! > 0 then some (index[i]!, v) else none
  let pins := (pins.mergeSort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))).toArray
  return ⟨{ renumber c (index[·]!) with cells := witness.size, constants := pins }, witness, wires⟩

def Builder.finish (b : Builder) : Circuit × Array UInt64 :=
  let result := b.finishWithWires
  (result.circuit, result.witness)

end LeanPCS.Spec.VerifierCircuit
