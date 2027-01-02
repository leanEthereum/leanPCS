module

public import Spec.VerifierCircuit.Whir
public import Spec.Verifier.Lib

@[expose] public section

namespace Spec.VerifierCircuit

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM LeanVM.Protocol LeanVM.Semantics
open LeanVM.Protocol.Compile (Bytes)

structure Encoding where
  wires : Array (Option Wire)
  front : Array Word
  openings : Array Merkle.OpeningCells
  bytecodePoint : List Ext
  bytecodeValue : Ext

def Encoding.read (e : Encoding) (w : Array UInt64) (i : Word) : Option UInt64 := do
  match ← e.wires[i]?.join with
  | .cell j => w[j]?
  | .pin v => return v

structure Path where
  index : Nat
  row : Bytes
  siblings : List Digest256

def Merkle.OpeningCells.pathsAt (o : Merkle.OpeningCells) (read : Word → Option UInt64) : Option (List Path) :=
  o.paths.mapM fun p => do
    let bits ← p.indexBits.mapM read
    guard (bits.all (· ≤ 1))
    let idx := bits.foldr (fun b n => 2 * n + b.toNat) 0
    let row ← p.row.mapM read
    let mut siblings ← p.siblings.mapM (Vector.mapM read)
    let mut parent := idx / (2 ^ p.siblings.length)
    for level in o.cap.toList.dropLast do
      let cells ← level[parent ^^^ 1]?
      siblings := siblings ++ [← cells.mapM read]
      parent := parent / 2
    return ⟨idx, row.flatMap wordBytes, siblings⟩

/-- In read order a distinct index contributes one row. At each height a node contributes
its sibling exactly when that sibling is absent from the queried indices. -/
def openingTokens (paths : List Path) : Option (List Token) := do
  let mut nodes := paths.eraseDupsBy (fun a b => a.index == b.index)
  let mut tokens := nodes.map fun p => Token.mk .back p.row
  let height := (paths.head?.map (·.siblings.length)).getD 0
  for j in [:height] do
    let indices := nodes.map (·.index)
    for p in nodes do
      if !indices.contains (p.index ^^^ 1) then
        let sibling ← p.siblings[j]?
        tokens := tokens ++ [⟨.back, digestBytes sibling⟩]
    nodes := (nodes.map (fun p => { p with index := p.index / 2 })).eraseDupsBy (fun a b => a.index == b.index)
  return tokens

def Encoding.tokens (e : Encoding) (w : Array UInt64) : Option (List Token) := do
  let read := e.read w
  let front ← e.front.toList.mapM read
  let back ← e.openings.toList.mapM fun o => do openingTokens (← o.pathsAt read)
  return ⟨.front, front.flatMap wordBytes⟩ :: back.flatten

def Encoding.bytecodeClaim (e : Encoding) (w : Array UInt64) : Option LeanVM.Protocol.Verifier.BytecodeClaim := do
  let ext := fun (x : Ext) => do
    let ws ← x.mapM (e.read w)
    pure (E.ofLimbs ⟨ws[0]⟩ ⟨ws[1]⟩ ⟨ws[2]⟩)
  return ⟨← e.bytecodePoint.mapM ext, ← ext e.bytecodeValue⟩

def Encoding.serialize (e : Encoding) (w : Array UInt64) : Option (Bytes × LeanVM.Protocol.Verifier.BytecodeClaim) := do
  return (serializeTokens (← e.tokens w), ← e.bytecodeClaim w)

end Spec.VerifierCircuit
