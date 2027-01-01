module

public import Spec.VerifierCircuit.Universal.Merkle
public import Spec.VerifierCircuit.Universal.Serialize
public import Spec.Prover.Run

/-! # The proof bytes of the Merkle openings of a pool

The back bytes of each tree that the class has are its pruned opening at the values of its query slots. The row of an
index is the leaf of its first entry, and each sibling is a child of the unit at the place of its parent. A tree that
the class does not have gives no byte.
-/

@[expose] public section

namespace Spec.VerifierCircuit.Universal

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Prover (sibling)

/-- The wires of the witness, the front words, their switched steps and the pool of the Merkle openings. The pool
holds the openings, so the openings of `toFront` are empty. -/
structure PoolEncoding extends toFront : Encoding where
  pool : Merkle.Pool

/-- The value of a one-hot in the witness. It is `low + 1` plus the place of the first entry after entry 0 that reads
one, and `low` where none of them reads one. -/
def PoolEncoding.oneHot (e : PoolEncoding) (w : Array UInt64) (o : OneHot) : Option Nat := do
  return o.low + ((← (o.entries.drop 1).mapM (e.value w)).findIdx? (· = 1)).elim 0 (· + 1)

/-- The back tokens of one opening in the witness are its pruned opening at the values of its query slots. A tree
that the class does not have gives no token. -/
def PoolEncoding.treeTokens (e : PoolEncoding) (w : Array UInt64) (o : Merkle.OpeningCells) :
    Option (List Token) := do
  if (← e.value w o.tree.active) ≠ 1 then return []
  let read := e.read w
  let height ← e.oneHot w o.tree.height
  let row ← e.oneHot w o.rowWords
  let positions ← o.queries.mapM fun query => do return (← e.value w query).c0.lane.toNat
  let entries ← o.entries.mapM fun (index, words, sel) => do
    return ((← read index).toNat, ← words.mapM read, ← e.value w sel)
  let units ← e.pool.units.toList.mapM fun u => do
    return (← u.children.mapM (·.mapM read), ← read u.index, ← read u.level)
  -- The node `i` at `k` levels above the leaves is the child `i % 2` of the unit at depth `height - (k + 1)`, index
  -- `i / 2`.
  let node := fun (k i : Nat) => do
    let level ← Merkle.level o.tree.number (height - (k + 1))
    let (children, _) ← units.find? fun (_, index, l) => index = (K.ofBits (i / 2)).lane ∧ l = level.lane
    return if i % 2 = 0 then children[0] else children[1]
  let paths ← (positions.eraseDups.mergeSort (· ≤ ·)).mapM fun q => do
    let (_, words, _) ← entries.find? fun (index, _, sel) => index = q ∧ sel = 0
    let siblings ← (List.range height).mapM fun l => node l (sibling (q / 2 ^ l))
    return (⟨q, (words.drop (words.length - row)).flatMap wordBytes, siblings⟩ : Path)
  openingTokens paths

def PoolEncoding.tokens (e : PoolEncoding) (w : Array UInt64) : Option (List Token) := do
  let back ← e.pool.openings.toList.mapM (e.treeTokens w)
  return (← e.toFront.tokens w) ++ back.flatten

def PoolEncoding.serialize (e : PoolEncoding) (w : Array UInt64) : Option (Bytes ×
    LeanVM.Protocol.Verifier.BytecodeClaim) := do
  return (serializeTokens (← e.tokens w), ← e.bytecodeClaim w)

end Spec.VerifierCircuit.Universal
