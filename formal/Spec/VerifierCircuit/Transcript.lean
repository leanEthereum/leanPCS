module

public import Spec.VerifierCircuit.Builder
public import Spec.VerifierCircuit.Transport
public import Spec.Verifier.Bus

@[expose] public section

namespace Spec.VerifierCircuit

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Compile (Bytes)

def publicWords (bytes : Vector UInt8 32) : Build Digest := do
  (Vector.finRange 4).mapM fun k => do
    let chunk := (bytes.toList.drop (8 * k.val)).take 8
    let word ← Word.free (littleEndianLane chunk.reverse 0)
    Word.expose word
    let bs ← bits word 0
    let reversed := (List.range 64).map fun j => bs[8 * (7 - j / 8) + j % 8]!
    return (← (← pack reversed 0).limbs)[0]

structure Sponge where
  state : Lanes
  pending : List (Val × UInt64) := []
  ground : Option Val := none

namespace Sponge

def seedLanes {α : Type} (zero : α) (iv input : Vector α 4) : Vector α 25 :=
  Vector.ofFn fun i =>
    if h : i.val < 4 then iv[i.val] else if h' : i.val < 8 then input[i.val - 4] else zero

def new (iv : Digest256) (input : Digest) : Build Sponge := do
  let ws ← iv.mapM Word.constant
  return { state := ← keccak_f (seedLanes 0 ws input) }

def duplexLanes {α : Type} (zero : α) (state : Vector α 25) (pending : List α) : Vector α 25 :=
  Vector.ofFn fun i => if i.val < 16 then pending.getD i.val zero else state[i]

def duplex (s : Sponge) : Build Sponge := do
  let groups ← s.pending.mapM fun (v, tag) => do
    return (← v.limbs).toList ++ [← Word.constant tag]
  let state ← keccak_f (duplexLanes 0 s.state groups.flatten)
  return { s with state, pending := [] }

def absorb (s : Sponge) (v : Val) (tag : UInt64) : Build Sponge := do
  guard s.ground.isNone
  let s ← if s.pending.length = 4 then s.duplex else pure s
  return { s with pending := s.pending ++ [(v, tag)] }

def challenge (s : Sponge) : Build Val :=
  (Val.fromLimbs #v[s.state[0], s.state[1], s.state[2]]).add
    (.fromLimbs #v[s.state[3], s.state[3], 0])

def sample (s : Sponge) : Build (Val × Sponge) := do
  if let some c := s.ground then return (c, { s with ground := none })
  let s ← s.duplex
  return (← s.challenge, s)

def absorbNonce (s : Sponge) (v : Val) : Build (Word × Sponge) := do
  let s ← (← s.absorb v 4).duplex
  return (s.state[3], { s with ground := some (← s.challenge) })

end Sponge

structure Transcript where
  cursor : Cursor
  sponge : Sponge
  front : Array Word := #[]
  /-- Whether a read takes proof bytes, false inside an inactive switched step. -/
  reads : Bool := true
  /-- The front words `[start, stop)` of each switched step, and its selector. -/
  units : Array (Nat × Nat × Val) := #[]

abbrev Walk := StateT Transcript Build

namespace Transcript

def new (proof : Bytes) (iv : Digest256) (input : Digest) : Build Transcript := do
  return { cursor := ⟨proof, false⟩, sponge := ← Sponge.new iv input }

def read (side : Side) (size : Nat) : Walk Bytes := do
  let s ← get
  let (bs, cursor) := s.cursor.read side size
  set { s with cursor }
  return bs

def word : Walk Word := do
  let w ← Word.free (littleEndianLane (← read .front 8) 0)
  modify fun t => { t with front := t.front.push w }
  return w

def next : Walk Val := do return .fromLimbs #v[← word, ← word, ← word]

def observe (v : Val) : Walk Unit := do
  let s ← get
  set { s with sponge := ← s.sponge.absorb v 1 }

def nextScalar : Walk Val := do
  let v ← next
  observe v
  return v

def nextDigest : Walk Digest := do
  let d := #v[← word, ← word, ← word, ← word]
  observe (.fromLimbs #v[d[0], d[1], 0])
  observe (.fromLimbs #v[d[2], d[3], 0])
  return d

def sample : Walk Val := do
  let s ← get
  let (x, sponge) ← s.sponge.sample
  set { s with sponge }
  return x

def samples (n : Nat) : Walk (List Val) := (List.range n).mapM fun _ => sample
def nextScalars (n : Nat) : Walk (List Val) := (List.range n).mapM fun _ => nextScalar

def grindCheck (n : Nat) : Walk Unit := do
  if n = 0 then return
  let nonce ← next
  let s ← get
  let (w, sponge) ← s.sponge.absorbNonce nonce
  set { s with sponge }
  discard <| bits w n

def sumcheckRoundPoly (count : Nat) (claim : Val) (eqFactor : Option Val) : Walk (List Val) := do
  match eqFactor with
  | none =>
    let c ← nextScalar
    let tail ← nextScalars (count - 2)
    let sum ← liftM (tail.foldlM Val.add (.constant 0))
    return c :: (← claim.add sum) :: tail
  | some r =>
    let tail ← nextScalars (count - 1)
    let sum ← liftM (tail.foldlM Val.add (.constant 0))
    return (← claim.add (← r.mul sum)) :: tail

def finish : Walk Bool := do return (← get).cursor.finish

end Transcript

def polyEval (cs : List Val) (r : Val) : Build Val :=
  cs.reverse.foldlM (fun acc c => do (← acc.mul r).add c) (.constant 0)

def sumcheck (claim : Val) (count : Nat) (equalities : List (Option Val)) : Walk (List Val × Val) := do
  let mut claim := claim
  let mut point := #[]
  for eq in equalities do
    let cs ← Transcript.sumcheckRoundPoly count claim eq
    let r ← Transcript.sample
    point := point.push r
    claim ← polyEval cs r
  return (point.toList, claim)

end Spec.VerifierCircuit
