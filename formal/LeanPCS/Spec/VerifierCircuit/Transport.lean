module

public import LeanPCS.Spec.Verifier.Transcript

@[expose] public section

namespace LeanPCS.Spec.VerifierCircuit

open Spec.Verifier.Compile

inductive Side where
  | front | back
  deriving DecidableEq

structure Cursor where
  proof : Bytes
  exhausted : Bool := false
  deriving DecidableEq

def Side.take : Side → Nat → Bytes → Option (Bytes × Bytes)
  | .front => takeBytes
  | .back => takeBytesBack

/-- A short read supplies zero hints and latches exhaustion. -/
def Cursor.read (s : Cursor) (side : Side) (size : Nat) : Bytes × Cursor :=
  match side.take size s.proof with
  | some (token, rest) => (token, { s with proof := rest })
  | none => (List.replicate size 0, { s with exhausted := true })

def Cursor.finish (s : Cursor) : Bool := !s.exhausted && s.proof.isEmpty

/-- Tokens in read order. The Merkle reader consumes each row and sibling from the back. -/
structure Token where
  side : Side
  bytes : Bytes

def Token.put (t : Token) (rest : Bytes) : Bytes :=
  match t.side with
  | .front => t.bytes ++ rest
  | .back => rest ++ t.bytes

def serializeTokens (ts : List Token) : Bytes := ts.foldr Token.put []

def readTokens : List Token → Cursor → Bool
  | [], s => s.finish
  | t :: ts, s =>
    let (bytes, s) := s.read t.side t.bytes.length
    bytes == t.bytes && readTokens ts s

end LeanPCS.Spec.VerifierCircuit
