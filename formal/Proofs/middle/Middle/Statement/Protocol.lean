module

public import Middle.Statement.Verifier
public import VerifierCircuit.Statement

/-!
# M as a protocol

`protocolOf` is M's verifier as a `Security.Middle.Protocol`, made of the parts of the specification, with a given
prover. Its cells are those of the circuit and its statement is the circuit's. Its IV is the chain's state after
`ivInput` (`Setup::new`). At a root of `F` its setup is `Setup.new` at the root's bytes. Its fixed table is the
setup's words at the reference root `refRoot`, which are the same at each root. Its two readings are the verifier
reading and the run of the recorded graph at the setup's layout, each with three claims as a vector (`toClaims`). With
no setup, both readings reject.
-/

open LeanPCS

@[expose] public section

namespace Middle.Statement

open Spec Spec.Middle Security Security.Middle
open LeanPCS.Spec.VerifierCircuit (Circuit)
open LeanPCS.Spec.LeanIsa (LeanIsaProgram)

/-- The reference root of `F`. -/
def refRoot : Root := ⟨Vector.replicate 5 0⟩

/-- A reading's claims as a vector, if there are three. -/
def toClaims (claims : List Bytes) : Option (Vector Bytes 3) :=
  if h : claims.length = 3 then some ⟨claims.toArray, by simpa using h⟩ else none

/-- **M as a protocol** for the program `p` with the capacity `cap`, the circuit `c`, the serializer of its cells, the
bytecode and the shape's bytes of its setup, and the prover `prove`. -/
def protocolOf (p : LeanIsaProgram) (cap : Security.Middle.Capacity) (c : Circuit)
    (serialize : Array UInt64 → Option (Bytes × Spec.Verifier.BytecodeClaim)) (bytecode : List UInt64)
    (shape : Bytes) (prove : Perm → Perm → Bytes → Root → Input → Bytes → Rpm.Comp (Option Security.Middle.Proof)) :
    Protocol where
  program := p
  capacity := cap
  fixedShape := match Setup.new c bytecode shape (Spec.LeanPcs.digestBytes refRoot.root) with
    | some s => stackShape s.layout f
    | none => ⟨0, Spec.Frame.logInvRate⟩
  fixedWords := Vector.ofFn fun x ↦
    ((Setup.new c bytecode shape (Spec.LeanPcs.digestBytes refRoot.root)).map (·.fixed.getD x 0)).getD 0
  Cells := Array UInt64
  satisfied := VerifierCircuit.Statement.satisfied p c
  serialize := serialize
  ivWith fs _ _ root := Spec.Chain.chainStateWith fs (ivInput c shape root)
  reduce r fs iv root i stream :=
    match Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) with
    | some s => (·.bind toClaims) <$> match r with
      | .verifier => claimsWith fs s.layout iv i.toList stream
      | .recorded => (Spec.Inner.record s.layout).runWith fs iv i.toList stream
    | none => pure none
  prove := prove

end Middle.Statement

end
