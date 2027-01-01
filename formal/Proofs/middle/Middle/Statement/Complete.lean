module

public import Middle.Statement.Verifier
public import LeanPCS.Spec.Middle.Prover
public import LeanPCS.Spec.VerifierCircuit.Universal.Walk

/-!
# M's prover

M's prover is the Spec prover (**`IsHonest`**, `honestProve`, `Spec.Middle.Prover.prove`, the transcription of
`crates/leanvm/middle/src/prover.rs`) at the setup of the root and the witness of the verifier circuit's generator at
the range of the capacity (`buildAt`) on the input and the stock proof. Only completeness reads it. The end statement is
`Security.Middle.Completeness m`.
-/

open LeanPCS

@[expose] public section

namespace Middle.Statement

open Spec Spec.Middle Security Security.Middle
open LeanPCS.Spec.VerifierCircuit (Circuit)

/-- The verifier circuit's generator at the range of the capacity `cap`: the circuit and a witness for the input and
the stock proof, or none. -/
def buildAt (code : List Spec.Field.K) (cap : Capacity) (i : Input) (u : Bytes) : Option (Circuit × Array UInt64) := do
  Spec.VerifierCircuit.Universal.build code (← Spec.VerifierCircuit.Universal.Range.ofCapacity code cap) i u

/-- **M's prover** with the circuit `c`, the bytecode and the shape's bytes of its setup. It makes the setup at the root
of `F`, takes the witness of the verifier circuit's generator at the capacity `cap` on the input and the stock proof,
and runs the Spec prover (`Spec.Middle.Prover.prove`, the transcription of `crates/leanvm/middle/src/prover.rs`). Its
chain runs over `fs`, its commitments and openings over `π`. -/
def honestProve {M : Type → Type} [Monad M] (p : LeanIsa.LeanIsaProgram) (cap : Capacity)
    (c : Circuit) (bytecode : List UInt64) (shape : Bytes) (fs π : Spec.Keccak.KeccakState → M Spec.Keccak.KeccakState)
    (iv : Bytes) (root : Root) (i : Input) (u : Bytes) : M (Option Proof) := do
  let some s := Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) | pure none
  let some (_, w) := buildAt (LeanIsa.bytecodeWords p) cap i u | pure none
  let some (stream, openings) ← Prover.prove fs π s c w iv i.toList | pure none
  pure (some ⟨stream, openings⟩)

/-- **M's prover is the Spec prover** at the capacity `cap`. -/
def IsHonest (m : Protocol) (cap : Capacity) (c : Circuit) (bytecode : List UInt64) (shape : Bytes) : Prop :=
  m.prove = honestProve m.program cap c bytecode shape

end Middle.Statement

end
