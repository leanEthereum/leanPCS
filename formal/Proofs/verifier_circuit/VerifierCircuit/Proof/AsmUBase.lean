module

public import Spec.VerifierCircuit.Universal.Walk
public import VerifierCircuit.Statement

/-! # The recordings of the universal circuit

The front recording of the walk of a range, the recording of WHIR on the pool of hash units and their encoding.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM (bytecodeWords)
open Security.Pi1 (Input digest)

/-- The result, the transcript and the builder after the walk of a range. -/
structure FrontTraceU where
  result : Universal.WalkResult
  transcript : Transcript
  builder : Builder

/-- The fold challenges, the closed pool, the transcript and the builder after WHIR. -/
structure OpeningTraceU where
  folds : List Val
  pool : Universal.Merkle.Pool
  transcript : Transcript
  builder : Builder

/-- The recording of the public words, the transcript seed and the walk of the range `r` gives the trace `f`. -/
def recordedFrontU (l : LeanVM.Protocol.Verifier.Layout) (r : Universal.Range) (code : List K) (i : Input) (u : Bytes)
    (f : FrontTraceU) : Prop :=
  ((do let ws ← publicWords i
       let t ← Transcript.new u (LeanVM.Protocol.Verifier.fiatShamirIv code) ws
       (Universal.walk l r ws).run t : Build _).run {}) = some ((f.result,f.transcript),f.builder)

/-- The recording of WHIR on the pool of hash units after the front gives the trace `o`. -/
def recordedOpeningU (f : FrontTraceU) (o : OpeningTraceU) : Prop :=
  ((Universal.Whir.verifyWhir Universal.Merkle.openings f.result.opening).run f.transcript).run f.builder =
    some (((o.folds,o.pool),o.transcript),o.builder)

/-- The encoding that `Universal.run` returns for the two recordings. -/
def encodedU (f : FrontTraceU) (o : OpeningTraceU) : Universal.PoolEncoding :=
  ⟨⟨⟨o.builder.finishWithWires.wires,o.transcript.front,#[],f.result.bytecodePoint,f.result.bytecodeValue⟩,
    o.transcript.units⟩,o.pool⟩

/-- The text of `Security.Pi1.fits`. `SizesUAnnouncedHonestForward` reads this name; the gate merges the
two. -/
def fitsCapacity (p : LeanIsaProgram) (cap : Nat) (u : Bytes) : Bool :=
  match LeanVM.Protocol.Verifier.announcedLayoutAndRate (bytecodeWords p) u with
  | some (layout,_) => decide (layout.stackLog ≤ cap)
  | none => false

end VerifierCircuit.Proof
