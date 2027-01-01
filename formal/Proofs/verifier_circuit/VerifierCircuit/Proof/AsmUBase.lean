module

public import LeanPCS.Spec.VerifierCircuit.Universal.Walk
public import VerifierCircuit.Statement

/-! # The recordings of the universal circuit

The front recording of the walk of a range, the recording of WHIR on the pool of hash units and their encoding.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.LeanIsa (LeanIsaProgram bytecodeWords)
open LeanPCS.Security.Middle (Input digest)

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
def recordedFrontU (l : Spec.Verifier.Layout) (r : Universal.Range) (code : List K) (i : Input) (u : Bytes)
    (f : FrontTraceU) : Prop :=
  ((do let ws ← publicWords i
       let t ← Transcript.new u (Spec.Verifier.fiatShamirIv code) ws
       (Universal.walk l r ws).run t : Build _).run {}) = some ((f.result,f.transcript),f.builder)

/-- The recording of WHIR on the pool of hash units after the front gives the trace `o`. -/
def recordedOpeningU (f : FrontTraceU) (o : OpeningTraceU) : Prop :=
  ((Universal.Whir.verifyWhir Universal.Merkle.openings f.result.opening).run f.transcript).run f.builder =
    some (((o.folds,o.pool),o.transcript),o.builder)

/-- The encoding that `Universal.run` returns for the two recordings. -/
def encodedU (f : FrontTraceU) (o : OpeningTraceU) : Universal.PoolEncoding :=
  ⟨⟨⟨o.builder.finishWithWires.wires,o.transcript.front,#[],f.result.bytecodePoint,f.result.bytecodeValue⟩,
    o.transcript.units⟩,o.pool⟩

/-- The text of `Security.Middle.fits`. `SizesUAnnouncedHonestForward` reads this name; the gate merges the
two. -/
def fitsCapacity (p : LeanIsaProgram) (cap : Nat) (u : Bytes) : Bool :=
  match Spec.Verifier.announcedLayoutAndRate (bytecodeWords p) u with
  | some (layout,_) => decide (layout.stackLog ≤ cap)
  | none => false

end VerifierCircuit.Proof
