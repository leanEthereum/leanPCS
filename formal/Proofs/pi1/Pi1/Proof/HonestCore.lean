module

public import Pi1.Proof.HonestStream
public import Pi1.Proof.Parts.Copy

/-!
# The honest run at a function

At a permutation `g` (a function, in `Id`) the honest prover's run is a value. Its `α` (`alphaAt`) is drawn after
`C1`'s root and the bytecode's point and value. The poles of the setup (`poles`) are the tags of the positions and of
the shuffle's rows, which hold every `σ`, `ord` and denominator of the copy argument. Off the poles, the verifier at
`g` reads on the honest stream the claims on `C1`, `C2` and `F` at their committed words (`claimOn`, **`CoreFacts`**).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1 Pi1.Statement
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit (Circuit)
open Security.Pi1 (Input Root)

/-- The permutation `g` in `Id`. -/
abbrev permOf (g : KeccakState → KeccakState) : KeccakState → Id KeccakState := fun x ↦ pure (g x)

/-- **The poles** of a layout, the tags of the positions and of the shuffle's rows. -/
def poles (L : Layout) : Finset E :=
  (positions L ∪ Finset.Ico L.records.offset (L.records.offset + 2 ^ L.records.vars)).image fun k ↦ ofK (tag k)

/-- **`α` of the honest run** at `g`, the first challenge after `C1`'s root and the bytecode's point and value. -/
def alphaAt (g : KeccakState → KeccakState) (s : Setup) (c : Circuit) (w : Array UInt64) (iv publicInput : Bytes) : E :=
  ((Id.run (frontWith (permOf g) (permOf g) s c w iv publicInput)).map fun r ↦ r.2.1.getD 0 0).getD 0

/-- **A claim on a commitment** at a point has the root's two scalars, the point, and the words' value there. -/
def claimOn {shape : Spec.LeanPcs.Shape} (com : Spec.LeanPcs.Prover.Committed shape) (point : List E) : Claim E :=
  ⟨rootHalves (Spec.LeanPcs.digestBytes com.commitment.root), point,
    LeanVM.Protocol.Verifier.multilinearEval (com.words.toList.map ofK) point⟩

/-- **The honest run at a function.** At every permutation `g`, for the setup of the circuit at a root of `F` and a
witness of the circuit for the input, if the honest `α` at `g` is not a pole, the stream is made, and the verifier at
`g` reads on it one claim on each of `C1`, `C2` and `F` at one point, each at its committed words. -/
def CoreFacts (p : LeanVM.Semantics.LeanIsaProgram) (c : Circuit) (bytecode : List UInt64) (shape : Bytes) : Prop :=
  ∀ (g : KeccakState → KeccakState) (root : Root) (s : Setup) (iv : Bytes) (i : Input) (w : Array UInt64),
    Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root) = some s →
    VerifierCircuit.Statement.satisfied p c i w →
    alphaAt g s c w iv i.toList ∉ poles s.layout →
    ∃ stream first second, Id.run (streamWith (permOf g) (permOf g) s c w iv i.toList) = some (stream, first, second) ∧
      ∃ r : List E, ∀ fixed : Spec.LeanPcs.Prover.Committed (stackShape s.layout f),
        fixed.words = stackVector _ (s.fixed.getD · 0) → fixed.commitment = root →
        Id.run (claimsOf (permOf g) s.layout iv i.toList stream) =
          some [claimOn first (r.take (s.layout.stacks.getD c1 0)), claimOn second (r.take (s.layout.stacks.getD c2 0)),
            claimOn fixed (r.take (s.layout.stacks.getD f 0))]

end Pi1.Proof.Honest

end
