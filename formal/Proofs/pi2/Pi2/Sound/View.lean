module

public import Pi2.Sound.Chals

/-!
# The traced experiment, finer

A traced outcome (`TraceOutcome`) keeps what π2's verifier returned; the soundness proof needs its challenges. At an
instance whose verifier reads three claim hashes (`Shaped`), the verifier is its seed, a chain of hashes, then
arithmetic (`reduceF`, keeping the seed and the chain's rates, `ChainView`), and a finer traced outcome (`OutcomeF`)
reads coarsely as a traced one (`OutcomeF.coarse`).
-/

open LeanPCS

@[expose] public section

open Security

namespace Pi2.Sound

open Spec Spec.Pi2
open LeanPCS.Security.Recursion (Setup)

/-- **An instance of a fold's shape**: three claim hashes read, the fold's, rows of its width. -/
structure Shaped (fold : Fold) (inst : Instance) : Prop where
  hReads : inst.spec.reads = [.hash, .hash, .hash]
  hFold : inst.spec.fold = fold
  hLogRow : inst.spec.logRow = foldLogRow fold

/-- **The verifier's chain**: the seed's message, the seed, the segments, the rates (each hash's whole rate, the next
state its first `40` bytes). -/
structure ChainView where
  seedMsg : Bytes
  seed : Bytes
  segs : List Bytes
  rates : List Bytes

/-- **What the finer check reads**: the verifier's chain (where the claim is π2's), its reduction, the openings'
verdicts. -/
structure ReadsF where
  chain : Option ChainView
  reduced : Option Reduced
  verdicts : Option (List Bool)

/-- The coarse reads. -/
def ReadsF.coarse (r : ReadsF) : Reads := ⟨r.reduced, r.verdicts⟩

/-- **π2's verifier in the model, finer**: the seed, the chain, the reduction read off the rates. -/
def reduceF (fold : Fold) (inst : Instance) (input : Bytes) : Rpm.Comp (Option ChainView × Option Reduced) :=
  match publicInputOf (input.take claimBytesLen) with
  | none => pure (none, none)
  | some publicInput => do
    let seedMsg := fold.name ++ inst.iv ++ input.take claimBytesLen
    let seed ← Spec.Chain.chainStateWith Rpm.queryPermutation seedMsg
    let segs := segs (input.drop claimBytesLen) 0 0 (blocksOf fold)
    let rates ← chainWith Rpm.queryPermutation seed segs
    pure (some ⟨seedMsg, seed, segs, rates⟩,
      verifyCore fold inst.spec (statementWords publicInput) (input.drop claimBytesLen) rates)

/-- **A finer traced outcome**: the setups, the frame, the calls of the setups and the adversary, the finer reads. -/
structure OutcomeF where
  setup : Option Setup
  attempt : Security.Frame.Attempt
  log : Rpm.Log
  reads : Option ReadsF

/-- The coarse traced outcome. -/
def OutcomeF.coarse (o : OutcomeF) : TraceOutcome := ⟨o.setup, o.attempt, o.log, o.reads.map ReadsF.coarse⟩

end Pi2.Sound

end
