-- New here: π1-rec4's deterministic core (`CoreFacts`) from its pieces.
module

public import Pi1.Complete.Glue.Writer
public import Membership.Completeness.Frame

/-!
# The deterministic core from its pieces

**`Bad`**: the honest run's bus draw makes a pulled tuple's fingerprint (or the initial state's) vanish
(`BadBetaAt`), or its point draw `t` is a point of the domain the verifier takes digits of (`BadTAt`), or `y_0(t)` is
`t` or the first coordinate of Flock's point (`BadYAt`).

**`CorePieces`**: the facts the core is assembled from, each another fork's statement (`Defs.lean`): the honest
trace's facts, the relations at `t`, `C2`'s layout and the claims' order, Flock's completeness and Flock's ring
switch read by the batch, the verifier's prefix on the honest stream, the terms read and well placed, the stacks'
sizes.

**`coreFacts_of_pieces`**: `CorePieces → CoreFacts Bad`. Off `Bad` the honest staged prover at `g` reaches its
openings (the trace, the commitments, Flock, `C2`, the verifier's combined claims, the batch: `stages_of_pieces`,
`proveAt_eq`), and on the proof it makes the verifier at `g` reads the stream (`PrefixRun`, then the batch's
`finish_of_reads`), requires only zeros, and returns the openings' claims (`claims_eq`), each well-formed.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1
  Pi1.Complete.Core Pi1.Sound.Code Pi1.Ids Pi1.Complete.Weights

/-! ## The degenerate challenges -/

/-- **A degenerate bus draw**: the honest run's `β` makes a pulled tuple's fingerprint vanish, or the initial
state's. -/
def BadBetaAt (g : KeccakState → KeccakState) (deployment : Deployment) (choice : CompletenessChoice) : Prop :=
  ∃ a : StagesA g deployment choice,
    BadBeta a.trace deployment.program (busSquares (a.bus.getD 0 0) 4) (a.bus.getD 1 0)

/-- **A degenerate point draw**: the honest run's `t` is a point of the domain the verifier takes digits of. -/
def BadTAt (g : KeccakState → KeccakState) (deployment : Deployment) (choice : CompletenessChoice) : Prop :=
  ∃ s : Stages g deployment choice, BadT s.trace.shape (s.pointDraw.getD 0 0)

/-- **A degenerate point draw for the slots**: on the honest run, `y_0(t)` is `t` or the first coordinate of Flock's
point (`Stages.BadY`). -/
def BadYAt (g : KeccakState → KeccakState) (deployment : Deployment) (choice : CompletenessChoice) : Prop :=
  ∃ s : Stages g deployment choice, s.BadY

/-- **The degenerate challenges** of the honest run at `g`. -/
def Bad (g : KeccakState → KeccakState) (deployment : Deployment) (choice : CompletenessChoice) : Prop :=
  BadBetaAt g deployment choice ∨ BadTAt g deployment choice ∨ BadYAt g deployment choice

/-! ## The pieces -/

/-- **`C2`'s layout is the verifier's** (fork D4): on a trace with a reference shape's sizes and heights, the chunks
`c2Of` gives are the verifier's counts'. -/
def C2Layout : Prop :=
  ∀ S ∈ shapes, ∀ (trace : Trace), trace.shape.logMemory = S.logMemory → trace.shape.logBytecode = S.logBytecode →
  trace.shape.heights = S.heights →
  ∀ (program : Spec.KeccakVm.Program) (z : Array K) (alphas : List E) (beta gamma : E) (c2 : C2Data),
    c2Of trace program z alphas beta gamma = some c2 →
      c2.constraintChunks = chunks (constraintCount trace.shape) ∧ c2.leafChunks = Pi1.Ids.leafChunksOf trace.shape

/-- **The honest claims are `C1`'s, `C2`'s and the setup's, in order** (fork P4). -/
def HonestOrder : Prop :=
  ∀ (g : KeccakState → KeccakState) (deployment : Deployment), deployment.shape ∈ shapes →
  ∀ (choice : CompletenessChoice), choice.Valid deployment → ∀ s : Stages g deployment choice,
    s.out.combined.map (·.1) = [.c1, .c2, .setup]

/-- **The pieces of the deterministic core**, each another fork's statement. -/
structure CorePieces : Prop where
  /-- The honest trace's facts (forks TR, TR2, TR3). -/
  traceFacts : ∀ (shape : Shape) (program : Spec.KeccakVm.Program) (publicInput : Bytes)
    (witness : Spec.KeccakVm.Witness) (trace : Trace), KvHolds program publicInput witness →
    Fits shape program witness = true → shape.validate = true →
    traceOf shape program publicInput witness = some trace → TraceFacts trace program publicInput
  /-- The relations at `t` (forks R, R1, R2, R3, R6). -/
  relations : RelationsAtT
  /-- `C2`'s layout (fork D4). -/
  c2Layout : C2Layout
  /-- The claims' order (fork P4). -/
  order : HonestOrder
  /-- Flock's completeness (fork FL2). -/
  flock : FlockComplete
  /-- The verifier's prefix on the honest stream. -/
  prefixRun : PrefixRun
  /-- The batch reads Flock's ring switch (fork FL3). -/
  ring : RingReads
  /-- The batch reads the terms of the relations at `t` (forks D3, D4). -/
  terms : TermsRead
  /-- The honest claims' terms are well placed (fork D4). -/
  good : TermsGood
  /-- The honest stacks' sizes (fork D4). -/
  sizes : StackSizes

end Pi1.Complete.Glue

end
