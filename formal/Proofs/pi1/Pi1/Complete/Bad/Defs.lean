-- New here: π1's degenerate challenges, at a function.
module

public import Pi1.Complete.Staged
public import Pi1.Complete.Core
public import Pi1.Complete.Core.Rel.Statement

/-!
# π1's degenerate challenges

At a function `g` (the permutation as the run reads it), the honest run of a deployment and a choice draws, after
`C1`'s commitment, the bus's four challenges (`busAt`: `c` with `α = c, c², c⁴, c⁸`, `β`, `γ`, Flock's first eq
coordinate), and after `C2`'s commitment the point's five (`pointAt`: `t` and the ring map's `f_0 … f_3`). The
challenges are **degenerate** (`Degenerate tBad`) when

* `β` makes a pulled tuple's fingerprint, or the initial state's, vanish (`BadBetaAt`: fork R's `Core.BadBeta` of
  the honest trace, at most `|pulled| + 1` values of `β` for given `α`, `Core.badBeta_card`), or
* `t` is degenerate for the deployment's shape (`BadTAt tBad`: `tBad shape t`; the quotient identities need none,
  fork R3, so `tBad` may be empty; fork R's `BadT` and R3's restricted one are instances).

Each is decided by the answer of the permutation's call on a single block: the bus draw hashes the state, the six
counts, `C1`'s root and its out-of-domain answer (`32 + 24 + 40 + 24 = 120` bytes), the point draw the state, `C2`'s
root and its answer (`96` bytes), both below Keccak-256's `136`-byte rate.
-/

@[expose] public section

namespace Pi1.Complete.Bad

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1

/-- The honest trace of a choice at a deployment. -/
def traceAt (deployment : Deployment) (choice : CompletenessChoice) : Option Trace :=
  traceOf deployment.shape deployment.program choice.publicInput choice.witness

/-- **The writer up to the bus draw** (`front`'s first steps): the six row counts, `C1`'s root and out-of-domain
answer, then the wide draw of four challenges. -/
def busDrawW {m : Type → Type} [Monad m] (fs : KeccakState → m KeccakState) (trace : Trace)
    (c1 : LeanPcs.Commitment) : WriterM m (List E) := do
  for rows in trace.shape.tableRows do sendInteger rows 4
  sendRoot (LeanPcs.digestBytes c1.root)
  send c1.oodValue
  sampleWideW fs 4

/-- `C1`'s, the setup's commitments and the seed at `g`. -/
def startAt (g : KeccakState → KeccakState) (deployment : Deployment) (choice : CompletenessChoice) (trace : Trace) :
    Option (LeanPcs.Prover.Committed (c1Shape trace.shape) × LeanPcs.Commitment × Bytes) :=
  match Id.run (LeanPcs.Prover.commit (M := Id) g (c1Shape trace.shape) (c1Words trace (qflockOf trace))),
      Id.run (LeanPcs.Prover.commit (M := Id) g (setupShape deployment.shape)
        (setupWords deployment.program deployment.shape)) with
  | some c1, some f =>
    some (c1, f.commitment, Id.run (seedOf (m := Id) (fun x ↦ pure (g x)) deployment.shape deployment.programIv
      choice.publicInput f.commitment))
  | _, _ => none

/-- **The honest run's bus draw at `g`**: the trace and the four challenges. -/
def busAt (g : KeccakState → KeccakState) (deployment : Deployment) (choice : CompletenessChoice) :
    Option (Trace × List E) := do
  let trace ← traceAt deployment choice
  let (c1, _, seed) ← startAt g deployment choice trace
  pure (trace, (Id.run ((busDrawW (m := Id) (fun x ↦ pure (g x)) trace c1.commitment).run
    (KeccakChannel.writer seed))).1)

/-- **The honest run's point draw at `g`**: after the writer before `C2`'s commitment (`front`), `C2`'s commitment,
its root and out-of-domain answer, the wide draw's first challenge `t`. -/
def pointAt (g : KeccakState → KeccakState) (deployment : Deployment) (choice : CompletenessChoice) : Option E := do
  let trace ← traceAt deployment choice
  let (c1, _, seed) ← startAt g deployment choice trace
  let r := Id.run ((front (m := Id) (fun x ↦ pure (g x)) deployment.shape deployment.program trace (qflockOf trace)
    c1.commitment).run (KeccakChannel.writer seed))
  let (c2, _, _) ← r.1
  let c2c ← Id.run (LeanPcs.Prover.commit (M := Id) g (c2Shape deployment.shape c2) (c2Vector deployment.shape c2))
  let draw : WriterM Id (List E) := do
    sendRoot (LeanPcs.digestBytes c2c.commitment.root)
    send c2c.commitment.oodValue
    sampleWideW (fun x ↦ pure (g x)) 5
  pure ((Id.run (draw.run r.2)).1.getD 0 0)

/-- **A degenerate `β`** at `g`: a pulled tuple's fingerprint, or the initial state's, vanishes at the bus's `α`,
`β` (`Core.BadBeta` of the honest trace). -/
def BadBetaAt (g : KeccakState → KeccakState) (deployment : Deployment) (choice : CompletenessChoice) : Prop :=
  ∃ trace bus, busAt g deployment choice = some (trace, bus) ∧
    Core.BadBeta trace deployment.program (busSquares (bus.getD 0 0) 4) (bus.getD 1 0)

/-- **A degenerate `t`** at `g`, for a predicate `tBad` of the deployment's shape. -/
def BadTAt (tBad : Shape → E → Prop) (g : KeccakState → KeccakState) (deployment : Deployment)
    (choice : CompletenessChoice) : Prop :=
  ∃ t, pointAt g deployment choice = some t ∧ tBad deployment.shape t

/-- **π1's degenerate challenges** at `g`: `β` or `t`. -/
def Degenerate (tBad : Shape → E → Prop) (g : KeccakState → KeccakState) (deployment : Deployment)
    (choice : CompletenessChoice) : Prop :=
  BadBetaAt g deployment choice ∨ BadTAt tBad g deployment choice

end Pi1.Complete.Bad

end

