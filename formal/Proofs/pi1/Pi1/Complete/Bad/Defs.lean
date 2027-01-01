-- New here: the honest run's trace, commitments and bus draw, at a function.
module

public import Pi1.Complete.Staged
public import Pi1.Complete.Core
public import Pi1.Complete.Core.Rel.Statement

/-!
# The honest run's bus draw, at a function

At a function `g` (the permutation as the run reads it), the honest run of a deployment and a choice: its trace
(`traceAt`), `C1`'s and the setup's commitments and the seed (`startAt`), and, after `C1`'s commitment, the writer up
to the bus draw (`frontA`) and the bus's four challenges (`busAt`: `c` with `α = c, c², c⁴, c⁸`, `β`, `γ`, Flock's
first eq coordinate).

The bus draw is degenerate (`Glue.BadBetaAt`) when `β` makes a pulled tuple's fingerprint, or the initial state's,
vanish (`Core.BadBeta` of the honest trace, at most `|pulled| + 1` values of `β` for given `α`, `Core.badBeta_card`).
It is decided by the answer of the permutation's call on a single block: the bus draw hashes the state, the six
counts and `C1`'s root (`40 + 24 + 40 = 104` bytes), below the sponge's `136`-byte rate.
-/

@[expose] public section

namespace Pi1.Complete.Bad

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization Spec Spec.Pi1 Spec.Pi1.Prover
  Spec.KeccakVm Security.Pi1

/-- The honest trace of a choice at a deployment. -/
def traceAt (deployment : Deployment) (choice : CompletenessChoice) : Option Trace :=
  traceOf deployment.shape deployment.program choice.publicInput choice.witness

/-- `C1`'s, the setup's commitments and the seed at `g`. -/
def startAt (g : KeccakState → KeccakState) (deployment : Deployment) (choice : CompletenessChoice) (trace : Trace) :
    Option (Spec.LeanPcs.Prover.Committed (c1Shape trace.shape) × Spec.LeanPcs.Commitment × Bytes) :=
  match Id.run (Spec.LeanPcs.Prover.commit (M := Id) g (c1Shape trace.shape) (c1Words trace (qflockOf trace))),
      Id.run (Spec.LeanPcs.Prover.commit (M := Id) g (setupShape deployment.shape)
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
  pure (trace, (Id.run ((frontA (m := Id) (fun x ↦ pure (g x)) trace c1.commitment).run
    (KeccakChannel.writer seed))).1)

end Pi1.Complete.Bad

end
