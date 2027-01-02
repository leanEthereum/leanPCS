-- New here: the honest run's commitments and seed at a function.
module

public import Pi1.Complete.Bad.Chain.Sponge
public import Pi1.Complete.Bad.Chain.Tail
public import Pi1.Complete.Bad.Chain.Pending
public import Pi1.Complete.Bad.Bind.Bound

/-!
# The honest run's start at a function

**`startAt_some`**: `startAt`'s value is `C1`'s and the setup's commitments made at `g`, and the seed.
-/

@[expose] public section

namespace Pi1.Complete.Bad

open OracleComp OracleSpec LeanVM.Protocol.KeccakHash LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1
open LeanVM.Semantics (KeccakState)
open PcsUse.Honest (fwdF)

/-- `startAt`'s value: the two commitments made at `g` and the seed. -/
theorem startAt_some {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}
    {trace : Trace} {c1 : Spec.LeanPcs.Prover.Committed (c1Shape trace.shape)} {fc : Spec.LeanPcs.Commitment} {seed :
      Bytes}
    (h : startAt g deployment choice trace = some (c1, fc, seed)) :
    Id.run (Spec.LeanPcs.Prover.commit (M := Id) g (c1Shape trace.shape) (c1Words trace (qflockOf trace))) = some c1 ∧
      ∃ f : Spec.LeanPcs.Prover.Committed (setupShape deployment.shape),
        Id.run (Spec.LeanPcs.Prover.commit (M := Id) g (setupShape deployment.shape)
          (setupWords deployment.program deployment.shape)) = some f ∧
        seed = Id.run (seedOf (m := Id) (fun x ↦ pure (g x)) deployment.shape deployment.programIv
          choice.publicInput f.commitment) := by
  unfold startAt at h
  split at h
  next c1' f' h1 h2 =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨h1, f', h2, rfl⟩
  · cases h

end Pi1.Complete.Bad

end
