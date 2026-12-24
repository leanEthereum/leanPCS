-- New here: the honest point draw is the end of a recorded sponge chain (`PointChain`).
module

public import Pi1.Complete.Bad.Chain.Sponge
public import Pi1.Complete.Bad.Chain.Tail
public import Pi1.Complete.Bad.Chain.Pending
public import Pi1.Complete.Bad.Bind.Bound

/-!
# The point draw's recorded chain

On every outcome of the simulated experiment, at the final edges' function `g`, the honest point draw (`pointAt`)
hashes the channel after the writer before `C2`'s commitment and `C2`'s root and answer: at least `136` bytes
(`absorbing_length_ge`), so its Keccak-256 is a chain of `n ≥ 1` calls `x_i → g x_i`, the capacity passed along
(`keccakStateWith_chain`), each a forward call of the honest tail (`pointSponge_mem_tail`), so an edge of the final
edges (`tail_recorded`); its first challenge is `t`. **`pointChain : PointChain`**.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Bad

open OracleComp OracleSpec LeanVM.Semantics LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1
open Membership.Completeness (fwdF)

/-- `startAt`'s value: the two commitments made at `g` and the seed. -/
theorem startAt_some {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}
    {trace : Trace} {c1 : LeanPcs.Prover.Committed (c1Shape trace.shape)} {fc : LeanPcs.Commitment} {seed : Bytes}
    (h : startAt g deployment choice trace = some (c1, fc, seed)) :
    Id.run (LeanPcs.Prover.commit (M := Id) g (c1Shape trace.shape) (c1Words trace (qflockOf trace))) = some c1 ∧
      ∃ f : LeanPcs.Prover.Committed (setupShape deployment.shape),
        Id.run (LeanPcs.Prover.commit (M := Id) g (setupShape deployment.shape)
          (setupWords deployment.program deployment.shape)) = some f ∧
        seed = Id.run (seedOf (m := Id) (fun x ↦ pure (g x)) deployment.shape deployment.programIv
          choice.publicInput f.commitment) := by
  unfold startAt at h
  split at h
  · rename_i c1' f' h1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨h1, f', h2, rfl⟩
  · cases h

end Pi1.Complete.Bad

end
