module

public import LeanPcs.Zk.Simulator
public import LeanPcs.Zk.Masked.Hybrids

/-!
# A coin of the Merkle-lazy game

`simulateQ_coin_run`: a coin of the game, run in the two-oracle random-oracle model by the indifferentiability
simulator (`lazyImpl plainBase`), is a uniform draw that leaves the state as it was.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol
  LeanPcs.Protocol.Compile LeanVM.Protocol.Verifier

/-- A coin of the game in the random-oracle run. -/
theorem simulateQ_coin_run (n : Nat) (σ : RomSim) (cache : RomCache) :
    ((simulateQ (lazyImpl plainBase) (askL (.coin n))).run σ).run cache =
      (fun a ↦ ((a, σ), cache)) <$> ($[0..n] : ProbComp _) := by
  have h : (unifFwdImpl HFS n).run cache =
      (fun x ↦ (x, cache)) <$> ($[0..n] : ProbComp _) := by
    rw [unifFwdImpl, QueryImpl.liftTarget_apply_run]
    rfl
  simp [askL, lazyImpl, plainBase, toRSpec, Common.advImpl2, h]

end LeanPcs.Zk.Masked

end
