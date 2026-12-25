module

public import LeanPcs.Zk.Hybrids

/-!
# Coins of VCVio as the statement's

`Rpm.Coins.ofProbComp`: a computation of VCVio's coins as one of the statement's coins, the inverse
of `Rpm.Coins.toProbComp`; and a coin of the Merkle-lazy game in the random-oracle run
(`simulateQ_coin_run`). leanPCS's simulator is `IdealWorld.lean`'s.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Rpm

/-- **A computation of VCVio's coins as one of the statement's**: each uniform draw of
`Fin (n + 1)` a coin of `n`, the inverse of `Coins.toProbComp`. -/
def Coins.ofProbComp {α : Type} : ProbComp α → Coins α
  | .pure a => .pure a
  | .liftBind n k => .query n fun r ↦ Coins.ofProbComp (k r)

@[simp] theorem Coins.toProbComp_ofProbComp {α : Type} (oa : ProbComp α) :
    (Coins.ofProbComp oa).toProbComp = oa := by
  induction oa with
  | pure a => rfl
  | liftBind n k ih =>
    simp only [Coins.ofProbComp, Coins.toProbComp, Free.interp_query] at ih ⊢
    simp only [ih]
    rfl

end Rpm

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier

/-- A coin of the game in the random-oracle run. -/
theorem simulateQ_coin_run (n : Nat) (σ : RomSim) (cache : RomCache) :
    ((simulateQ (lazyImpl plainBase) (askL (.coin n))).run σ).run cache =
      (fun a ↦ ((a, σ), cache)) <$> ($[0..n] : ProbComp _) := by
  have h : (unifFwdImpl HFS n).run cache =
      (fun x ↦ (x, cache)) <$> ($[0..n] : ProbComp _) := by
    rw [unifFwdImpl, QueryImpl.liftTarget_apply_run]
    rfl
  simp [askL, lazyImpl, plainBase, toRSpec, Common.advImpl2, h]

end LeanPcs.Zk

end
