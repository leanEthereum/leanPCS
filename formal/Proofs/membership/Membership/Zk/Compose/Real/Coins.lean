-- New here: the model's coins at a fixed permutation, and the masks' couplings there.
module

public import Membership.Zk.Compose.Real.Report
public import Membership.Zk.Compose.Coupling.Deployed

/-!
# The coins at a fixed permutation

At a permutation fixed from the start, a coin computation of the model is its `ProbComp` (`atPerm_liftCoins`), so two
with the same law (`Rpm.Coins.ZSameLaw`) have one distribution there and are coupled with equal outputs
(`relTriple_liftCoins_of_sameLaw`). For `W`'s and `T`'s masks (`wTable_sameLaw_deployed`, `tTable_sameLaw`): the
deployed prover's tables and the masked prover's tables read from a uniform table are coupled equal
(`wTables_coupled`, `tTables_coupled`). Pieces of `ProverCoupling`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Membership.Zk.Compose

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked Spec.Membership

/-- **A coin computation at a fixed permutation is its `ProbComp`.** -/
theorem atPerm_liftCoins (σ : Equiv.Perm KeccakState) {α : Type} (c : Rpm.Coins α) :
    atPerm σ (Rpm.liftCoins c) = c.toProbComp := by
  induction c with
  | pure a => exact atPerm_pure σ a
  | query n k ih =>
    have e : Rpm.liftCoins (Rpm.Free.query n k) =
        Rpm.Free.ask (Rpm.Query.coin n) >>= fun i ↦ Rpm.liftCoins (k i) := by
      simp only [Rpm.liftCoins, Rpm.Free.interp_query, Rpm.Free.bind_def]
    rw [e, atPerm_bind, Rpm.Coins.toProbComp_query]
    refine congrArg₂ (· >>= ·) ?_ (funext ih)
    show simulateQ (Common.fixedPermutationOracles σ) (Rpm.toOracleComp (Rpm.Free.ask (Rpm.Query.coin n))) = _
    rw [Rpm.toOracleComp_ask]
    simp [Rpm.askOracle, Common.fixedPermutationOracles]
    rfl

/-- **Coins of one law are coupled with equal outputs** at a fixed permutation. -/
theorem relTriple_liftCoins_of_sameLaw (σ : Equiv.Perm KeccakState) {α : Type} {c d : Rpm.Coins α}
    (h : c.ZSameLaw d) : RelTriple (atPerm σ (Rpm.liftCoins c)) (atPerm σ (Rpm.liftCoins d)) (EqRel α) := by
  rw [atPerm_liftCoins, atPerm_liftCoins]
  exact relTriple_eqRel_of_evalDistEq (EvalDistEq.of_forall_prEvent_eq fun p ↦ by
    rw [Rpm.prEvent_toProbComp, Rpm.prEvent_toProbComp, h p])

/-- **`W`'s tables**: the deployed prover's (its mask runs drawn, `wTable` of the data and of them) and the masked
prover's (`wTable` of the data and of the masks read from a uniform table) are coupled equal at a fixed permutation. -/
theorem wTables_coupled (σ : Equiv.Perm KeccakState) (data : Array K) :
    RelTriple
      (atPerm σ (Rpm.liftCoins ((fun mk : Array (Array K) × Array (Array K) ↦
          wTable (wDataVars + 2) data (mk.1.getD · #[]) (mk.2.getD · #[])) <$>
        wMasksWith (fun _ count ↦ draws count uniformWord) (wDataVars + 2))))
      (atPerm σ (Rpm.liftCoins ((fun masks : Vector K (2 ^ (wDataVars + 2)) ↦
          wTable (wDataVars + 2) data (wMaskLow (wDataVars + 2) masks.toArray)
            (wMaskHigh (wDataVars + 2) masks.toArray)) <$> uniformTable (wDataVars + 2))))
      (EqRel _) :=
  relTriple_liftCoins_of_sameLaw σ (wTable_sameLaw_deployed data)

/-- **`T`'s tables**, likewise (`tTable_sameLaw`). -/
theorem tTables_coupled (σ : Equiv.Perm KeccakState) (dt : TData) :
    RelTriple
      (atPerm σ (Rpm.liftCoins ((fun a : Array (Array K) ↦
          tTable tKernel dt fun lane c ↦ a.getD (lane * (2 ^ kernelBits tKernel / maskChunk tKernel) + c) #[]) <$>
        tMasksWith (fun _ count ↦ draws count uniformWord) tKernel)))
      (atPerm σ (Rpm.liftCoins ((fun masks : Vector K (2 ^ (tDataVars + 2)) ↦
          tTable tKernel dt (tMaskWords tKernel masks.toArray)) <$> uniformTable (tDataVars + 2))))
      (EqRel _) :=
  relTriple_liftCoins_of_sameLaw σ (tTable_sameLaw dt)

/-- info: 'Membership.Zk.Compose.wTables_coupled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wTables_coupled

/-- info: 'Membership.Zk.Compose.tTables_coupled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tTables_coupled

end Membership.Zk.Compose

end
