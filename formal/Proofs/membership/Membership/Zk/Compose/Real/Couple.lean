-- New here: the reporting prover's tables drawn from uniform tables, at a fixed permutation.
module

public import Membership.Zk.Compose.Real.Pure

/-!
# The deployed prover's tables from uniform tables

At a permutation fixed from the start, the reporting deployed prover (`deployedF`) has the law of the same prover whose
tables of `W` and `T` are drawn from uniform tables as the masked prover's are (`unifWTbl`, `unifTTbl`):
`deployedF_relTriple_unif`, from `relTriple_proveCellsHFG` (the program respects tables coupled equal) and
`wTables_coupled`, `tTables_coupled`. What is left of `ProverCoupling` is then `UnifCoupling`: that prover against the
masked prover, both on uniform tables.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace Membership.Zk.Compose

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked LeanPcs.Prover Spec.Membership
open LeanVM.Prover (grindTries)

/-- **The program respects coupled tables**: the reporting prover with two table draws coupled equal at every data
has one law. -/
theorem relTriple_proveCellsHFG (H : List UInt8 → ProbComp Digest320) (π : KeccakState → ProbComp KeccakState)
    (draw : UInt64 → Nat → ProbComp (List K)) {w₁ w₂ : Array K → ProbComp (Array K)}
    {t₁ t₂ : TData → ProbComp (Array K)} (hw : ∀ d, RelTriple (w₁ d) (w₂ d) (EqRel _))
    (ht : ∀ d, RelTriple (t₁ d) (t₂ d) (EqRel _)) (mv : Nat) (index : Index) (statement : Statement)
    (cells : Array K) :
    RelTriple (proveCellsHFG H π draw w₁ t₁ mv index statement cells)
      (proveCellsHFG H π draw w₂ t₂ mv index statement cells) (EqRel _) := by
  unfold proveCellsHFG
  simp only [map_eq_bind_pure_comp, bind_assoc]
  repeat' (first
    | exact relTriple_refl _
    | (refine relTriple_bind (hw _) fun _ _ h ↦ ?_; cases h)
    | (refine relTriple_bind (ht _) fun _ _ h ↦ ?_; cases h)
    | (refine relTriple_bind (relTriple_refl _) fun _ _ h ↦ ?_; cases h)
    | (split <;> try simp_all only [bind_assoc]))

/-- **`W`'s table from a uniform table**, as the masked prover reads it (`IsWLayout`). -/
noncomputable def unifWTbl (σ : Equiv.Perm KeccakState) (data : Array K) : ProbComp (Array K) :=
  atPerm σ (Rpm.liftCoins ((fun masks : Vector K (2 ^ (wDataVars + 2)) ↦
    wTable (wDataVars + 2) data (wMaskLow (wDataVars + 2) masks.toArray)
      (wMaskHigh (wDataVars + 2) masks.toArray)) <$> uniformTable (wDataVars + 2)))

/-- **`T`'s table from a uniform table** (`IsTLayout`). -/
noncomputable def unifTTbl (σ : Equiv.Perm KeccakState) (data : TData) : ProbComp (Array K) :=
  atPerm σ (Rpm.liftCoins ((fun masks : Vector K (2 ^ (tDataVars + 2)) ↦
    tTable tKernel data (tMaskWords tKernel masks.toArray)) <$> uniformTable (tDataVars + 2)))

/-- At a fixed permutation, lifted coins commute with `map`. -/
theorem atPerm_liftCoins_map (σ : Equiv.Perm KeccakState) {α β : Type} (f : α → β) (c : Rpm.Coins α) :
    atPerm σ (Rpm.liftCoins (f <$> c)) = f <$> atPerm σ (Rpm.liftCoins c) := by
  rw [liftCoins_map, atPerm_map]

/-- **At a fixed permutation, the reporting deployed prover has the law of its form on uniform tables.** -/
theorem deployedF_relTriple_unif (σ : Equiv.Perm KeccakState) (st : Statement) (w : Witness) :
    RelTriple (atPerm σ (deployedF st w))
      (proveCellsHFG (fun x ↦ pure (LeanPcs.shake256_320With (M := Id) (fun y ↦ σ y) x).run) (fun x ↦ pure (σ x))
        (fun s c ↦ atPerm σ (Security.Membership.uniformDraw s c)) (unifWTbl σ) (unifTTbl σ) deployedIndex.vars
        deployedIndex st (cells deployedIndex.circuit w)) (EqRel _) := by
  rw [atPerm_deployedF]
  unfold proveCellsHF proveCellsHFAt
  refine relTriple_proveCellsHFG _ _ _ (fun d ↦ ?_) (fun d ↦ ?_) _ _ _ _
  · unfold deployedWTbl unifWTbl
    rw [wMasksWith_atPerm, ← atPerm_liftCoins_map]
    exact wTables_coupled σ d
  · unfold deployedTTbl unifTTbl
    rw [tMasksWith_atPerm, ← atPerm_liftCoins_map]
    exact tTables_coupled σ d

/-! ## Pieces of `UnifCoupling` -/

/-- The masked prover's two tables are two uniform tables drawn in turn. -/
theorem atPerm_draws_two (σ : Equiv.Perm KeccakState) {α : Type} (c : Rpm.Coins α) :
    atPerm σ (Rpm.liftCoins (draws 2 c)) =
      atPerm σ (Rpm.liftCoins c) >>= fun a ↦ atPerm σ (Rpm.liftCoins c) >>= fun b ↦ pure [a, b] := by
  rw [atPerm_liftCoins, atPerm_liftCoins]
  simp [draws, List.replicate, List.mapM_cons, Rpm.Coins.toProbComp, Rpm.Free.interp_bind]

/-- **The deployed prover on uniform tables against the masked prover**, what is left of `ProverCoupling`: at every
permutation fixed from the start, the reporting deployed prover with its tables drawn from uniform tables
(`unifWTbl`, `unifTTbl`) and `hybW1`'s masked prover are coupled so that the masked one makes the deployed one's proof
off the reported runs. Both draw their masks as uniform tables; the masked prover draws two a commitment, the
deployed one one. -/
def UnifCoupling : Prop :=
  ∀ (σ : Equiv.Perm KeccakState) (st : Statement) (w : Witness),
    RelTriple
      (proveCellsHFG (fun x ↦ pure (LeanPcs.shake256_320With (M := Id) (fun y ↦ σ y) x).run) (fun x ↦ pure (σ x))
        (fun s c ↦ atPerm σ (Security.Membership.uniformDraw s c)) (unifWTbl σ) (unifTTbl σ) deployedIndex.vars
        deployedIndex st (cells deployedIndex.circuit w))
      (atPerm σ (maskedRpm st w)) fun pb r ↦ pb.2 = true ∨ r = some pb.1

/-- The coupling from uniform tables gives `ProverCoupling`. -/
theorem proverCoupling_of_unif (h : UnifCoupling) : ProverCoupling := fun σ st w ↦
  relTriple_of_evalDistEq_left (evalDistEq_of_relTriple_eqRel (deployedF_relTriple_unif σ st w)) (h σ st w)

/-- **The first step, from the uniform tables' coupling and the deployed prover's bad runs.** -/
theorem realClosePre_of_unif (hc : UnifCoupling) (hb : DeployedBad) : RealClosePre :=
  realClosePre_of_provers (proverCoupling_of_unif hc) hb

/-- info: 'Membership.Zk.Compose.realClosePre_of_unif' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms realClosePre_of_unif

/-- info: 'Membership.Zk.Compose.deployedF_relTriple_unif' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms deployedF_relTriple_unif

end Membership.Zk.Compose

end
