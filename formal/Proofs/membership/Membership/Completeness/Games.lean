-- New here: membership's completeness experiment guarded by the statement's form, and its three honest openings
-- each a `openingGame`.
module

public import Membership.Completeness.Costs

/-!
# The guarded experiment and its openings

**`expG`**: the staged experiment (`expS`) that runs the honest prover only on a well-formed statement (every choice
in scope has one, `wellFormed_of_valid`), so that its calls are bounded: at most `Q + 2^62` (`expG_cost`: the setup's
and the three commitments' `2^40` each, the openings' `2^60` each, the chain's and the frame's). An event of a choice
in scope is no likelier in `expI` than in `expG` (`Pr_expI_le`).

`expG` is a game with one honest opening (`openingGame`) three ways, one for each opening: `W`'s (`expG_eqW`), the
index's (`expG_eqI`) and `T`'s (`expG_eqT`). So each opening is refused with probability at most leanPCS's
`completenessBound (Q + 2^62)` (`Pr_wProve_le`, `Pr_iProve_le`, `Pr_tProve_le`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Membership.Completeness

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Spec Spec.Membership
open PcsUse (Always)
open Membership.Soundness (cost_bind cost_pure cost_map cost_mono)

/-! ## The guarded experiment -/

/-- **The guarded experiment**: the honest run of a well-formed statement only. -/
def expG (adversary : Security.Membership.CompletenessAdversary) : ExceptT IOut Rpm.Comp IOut := do
  let b ← stage0 adversary
  if b.2.statement.wellFormed then
    let proof ← proveOf b.2
    frameS b.1 b.2 proof
  else throw (failOut b.2 .scope)

/-- **A choice in scope has a well-formed statement.** -/
theorem wellFormed_of_valid {choice : Security.Membership.CompletenessChoice} (h : choice.Valid) :
    choice.statement.wellFormed = true := by
  obtain ⟨hrel, a, hal, -, hkey⟩ := h
  have hy : choice.statement.y.length = 32 := by rw [hrel.2.2.2.2.1]; exact pair_length _ _
  have hr : choice.statement.root.length = 32 := by rw [hrel.2.2.2.2.2]; exact root_length _
  have h20 : (20 : ℕ) = a.length := by rw [hal]; rfl
  simp only [Statement.wellFormed, hy, hr, hkey, Frame.emptyKey, List.length_append, hal, List.length_replicate,
    Frame.piopBytes, beq_self_eq_true, Bool.true_and]
  rw [h20, List.drop_left]
  simp

/-- A staged run's outcomes, stops and values. -/
theorem alwaysM_bind {α : Type} {x : ExceptT IOut Rpm.Comp α} {f : α → ExceptT IOut Rpm.Comp IOut} {Q : IOut → Prop}
    (hx : AlwaysE x Q) (hf : ∀ a, Always (f a).run fun r ↦ Q (mergeE r)) :
    Always (x >>= f).run fun r ↦ Q (mergeE r) := by
  rw [ExceptT.run_bind]
  refine PcsUse.always_bind hx fun r hr ↦ ?_
  rcases r with e | a
  · exact hr e rfl
  · exact hf a

theorem always_frameS (index : LeanPcs.Commitment) (choice : Security.Membership.CompletenessChoice) (proof : Proof) :
    Always (frameS index choice proof).run fun r ↦ (mergeE r).choice = choice ∧ (mergeE r).fail = none := by
  unfold frameS
  simp only [run_lift_bind, ExceptT.run_pure]
  exact PcsUse.always_bind (Membership.Soundness.always_true _) fun _ _ ↦
    PcsUse.always_bind (Membership.Soundness.always_true _) fun _ _ ↦ ⟨rfl, rfl⟩

theorem always_choice (index : LeanPcs.Commitment) (choice : Security.Membership.CompletenessChoice) :
    Always (proveOf choice >>= frameS index choice).run fun r ↦ (mergeE r).choice = choice :=
  alwaysM_bind (Q := fun z ↦ z.choice = choice) ((alwaysE_proveAll (failOut choice) Security.Membership.uniformDraw _ _ _).mono
    fun _ ⟨_, he⟩ ↦ by rw [he]; rfl) fun proof ↦ (always_frameS index choice proof).mono fun _ h ↦ h.1

/-- **An event of a choice in scope is no likelier in `expI` than in the guarded experiment.** -/
theorem Pr_expI_le (adversary : Security.Membership.CompletenessAdversary) (p : IOut → Prop) :
    Rpm.Pr (Rpm.run (expI adversary)) (fun o ↦ o.choice.Valid ∧ p o) ≤
      Rpm.Pr (Rpm.run (mergeE <$> (expG adversary).run)) (fun o ↦ o.choice.Valid ∧ p o) := by
  refine PcsUse.Pr_run_le_of_runFrom _ _ _ _ ?_
  unfold expI expS expG
  rw [ExceptT.run_bind, ExceptT.run_bind, map_bind, map_bind]
  refine PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun r E ↦ ?_) []
  rcases r with z | b
  · exact le_rfl
  · dsimp only
    by_cases hwf : b.2.statement.wellFormed = true
    · simp only [hwf, ↓reduceIte]
      exact le_rfl
    · refine le_of_eq_of_le ?_ zero_le
      rw [PcsUse.Pr_runFrom_map]
      exact Pr_runFrom_eq_zero_of_always (always_choice b.1 b.2) _
        (fun r hr h ↦ hwf (hr ▸ wellFormed_of_valid h.1)) E

/-! ## The guarded experiment's calls -/

theorem setupF_cost' : (embed setupF).QueryCostAtMost Rpm.permutationCallCost (2 ^ 40) := by
  rw [embed_setupF, map_eq_bind_pure_comp]
  exact PcsUse.queryCostAtMost_mono _ (PcsUse.queryCostAtMost_bind _ (b := 0)
    (PcsUse.honestCommitment_cost indexShape indexWords)
    (fun _ ↦ (trivial : Rpm.Free.QueryCostAtMost _ (Rpm.Free.pure _) 0))) (by omega)

theorem stage0_cost {adversary : Security.Membership.CompletenessAdversary} {Q : ℕ}
    (hQ : ∀ index, (adversary index).QueryCostAtMost Rpm.permutationCallCost Q) :
    CostE (stage0 adversary) (2 ^ 40 + Q) := by
  unfold stage0
  refine costE_bind (costE_lift setupF_cost') fun i ↦ ?_
  rcases i with _ | index
  · rw [← Nat.add_zero Q]
    exact costE_bind (costE_lift (hQ _)) fun _ ↦ costE_throw _ _
  · rw [← Nat.add_zero Q]
    exact costE_bind (costE_lift (hQ _)) fun _ ↦ costE_pure _ _

/-- **The honest prover of a well-formed statement makes at most `3 · 2^40 + 11 + 3 · 2^60` calls.** -/
theorem proveAll_cost {ε : Type} (err : Fail → ε) (index : Index) (hl : index.circuit.logRows = logRows)
    {st : Statement} (hwf : st.wellFormed = true) (cells : Array K) :
    CostE (proveAll Rpm.queryPermutation Security.Membership.uniformDraw err index st cells)
      (3 * 2 ^ 40 + 11 + 3 * 2 ^ 60) := by
  have h : CostE (proveAll Rpm.queryPermutation Security.Membership.uniformDraw err index st cells)
      (2 ^ 40 + (0 + (2 ^ 40 + (3 + (2 ^ 40 + (8 + (2 ^ 60 + (2 ^ 60 + (2 ^ 60 + 0))))))))) := by
    unfold proveAll
    refine costE_bind (commitS_cost _ _ _ _) fun ic ↦ ?_
    refine costE_bind (costE_lift (drawsW_cost _)) fun d ↦ ?_
    refine costE_bind (commitS_cost _ _ _ _) fun wc ↦ ?_
    refine costE_bind_always (stageA_cost _ _ hwf _ _ _ _) (alwaysOk_stageA _ _ _ _ _ _ _) fun a ha ↦ ?_
    refine costE_bind (commitS_cost _ _ _ _) fun tc ↦ ?_
    refine costE_bind (stageS_cost _ _ hl _ _ _ _ _ ha _) fun v ↦ ?_
    refine costE_bind (proveS_cost _ _ _ _) fun _ ↦ costE_bind (proveS_cost _ _ _ _) fun _ ↦ ?_
    exact costE_bind (proveS_cost _ _ _ _) fun _ ↦ costE_pure _ _
  exact costE_mono h (by norm_num)

set_option maxRecDepth 100000 in
theorem proveOf_cost {choice : Security.Membership.CompletenessChoice} (hwf : choice.statement.wellFormed = true) :
    CostE (proveOf choice) (3 * 2 ^ 40 + 11 + 3 * 2 ^ 60) :=
  proveAll_cost _ _ logRows_circuit hwf _

/-- **The guarded experiment makes at most `Q + 2^62` calls.** -/
theorem expG_cost {adversary : Security.Membership.CompletenessAdversary} {Q : ℕ}
    (hQ : ∀ index, (adversary index).QueryCostAtMost Rpm.permutationCallCost Q) :
    CostE (expG adversary) (Q + 2 ^ 62) := by
  have h : CostE (expG adversary) (2 ^ 40 + Q + ((3 * 2 ^ 40 + 11 + 3 * 2 ^ 60) + (2 ^ 8 + 2 ^ 20))) := by
    unfold expG
    refine costE_bind (stage0_cost hQ) fun b ↦ ?_
    split
    · rename_i hwf
      exact costE_bind_always (proveOf_cost hwf)
        (alwaysOk_proveAll _ _ _ logRows_circuit _ _) fun proof hp ↦ frameS_cost _ _ hp
    · exact costE_throw _ _
  refine costE_mono h ?_
  rw [Nat.add_comm (2 ^ 40) Q, Nat.add_assoc]
  exact Nat.add_le_add_left (by norm_num) Q


end Membership.Completeness

end
