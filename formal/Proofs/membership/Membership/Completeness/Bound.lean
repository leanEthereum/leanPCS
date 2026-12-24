-- New here: membership's completeness, the PCS layer's bound on the honest run's stops and degenerate challenges.
module

public import Membership.Completeness.Hits

/-!
# The honest run's stops and degenerate challenges, bounded

On the traced experiment, a choice in scope with no proof made, or with the frame check's `α` degenerate, has
probability at most `needsBound Q` (**`needs_holds`**): in the guarded experiment (`Pr_expI_le`) such an outcome is
an opening refused (`Pr_wProve_le`, `Pr_iProve_le`, `Pr_tProve_le`: leanPCS's completeness), a degenerate challenge
of the chain (`Pr_chain_le`), or a stop that never happens (`always_noStop`: a commitment of a valid shape is always
made, a statement in scope is well-formed).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Membership.Completeness

attribute [local irreducible] Spec.Membership.deployedIndex Spec.Membership.membership
  Spec.Membership.membershipBuilder

open LeanVM LeanVM.Parameters LeanVM.Semantics Spec Spec.Membership

/-! ## The stops that never happen -/

theorem always_commit_some {shape : LeanPcs.Shape} (hv : shape.Valid) (w : Vector K (2 ^ shape.n)) :
    PcsUse.Always (LeanPcs.Prover.commit Rpm.queryPermutation shape w) fun o ↦ o.isSome := by
  obtain ⟨first, rest, hl, -⟩ := LeanPcs.Complete.exists_ladder hv
  unfold LeanPcs.Prover.commit
  rw [hl]
  exact PcsUse.always_bind (Membership.Soundness.always_true _) fun _ _ ↦
    PcsUse.always_bind (Membership.Soundness.always_true _) fun _ _ ↦ rfl

theorem alwaysE_lift_bind {ε α β : Type} (c : Rpm.Comp α) {f : α → ExceptT ε Rpm.Comp β} {R : α → Prop}
    {P : ε → Prop} (hc : PcsUse.Always c R) (hf : ∀ a, R a → AlwaysE (f a) P) :
    AlwaysE ((monadLift c : ExceptT ε Rpm.Comp α) >>= f) P := by
  unfold AlwaysE
  rw [run_lift_bind]
  exact PcsUse.always_bind hc hf

/-- **A commitment of a valid shape never stops.** -/
theorem alwaysE_commitS_never {ε : Type} (err : Fail → ε) {shape : LeanPcs.Shape} (hv : shape.Valid)
    (w : Vector K (2 ^ shape.n)) (f : Fail) (P : ε → Prop) :
    AlwaysE (commitS Rpm.queryPermutation err shape w f) P := by
  unfold commitS someOr
  refine alwaysE_lift_bind _ (always_commit_some hv w) fun o ho ↦ ?_
  rcases o with _ | c
  · cases ho
  · exact alwaysE_pure _ _

theorem indexShape_valid : indexShape.Valid := by decide

/-- **The setup never stops.** -/
theorem alwaysE_stage0_never (adversary : Security.Membership.CompletenessAdversary) (P : IOut → Prop) :
    AlwaysE (stage0 adversary) P := by
  have hs : PcsUse.Always (embed setupF) fun o ↦ o.isSome := by
    rw [embed_setupF, Security.Membership.setup, Security.Frame.honestCommitment, PcsUse.fst_recorded]
    exact PcsUse.always_map ((always_commit_some indexShape_valid _).mono fun o h ↦ by
      rcases o with _ | c
      · cases h
      · rfl)
  unfold stage0
  refine alwaysE_lift_bind _ hs fun i hi ↦ ?_
  rcases i with _ | index
  · cases hi
  · exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_pure _ _

/-- **A choice in scope never stops at the setup, a commitment or the statement's form.** -/
theorem always_noStop (adversary : Security.Membership.CompletenessAdversary) :
    PcsUse.Always (mergeE <$> (expG adversary).run) fun o ↦ o.choice.Valid →
      o.fail ≠ some .setup ∧ o.fail ≠ some .commit ∧ o.fail ≠ some .scope := by
  refine PcsUse.always_map ?_
  unfold expG
  refine alwaysM_bind (Q := fun o ↦ o.choice.Valid →
      o.fail ≠ some .setup ∧ o.fail ≠ some .commit ∧ o.fail ≠ some .scope) (alwaysE_stage0_never adversary _)
    fun b ↦ ?_
  split
  · refine alwaysM_bind (Q := fun o ↦ o.choice.Valid →
        o.fail ≠ some .setup ∧ o.fail ≠ some .commit ∧ o.fail ≠ some .scope) ?_
      fun proof ↦ (always_frameS b.1 b.2 proof).mono fun r h _ ↦ ⟨by simp [h.2], by simp [h.2], by simp [h.2]⟩
    have ok : ∀ f : Fail, f ≠ .setup → f ≠ .commit → f ≠ .scope → ∀ e, e = failOut b.2 f →
        e.choice.Valid → e.fail ≠ some .setup ∧ e.fail ≠ some .commit ∧ e.fail ≠ some .scope :=
      fun f h1 h2 h3 e he _ ↦ by subst he; exact ⟨failOut_ne h1, failOut_ne h2, failOut_ne h3⟩
    unfold proveOf proveAll
    refine alwaysE_bind (alwaysE_commitS_never _ validI _ _ _) fun ic ↦ ?_
    refine alwaysE_bind (alwaysE_lift _ _) fun d ↦ ?_
    refine alwaysE_bind (alwaysE_commitS_never _ validW _ _ _) fun wc ↦ ?_
    refine alwaysE_bind ((alwaysE_stageA _ _ _ _ _ _ _ _).mono (ok _ (by decide) (by decide) (by decide)))
      fun a ↦ ?_
    refine alwaysE_bind (alwaysE_commitS_never _ validT _ _ _) fun tc ↦ ?_
    refine alwaysE_bind ((alwaysE_stageS _ _ _ _ _ _ _ _ _).mono (ok _ (by decide) (by decide) (by decide)))
      fun v ↦ ?_
    refine alwaysE_bind ((alwaysE_proveS _ _ _ _).mono (ok _ (by decide) (by decide) (by decide))) fun _ ↦ ?_
    refine alwaysE_bind ((alwaysE_proveS _ _ _ _).mono (ok _ (by decide) (by decide) (by decide))) fun _ ↦ ?_
    refine alwaysE_bind ((alwaysE_proveS _ _ _ _).mono (ok _ (by decide) (by decide) (by decide))) fun _ ↦ ?_
    exact alwaysE_pure _ _
  · rename_i hwf
    rw [ExceptT.run_throw]
    exact fun hv ↦ absurd (wellFormed_of_valid hv) hwf

/-! ## The bound -/

/-- **The bound of the honest run's stops and degenerate challenges** at `Q` calls of the adversary: the chain's
degenerate challenges `(Q + 2^33) / 2^160 + (Q + 2^33)² / 2^250` and leanPCS's completeness for the three openings,
`2^33` bounding the setup's, the honest prover's and the frame check's calls (`honestCalls_le`). -/
noncomputable def needsBound (Q : ℕ) : ℚ :=
  ((Q : ℚ) + 2 ^ 33) / 2 ^ 160 + ((Q : ℚ) + 2 ^ 33) ^ 2 / 2 ^ 250 + 3 * LeanPcs.completenessBound (Q + 2 ^ 33)

/-- **What the PCS layer bounds** on the traced experiment: a choice in scope, and no proof made (the honest prover
stops: a degenerate challenge `α`, `s` or `t`, or an opening refused) or the frame check's `α` degenerate
(`alphaBad`), with probability at most `needsBound Q` (`needs_holds`). -/
structure Needs : Prop where
  bad : ∀ (adversary : Security.Membership.CompletenessAdversary) (Q : ℕ),
    (∀ index, (adversary index).QueryCostAtMost Rpm.permutationCallCost Q) → Q < 2 ^ 200 →
    Rpm.Pr (Rpm.run (expT adversary))
        (fun o ↦ o.choice.Valid ∧ (o.made = false ∨ ∃ ch, o.chals = some ch ∧ ch.1 ∈ alphaBad)) ≤
      needsBound Q

/-- **The PCS layer's bound holds**, given the evaluated `wiringCheck`: the event splits into the three openings
refused (`Pr_wProve_le`, `Pr_iProve_le`, `Pr_tProve_le`), the chain's degenerate challenges (`Pr_chain_le`) and stops
that never happen (`always_noStop`), in the guarded experiment (`Pr_expI_le`). -/
theorem needs_holds (hW : wiringCheck = true) : Needs := by
  refine ⟨fun adversary Q hQ hQs ↦ ?_⟩
  rw [expT_eq_expI, PcsUse.Pr_run_map]
  let D : IOut → Prop := fun o ↦ o.fail = some .wProve ∨ o.fail = some .iProve ∨ o.fail = some .tProve ∨
    ChainEv o ∨ (o.fail = some .setup ∨ o.fail = some .commit ∨ o.fail = some .scope)
  have hev : ∀ o : IOut, (o.forget.choice.Valid ∧ (o.forget.made = false ∨
      ∃ ch, o.forget.chals = some ch ∧ ch.1 ∈ alphaBad)) → o.choice.Valid ∧ D o := by
    rintro ⟨choice, fail, chals, verdict⟩ ⟨hv, hm⟩
    refine ⟨hv, ?_⟩
    simp only [IOut.forget] at hv hm
    rcases fail with _ | f
    · simp only [Option.isNone_none, Bool.true_eq_false, false_or] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, Or.inr (Or.inr ⟨rfl, hm⟩)⟩)))
    · cases f
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, Or.inl rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, Or.inr (Or.inl rfl)⟩)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  refine (PcsUse.Pr_run_mono _ hev).trans ((Pr_expI_le adversary D).trans ?_)
  have hw := Pr_wProve_le adversary hQ hQs
  have hi := Pr_iProve_le adversary hQ hQs
  have ht := Pr_tProve_le adversary hQ hQs
  have hc := Pr_chain_le hW adversary hQ
  set G := mergeE <$> (expG adversary).run
  have hZ : Rpm.Pr (Rpm.run G) (fun o ↦ o.choice.Valid ∧
      (o.fail = some .setup ∨ o.fail = some .commit ∨ o.fail = some .scope)) = 0 := by
    refine le_antisymm ((PcsUse.Pr_run_le_of_always (always_noStop adversary) (q := fun _ ↦ False)
      fun o hn ⟨hv, h⟩ ↦ ?_).trans (le_of_eq (PcsUse.Pr_run_false _))) (PcsUse.Pr_run_nonneg _ _)
    obtain ⟨h1, h2, h3⟩ := hn hv
    rcases h with h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
  have split : ∀ o : IOut, o.choice.Valid ∧ D o → o.fail = some .wProve ∨ (o.fail = some .iProve ∨
      (o.fail = some .tProve ∨ (ChainEv o ∨ (o.choice.Valid ∧
        (o.fail = some .setup ∨ o.fail = some .commit ∨ o.fail = some .scope))))) :=
    fun o ⟨hv, h⟩ ↦ by
      rcases h with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hv, h⟩)))
  refine (PcsUse.Pr_run_mono _ split).trans ?_
  have h4 := (PcsUse.Pr_run_or_le G ChainEv (fun o ↦ o.choice.Valid ∧
    (o.fail = some .setup ∨ o.fail = some .commit ∨ o.fail = some .scope))).trans (le_of_eq (by rw [hZ, add_zero]))
  have h3 := (PcsUse.Pr_run_or_le G (fun o ↦ o.fail = some .tProve) _).trans (add_le_add le_rfl h4)
  have h2 := (PcsUse.Pr_run_or_le G (fun o ↦ o.fail = some .iProve) _).trans (add_le_add le_rfl h3)
  have h1 := (PcsUse.Pr_run_or_le G (fun o ↦ o.fail = some .wProve) _).trans (add_le_add le_rfl h2)
  refine h1.trans ((add_le_add hw (add_le_add hi (add_le_add ht hc))).trans (le_of_eq ?_))
  unfold needsBound
  ring

end Membership.Completeness

/-- info: 'Membership.Completeness.needs_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.needs_holds

end
