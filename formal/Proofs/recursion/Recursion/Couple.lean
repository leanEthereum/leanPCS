module

public import Recursion.Natural
public import PcsUse
public import Common.RandomPermutationEager

/-!
# Games compared with the permutation fixed

The model's permutation is lazily sampled; a game's event has the average, over every permutation `σ` fixed from the
start, of its probability when `π` is `σ` (`Common.prEvent_runWithRandomPermutation_eq_avg`; `ofReal_Pr_eq_avg`).
With `σ` fixed (`atPerm σ`) a computation keeps only its coins, and the verifiers, which flip none, are values:
π2's verifier (`atPerm_verifyWith`, by `Recursion.Natural.verifyWith_natural` twice: into the run at `σ`, then out of
`Id`) and leanPCS's (`atPerm_verifyBytesWith`, by `LeanPcs.Natural.verifyWith_natural`). So games that share their
first part (the setups and the adversary) compare by what their last parts compute at each `σ` (`Pr_le_add2`,
`Pr_le_add3`).
-/

@[expose] public section

namespace Recursion.Couple

open OracleComp OracleSpec Spec LeanVM.Parameters LeanVM.Semantics
open scoped ENNReal

/-- **A computation with `π` fixed to `σ`**: coins only. -/
noncomputable def atPerm (σ : Equiv.Perm KeccakState) {α : Type} (c : Rpm.Comp α) : ProbComp α :=
  simulateQ (Common.fixedPermutationOracles σ) (Rpm.toOracleComp c)

variable (σ : Equiv.Perm KeccakState)

theorem atPerm_pure {α : Type} (a : α) : atPerm σ (pure a : Rpm.Comp α) = pure a := by
  unfold atPerm
  rw [Rpm.toOracleComp_pure, simulateQ_pure]

theorem atPerm_bind {α β : Type} (x : Rpm.Comp α) (f : α → Rpm.Comp β) :
    atPerm σ (x >>= f) = atPerm σ x >>= fun a ↦ atPerm σ (f a) := by
  unfold atPerm
  rw [Rpm.toOracleComp_bind, simulateQ_bind]

theorem atPerm_map {α β : Type} (f : α → β) (x : Rpm.Comp α) : atPerm σ (f <$> x) = f <$> atPerm σ x := by
  simp [atPerm]

theorem atPerm_queryPermutation (x : KeccakState) : atPerm σ (Rpm.queryPermutation x) = pure (σ x) := by
  simp [atPerm, Common.queryPermutation, Common.fixedPermutationOracles]

/-- `σ` as a permutation in `Id`. -/
def idPerm (x : KeccakState) : Id KeccakState := σ x

/-- **π2's verifier with `π` fixed** is its value at `σ`. -/
theorem atPerm_verifyWith (inst : Spec.Pi2.Instance) (claim stream : Bytes) :
    atPerm σ (inst.verifyWith Rpm.queryPermutation claim stream) =
      pure (Id.run (inst.verifyWith (idPerm σ) claim stream)) := by
  rw [Natural.verifyWith_natural (atPerm σ) (atPerm_pure σ) (atPerm_bind σ)]
  simp only [atPerm_queryPermutation]
  exact (Natural.verifyWith_natural (m := Id) (n := ProbComp) (fun x ↦ pure (Id.run x)) (fun _ ↦ rfl)
    (fun _ _ ↦ by simp) (idPerm σ) inst claim stream).symm

/-- **leanPCS's verifier with `π` fixed** is its value at `σ`. -/
theorem atPerm_verifyBytesWith (r : Nat) (bytes proof : Bytes) :
    atPerm σ (LeanPcs.verifyBytesWith Rpm.queryPermutation r bytes proof) =
      pure (Id.run (LeanPcs.verifyBytesWith (idPerm σ) r bytes proof)) := by
  unfold LeanPcs.verifyBytesWith
  split
  · exact atPerm_pure σ _
  · rw [LeanPcs.Natural.verifyWith_natural (atPerm σ) (atPerm_pure σ) (atPerm_bind σ)]
    simp only [atPerm_queryPermutation]
    exact (LeanPcs.Natural.verifyWith_natural (m := Id) (n := ProbComp) (fun x ↦ pure (Id.run x)) (fun _ ↦ rfl)
      (fun _ _ ↦ by simp) (idPerm σ) _ _ _ _).symm

/-- A list's `mapM` of values is the list of the values. -/
theorem atPerm_mapM {α β : Type} (f : α → Rpm.Comp β) (g : α → β) (h : ∀ a, atPerm σ (f a) = pure (g a)) :
    ∀ l : List α, atPerm σ (l.mapM f) = pure (l.map g)
  | [] => atPerm_pure σ _
  | a :: l => by
    rw [List.mapM_cons, atPerm_bind, h, pure_bind, atPerm_bind, atPerm_mapM f g h l, pure_bind, atPerm_pure,
      List.map_cons]

/-- **An opening's verdict at `σ`.** -/
def verifyAt (o : Bytes × Bytes) : Bool :=
  Id.run (LeanPcs.verifyBytesWith (idPerm σ) Spec.Frame.logInvRate o.1 o.2)

theorem atPerm_verdicts (openings : List (Bytes × Bytes)) :
    atPerm σ (openings.mapM fun (claim, proof) ↦
        LeanPcs.verifyBytesWith Rpm.queryPermutation Spec.Frame.logInvRate claim proof) =
      pure (openings.map (verifyAt σ)) :=
  atPerm_mapM σ _ _ (fun _ ↦ atPerm_verifyBytesWith σ _ _ _) openings

/-! ## Eager sampling -/

/-- **A game's probability is the average over the fixed permutations.** -/
theorem ofReal_Pr_eq_avg {α : Type} (c : Rpm.Comp α) (p : α → Prop) :
    ENNReal.ofReal (Rpm.Pr (Rpm.run c) p) =
      (∑ σ : Equiv.Perm KeccakState, Pr{let a ← atPerm σ c}[p a]) /
        (Fintype.card (Equiv.Perm KeccakState) : ℝ≥0∞) := by
  rw [PcsUse.ofReal_Pr_run, Common.prEvent_runWithRandomPermutation_eq_avg]
  rfl

/-- **Games compared at every fixed permutation**: a game's event is no likelier than two others' together if so
whenever `π` is fixed. -/
theorem Pr_le_add2 {α β₁ β₂ : Type} (c : Rpm.Comp α) (p : α → Prop) (c₁ : Rpm.Comp β₁) (p₁ : β₁ → Prop)
    (c₂ : Rpm.Comp β₂) (p₂ : β₂ → Prop)
    (h : ∀ σ : Equiv.Perm KeccakState,
      Pr{let a ← atPerm σ c}[p a] ≤ Pr{let b ← atPerm σ c₁}[p₁ b] + Pr{let b ← atPerm σ c₂}[p₂ b]) :
    Rpm.Pr (Rpm.run c) p ≤ Rpm.Pr (Rpm.run c₁) p₁ + Rpm.Pr (Rpm.run c₂) p₂ := by
  have n1 := PcsUse.Pr_run_nonneg c₁ p₁
  have n2 := PcsUse.Pr_run_nonneg c₂ p₂
  have c1 := Rat.cast_nonneg (K := ℝ) |>.mpr n1
  have c2 := Rat.cast_nonneg (K := ℝ) |>.mpr n2
  rw [Rpm.Pr_run_le_iff _ _ (by positivity), Rat.cast_add, ENNReal.ofReal_add c1 c2]
  simp only [PcsUse.ofReal_Pr_run, Common.prEvent_runWithRandomPermutation_eq_avg, ← ENNReal.add_div,
    ← Finset.sum_add_distrib]
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun σ _ ↦ h σ) _

/-- **Games compared at every fixed permutation**: a game's event is no likelier than three others' together if so
whenever `π` is fixed. -/
theorem Pr_le_add3 {α β₁ β₂ β₃ : Type} (c : Rpm.Comp α) (p : α → Prop) (c₁ : Rpm.Comp β₁) (p₁ : β₁ → Prop)
    (c₂ : Rpm.Comp β₂) (p₂ : β₂ → Prop) (c₃ : Rpm.Comp β₃) (p₃ : β₃ → Prop)
    (h : ∀ σ : Equiv.Perm KeccakState, Pr{let a ← atPerm σ c}[p a] ≤
      Pr{let b ← atPerm σ c₁}[p₁ b] + Pr{let b ← atPerm σ c₂}[p₂ b] + Pr{let b ← atPerm σ c₃}[p₃ b]) :
    Rpm.Pr (Rpm.run c) p ≤ Rpm.Pr (Rpm.run c₁) p₁ + Rpm.Pr (Rpm.run c₂) p₂ + Rpm.Pr (Rpm.run c₃) p₃ := by
  have n1 := PcsUse.Pr_run_nonneg c₁ p₁
  have n2 := PcsUse.Pr_run_nonneg c₂ p₂
  have n3 := PcsUse.Pr_run_nonneg c₃ p₃
  have c1 := Rat.cast_nonneg (K := ℝ) |>.mpr n1
  have c2 := Rat.cast_nonneg (K := ℝ) |>.mpr n2
  have c3 := Rat.cast_nonneg (K := ℝ) |>.mpr n3
  rw [Rpm.Pr_run_le_iff _ _ (by positivity), Rat.cast_add, Rat.cast_add, ENNReal.ofReal_add (by positivity) c3,
    ENNReal.ofReal_add c1 c2]
  simp only [PcsUse.ofReal_Pr_run, Common.prEvent_runWithRandomPermutation_eq_avg, ← ENNReal.add_div,
    ← Finset.sum_add_distrib]
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun σ _ ↦ h σ) _

/-! ## A first part shared -/

/-- **A game whose last part is a value at `σ`**: its event is its first part's, read through the value. -/
theorem Pr_atPerm_bind {α β : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β) (F : α → β)
    (hF : ∀ a, atPerm σ (f a) = pure (F a)) (p : β → Prop) :
    Pr{let b ← atPerm σ (c >>= f)}[p b] = Pr{let a ← atPerm σ c}[p (F a)] := by
  rw [atPerm_bind]
  simp only [hF]
  rw [bind_pure_comp, prEvent_map]

end Recursion.Couple

/-- info: 'Recursion.Couple.atPerm_verifyWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Couple.atPerm_verifyWith

/-- info: 'Recursion.Couple.atPerm_verifyBytesWith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Couple.atPerm_verifyBytesWith

/-- info: 'Recursion.Couple.Pr_le_add2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Couple.Pr_le_add2

/-- info: 'Recursion.Couple.Pr_le_add3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Couple.Pr_le_add3

end
