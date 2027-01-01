-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from `Chain/Couple.lean`.
module

public import LeanPcs.RandomPermutationEager
public import PcsUse.Basic
public import Common.Probability

/-!
# Games compared with the permutation fixed

The model's permutation is lazily sampled; a game's event has the average, over every permutation `σ` fixed from the
start, of its probability when `π` is `σ` (`Common.prEvent_runWithRandomPermutation_eq_avg`).
With `σ` fixed (`atPerm σ`) a computation keeps only its coins. So games compare by what they compute at each `σ`
(`Pr_le`).
-/

@[expose] public section

open Security LeanPcs

namespace Pi1.Proof.Knowledge

open OracleComp OracleSpec Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open scoped ENNReal

/-- **A computation with `π` fixed to `σ`**: coins only. -/
noncomputable def atPerm (σ : Equiv.Perm KeccakState) {α : Type} (c : Rpm.Comp α) : ProbComp α :=
  simulateQ (Common.fixedPermutationOracles σ) (Rpm.toOracleComp c)

variable (σ : Equiv.Perm KeccakState)

/-- At a fixed permutation, `pure a` is `pure a`. -/
theorem atPerm_pure {α : Type} (a : α) : atPerm σ (pure a : Rpm.Comp α) = pure a := by
  unfold atPerm
  rw [Rpm.toOracleComp_pure, simulateQ_pure]

/-- Fixing the permutation commutes with bind. -/
theorem atPerm_bind {α β : Type} (x : Rpm.Comp α) (f : α → Rpm.Comp β) :
    atPerm σ (x >>= f) = atPerm σ x >>= fun a ↦ atPerm σ (f a) := by
  unfold atPerm
  rw [Rpm.toOracleComp_bind, simulateQ_bind]

/-- Fixing the permutation commutes with `map`. -/
theorem atPerm_map {α β : Type} (f : α → β) (x : Rpm.Comp α) : atPerm σ (f <$> x) = f <$> atPerm σ x := by
  simp [atPerm]

/-- At a fixed `σ`, a query of `π` returns `σ x`. -/
theorem atPerm_queryPermutation (x : KeccakState) : atPerm σ (Rpm.queryPermutation x) = pure (σ x) := by
  simp [atPerm, Common.queryPermutation, Common.fixedPermutationOracles]

/-- `σ` as a permutation in `Id`. -/
def idPerm (x : KeccakState) : Id KeccakState := σ x

/-! ## Eager sampling -/

/-- **Games compared at every fixed permutation**: a game's event is no likelier than another's if so whenever `π`
is fixed. -/
theorem Pr_le {α β : Type} (c : Rpm.Comp α) (p : α → Prop) (c₁ : Rpm.Comp β) (p₁ : β → Prop)
    (h : ∀ σ : Equiv.Perm KeccakState, Pr{let a ← atPerm σ c}[p a] ≤ Pr{let b ← atPerm σ c₁}[p₁ b]) :
    Rpm.Pr (Rpm.run c) p ≤ Rpm.Pr (Rpm.run c₁) p₁ := by
  rw [Rpm.Pr_run_le_iff _ _ (PcsUse.Pr_run_nonneg c₁ p₁)]
  simp only [Rpm.Pr_run, Common.prEvent_runWithRandomPermutation_eq_avg]
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun σ _ ↦ h σ) _

end Pi1.Proof.Knowledge

end
