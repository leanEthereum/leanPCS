-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `RestGrind`'s tools): a potential on the lazily sampled permutation's edges that each call raises
-- by at most `c` in expectation is raised by at most `Q c` along any computation of at most `Q` calls.
import ZK5End.SimCoinsGrind

/-!
# A potential along a computation against the lazily sampled permutation

* **`drift`**: if every query `t` of the model (a coin, `π`, `π⁻¹`) from edges `E` of at most `M − cost t` raises the
  expectation of `F` (a function of the edges) by at most `cost t · c`, then a computation of at most `Q` calls from
  `E` (`|E| + Q ≤ M`) raises it by at most `Q c`;
* **`drift_liftSim`**: the same in the simulator's model from `(E, [])`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

theorem expect_bind_le_fun {α β : Type} (X : ProbComp α) (k : α → ProbComp β) (F : β → ℝ≥0∞) (G : α → ℝ≥0∞)
    (h : ∀ a ∈ support X, expect (k a) F ≤ G a) : expect (X >>= k) F ≤ expect X G := by
  rw [expect_bind]
  unfold expect
  refine ENNReal.tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ support X
  · exact mul_le_mul' le_rfl (h a ha)
  · rw [prEvent_eq_of_not_mem ha, zero_mul, zero_mul]

/-- **A query adds at most its cost in edges.** -/
theorem lazy_len (t : RandomPermutationOracles.Domain) (E : Edges) :
    ∀ p ∈ support ((lazyRandomPermutationOracles t).run E), p.2.length ≤ E.length + permutationCallCost t := by
  intro p hp
  have hp' : (p.1, (p.2, ([] : PermutationEdges KeccakState))) ∈ support ((progOracle t).run (E, [])) := by
    rw [progOracle_run_nil, support_map]
    exact ⟨p, hp, rfl⟩
  exact (GlueW.progOracle_len t (E, []) _ hp').1

/-- **The potential's drift** along a computation of at most `Q` calls. -/
theorem drift {α : Type} (F : Edges → ℝ≥0∞) (c : ℝ≥0∞) (M : ℕ)
    (hstep : ∀ (t : RandomPermutationOracles.Domain) (E : Edges), E.length + permutationCallCost t ≤ M →
      expect ((lazyRandomPermutationOracles t).run E) (fun p ↦ F p.2) ≤ F E + permutationCallCost t * c) :
    ∀ (X : OracleComp RandomPermutationOracles α) (Q : ℕ), QueryCostAtMost X permutationCallCost Q →
    ∀ E : Edges, E.length + Q ≤ M →
      expect ((simulateQ lazyRandomPermutationOracles X).run E) (fun p ↦ F p.2) ≤ F E + Q * c := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro Q _ E _
    rw [simulateQ_pure, StateT.run_pure, expect_pure]
    exact le_self_add
  | query_bind t k ih =>
    intro Q hQ E hE
    rw [Common.isWeightBound_query_bind_iff] at hQ
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    refine (expect_bind_le_fun ((lazyRandomPermutationOracles t).run E)
      (fun p ↦ (simulateQ lazyRandomPermutationOracles (k p.1)).run p.2) (fun p ↦ F p.2)
      (fun p ↦ F p.2 + ((Q - permutationCallCost t : ℕ) : ℝ≥0∞) * c)
      fun p hp ↦ ih p.1 (Q - permutationCallCost t) (hQ.2 p.1) p.2 ?_).trans ?_
    · have := lazy_len t E p hp
      omega
    · rw [expect_add, expect_const]
      calc expect ((lazyRandomPermutationOracles t).run E) (fun p ↦ F p.2) +
            ((Q - permutationCallCost t : ℕ) : ℝ≥0∞) * c
          ≤ (F E + permutationCallCost t * c) + ((Q - permutationCallCost t : ℕ) : ℝ≥0∞) * c :=
            add_le_add (hstep t E (by omega)) le_rfl
        _ = F E + Q * c := by
            rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hQ.1]

/-- **The potential's drift in the simulator's model**, from no programmed edge. -/
theorem drift_liftSim {α : Type} (F : Edges → ℝ≥0∞) (c : ℝ≥0∞) (M : ℕ)
    (hstep : ∀ (t : RandomPermutationOracles.Domain) (E : Edges), E.length + permutationCallCost t ≤ M →
      expect ((lazyRandomPermutationOracles t).run E) (fun p ↦ F p.2) ≤ F E + permutationCallCost t * c)
    (X : OracleComp RandomPermutationOracles α) (Q : ℕ) (hQ : QueryCostAtMost X permutationCallCost Q)
    (E : Edges) (hE : E.length + Q ≤ M) :
    expect ((liftSim X).run (E, [])) (fun p ↦ F p.2.1) ≤ F E + Q * c := by
  rw [liftSim, simulateQ_progOracle_nil, expect_map]
  exact drift F c M hstep X Q hQ E hE

end

end V5z.StepWT

/-- info: 'V5z.StepWT.drift_liftSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.drift_liftSim
