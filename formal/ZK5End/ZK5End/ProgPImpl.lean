-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s last hybrid C2 ≈ C3): the simulator's oracle `progOracle` from a state with the
-- programmed edges `V` is `LeafProgOpen`'s `pImpl V` on the permutation's own edges, `V` kept.
import ZK5End.Defs
import ZK5End.LeafProgOpen

/-!
# `progOracle` with fixed programmed edges is `LeafProg.pImpl`

**`run_simulateQ_progOracle_pImpl`**: `(simulateQ progOracle X).run (E, V) = (fun p ↦ (p.1, (p.2, V))) <$>
(simulateQ (LeafProg.pImpl V) X).run E` (the programmed edges are never changed by a call, as in
`StepWTW.run_simulateQ_progOracle` with `V = []`). **`run'_liftSim_pImpl`**: the same for `liftSim … |>.run'`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-- **The simulator's oracle with fixed programmed edges `V`** is `pImpl V` on the permutation's own edges. -/
theorem run_simulateQ_progOracle_pImpl {α : Type} (X : OracleComp RandomPermutationOracles α) (E : PermutationEdges KeccakState)
    (V : PermutationEdges KeccakState) :
    (simulateQ progOracle X).run (E, V) =
      (fun p ↦ (p.1, (p.2, V))) <$> (simulateQ (LeafProg.pImpl V) X).run E := by
  induction X using OracleComp.inductionOn generalizing E with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    have ht : (progOracle t).run (E, V) = (fun p ↦ (p.1, (p.2, V))) <$> (LeafProg.pImpl V t).run E := by
      rcases t with n | q
      · show (fun u ↦ (u, (E, V))) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) =
          (fun p ↦ (p.1, (p.2, V))) <$> ((fun u ↦ (u, E)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))))
        rw [Functor.map_map]
      · rfl
    rw [ht, bind_map_left]
    refine bind_congr fun p ↦ ?_
    exact ih p.1 p.2

/-- **`liftSim`'s value** from `(E, V)` is `pImpl V`'s from `E`. -/
theorem run'_liftSim_pImpl {α : Type} (X : OracleComp RandomPermutationOracles α) (E : PermutationEdges KeccakState)
    (V : PermutationEdges KeccakState) :
    (liftSim X).run' (E, V) = Prod.fst <$> (simulateQ (LeafProg.pImpl V) X).run E := by
  show Prod.fst <$> (simulateQ progOracle X).run (E, V) = _
  rw [run_simulateQ_progOracle_pImpl, Functor.map_map]

/-- **The programmed edges are kept** by a run of the simulator's oracle. -/
theorem snd_snd_of_mem_support {α : Type} (X : OracleComp RandomPermutationOracles α) (s : SimState)
    {p : α × SimState} (hp : p ∈ support ((simulateQ progOracle X).run s)) : p.2.2 = s.2 := by
  obtain ⟨E, V⟩ := s
  rw [run_simulateQ_progOracle_pImpl, support_map] at hp
  obtain ⟨q, -, rfl⟩ := hp
  rfl

end

end V5z.StepWT

/-- info: 'V5z.StepWT.run_simulateQ_progOracle_pImpl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.run_simulateQ_progOracle_pImpl
