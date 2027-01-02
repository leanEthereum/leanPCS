module

public import PcsUse.Basic
import Mathlib.Tactic.Positivity

/-!
# A game run from a list of edges

`runFrom c E`: a computation of the model read in VCVio and run against the lazily sampled
permutation from the edges `E`; from no edge it is the run of `Rpm.run` (`ofReal_Pr_run_eq`). A
sequence runs as its first computation, then the second from the edges the first left
(`runFrom_bind`), so two games that start alike compare by their continuations
(`Pr_runFrom_bind_mono`).
-/

@[expose] public section

open Security LeanPcs

open OracleComp OracleSpec
open scoped ENNReal

namespace PcsUse

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.KeccakHash

/-- The edges of the lazily sampled permutation. -/
abbrev Edges : Type := Common.PermutationEdges KeccakState

/-- **A computation run from the edges `E`**, read in VCVio. -/
noncomputable def runFrom {α : Type} (c : Rpm.Comp α) (E : Edges) : ProbComp α :=
  (simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp c)).run' E

/-- The run from no edge is the game's run. -/
theorem runFrom_nil {α : Type} (c : Rpm.Comp α) :
    runFrom c [] = Common.runWithRandomPermutation (Rpm.toOracleComp c) := rfl

/-- **A game's probability is that of its run from no edge.** -/
theorem ofReal_Pr_run_eq {α : Type} (c : Rpm.Comp α) (p : α → Prop) :
    ENNReal.ofReal (Rpm.Pr (Rpm.run c) p) = Pr{let a ← runFrom c []}[p a] :=
  Rpm.Pr_run c p

/-- Two games compare as their runs from no edge. -/
theorem Pr_run_le_of_runFrom {α β : Type} (c : Rpm.Comp α) (c' : Rpm.Comp β) (p : α → Prop)
    (q : β → Prop) (h : Pr{let a ← runFrom c []}[p a] ≤ Pr{let b ← runFrom c' []}[q b]) :
    Rpm.Pr (Rpm.run c) p ≤ Rpm.Pr (Rpm.run c') q :=
  (Pr_run_le_Pr_run_iff c c' p q).2 h

/-- Running `pure a` from any edges gives `a`. -/
theorem runFrom_pure {α : Type} (a : α) (E : Edges) : runFrom (pure a : Rpm.Comp α) E = pure a := by
  simp only [runFrom, Rpm.toOracleComp_pure, simulateQ_pure, StateT.run'_eq, StateT.run_pure,
    map_pure]

/-- **A sequence's run**: the first computation from `E`, then the second from the edges it
left. -/
theorem runFrom_bind {α β : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β) (E : Edges) :
    runFrom (c >>= f) E =
      (simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp c)).run E >>= fun p ↦
        runFrom (f p.1) p.2 := by
  simp only [runFrom, Rpm.toOracleComp_bind, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    map_bind]

/-- `runFrom` commutes with `map`. -/
theorem runFrom_map {α β : Type} (f : α → β) (c : Rpm.Comp α) (E : Edges) :
    runFrom (f <$> c) E = f <$> runFrom c E := by
  simp only [runFrom, Rpm.toOracleComp_map, simulateQ_map, StateT.run'_eq, StateT.run_map,
    Functor.map_map]

/-- **Games that start alike compare by their continuations.** -/
theorem Pr_runFrom_bind_mono {α β γ : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β)
    (g : α → Rpm.Comp γ) (p : β → Prop) (q : γ → Prop)
    (h : ∀ a E, Pr{let y ← runFrom (f a) E}[p y] ≤ Pr{let y ← runFrom (g a) E}[q y]) (E : Edges) :
    Pr{let y ← runFrom (c >>= f) E}[p y] ≤ Pr{let y ← runFrom (c >>= g) E}[q y] := by
  rw [runFrom_bind, runFrom_bind]
  exact prEvent_bind_mono_of_forall_le _ _ _ p q fun r ↦ h r.1 r.2

/-- An event of a mapped run. -/
theorem Pr_runFrom_map {α β : Type} (f : α → β) (c : Rpm.Comp α) (E : Edges) (p : β → Prop) :
    Pr{let y ← runFrom (f <$> c) E}[p y] = Pr{let x ← runFrom c E}[p (f x)] := by
  rw [runFrom_map, prEvent_map]

/-- An event no output has. -/
theorem Pr_runFrom_eq_zero {α : Type} (c : Rpm.Comp α) (E : Edges) (p : α → Prop)
    (h : ∀ a, ¬ p a) : Pr{let y ← runFrom c E}[p y] = 0 :=
  prEvent_eq_zero_of_forall_not _ _ h

/-- A continuation's event of probability zero everywhere has probability zero after a draw. -/
theorem Pr_runFrom_bind_eq_zero {α β : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β) (p : β → Prop)
    (h : ∀ a E, Pr{let y ← runFrom (f a) E}[p y] = 0) (E : Edges) :
    Pr{let y ← runFrom (c >>= f) E}[p y] = 0 := by
  rw [runFrom_bind]
  exact le_antisymm (prEvent_bind_le_of_forall_le _ _ p fun r ↦ (h r.1 r.2).le) zero_le

open Classical in
/-- A value's event. -/
theorem Pr_runFrom_pure {α : Type} (a : α) (E : Edges) (p : α → Prop) :
    Pr{let y ← runFrom (pure a : Rpm.Comp α) E}[p y] = if p a then 1 else 0 := by
  rw [runFrom_pure, prEvent_pure]

/-- A value outside the event. -/
theorem Pr_runFrom_pure_of_not {α : Type} {a : α} (E : Edges) {p : α → Prop} (h : ¬ p a) :
    Pr{let y ← runFrom (pure a : Rpm.Comp α) E}[p y] = 0 := by
  classical
  rw [Pr_runFrom_pure]
  simp [h]

/-- A value in the event. -/
theorem Pr_runFrom_pure_of {α : Type} {a : α} (E : Edges) {p : α → Prop} (h : p a) :
    Pr{let y ← runFrom (pure a : Rpm.Comp α) E}[p y] = 1 := by
  classical
  rw [Pr_runFrom_pure]
  simp [h]

/-! ## Probabilities through a map, and the union bound -/

/-- `Rpm.run` commutes with a map. -/
theorem run_map {α β : Type} (f : α → β) (g : Rpm.Comp α) : Rpm.run (f <$> g) = f <$> Rpm.run g := by
  unfold Rpm.run
  rw [Rpm.Free.interp_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map, Functor.map_map, Functor.map_map]

/-- The probability of `p` under `f <$> c` is that of `p ∘ f` under `c`. -/
theorem Pr_map {α β : Type} (f : α → β) (c : Rpm.Coins α) (p : β → Prop) :
    Rpm.Pr (f <$> c) p = Rpm.Pr c fun a ↦ p (f a) := by
  induction c with
  | pure a => rfl
  | query n k ih =>
    show Rpm.Pr (Rpm.Free.query n fun r ↦ f <$> k r) p = _
    rw [Rpm.Pr_query, Rpm.Pr_query]
    simp only [ih]

/-- **The union bound**: `p ∨ q` is at most as likely as `p` and `q` together. -/
theorem Pr_or_le {α : Type} (c : Rpm.Coins α) (p q : α → Prop) :
    Rpm.Pr c (fun a ↦ p a ∨ q a) ≤ Rpm.Pr c p + Rpm.Pr c q := by
  induction c with
  | pure a =>
    simp only [Rpm.Pr_pure]
    split_ifs <;> simp_all
  | query n k ih =>
    rw [Rpm.Pr_query, Rpm.Pr_query, Rpm.Pr_query, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [List.sum_ofFn, List.sum_ofFn, List.sum_ofFn, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ ih i

end PcsUse

end
