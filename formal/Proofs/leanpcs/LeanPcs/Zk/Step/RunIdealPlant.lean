module

public import LeanPcs.Zk.Step.RunIdealHit

/-!
# The run against the ideal opening: the states of the simulator

What the steps of the run against the ideal opening (`LeanPcs.Zk.Masked.Step.RunIdeal`) read of the states of
the simulator that is not of the layout.

* `prEvent_bind_le_sum`, `prEvent_bind_le_bad`: an event after a draw, by the values the draw is related to,
  and outside an event of the draw.
* `rooted_of_mem_support_runS`, `sized3_of_mem_support_runS`: a computation of cost `Q` adds at most `Q`
  rooted states, so it takes states of size `N`, the rooted states counted, to states of size `N + Q`.
* `forwardLookup_cons_new`, `simStep_forward_support`: a call of `π` keeps the answers of the simulator and
  leaves its input answered.
-/

@[expose] public section

namespace LeanPcs.Zk

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanPcs.Protocol.Rpm LeanVM.Parameters LeanVM.Semantics
  LeanVM.Arithmetization LeanPcs.Protocol LeanPcs.Field LeanPcs.Protocol.Compile
  LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol
open LeanPcs.Prover
open LeanPcs.Zk.Calls (HashCost cost_bind cost_pure blocks)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## An event after a draw against a uniform value -/

/-- **An event after a draw, by the values the draw is related to.** If the draw is related to
each value with probability at most `δ`, to no value with probability at most `ε`, and the event
after a draw related to `u` has probability at most `f u`, then the event after the draw has
probability at most `δ` times the sum of `f`, plus `ε`. -/
theorem prEvent_bind_le_sum {W U : Type} [Fintype U] (X : ProbComp W) (K : W → ProbComp Prop)
    (R : W → U → Prop) (f : U → ℝ≥0∞) {δ ε : ℝ≥0∞}
    (h1 : ∀ u, Pr{let w ← X}[R w u] ≤ δ) (h2 : Pr{let w ← X}[¬∃ u, R w u] ≤ ε)
    (h3 : ∀ w ∈ support X, ∀ u, R w u → Pr{let b ← K w}[b] ≤ f u) :
    Pr{let b ← X >>= K}[b] ≤ δ * ∑ u, f u + ε := by
  classical
  have e : Pr{let b ← X >>= K}[b] = ∑' w, Pr{let z ← X}[z = w] * Pr{let b ← K w}[b] :=
    prEvent_bind_eq_tsum_prEvent X K
  have hfin : ∑ u, f u = ∑' u, f u := (tsum_fintype f).symm
  have hpt : ∀ w, Pr{let z ← X}[z = w] * Pr{let b ← K w}[b] ≤
      (if ¬∃ u, R w u then Pr{let z ← X}[z = w] else 0) +
        ∑' u, (if R w u then Pr{let z ← X}[z = w] else 0) * f u := by
    intro w
    by_cases hw : w ∈ support X
    · by_cases hR : ∃ u, R w u
      · obtain ⟨u, hu⟩ := hR
        refine le_trans ?_ le_add_self
        refine le_trans ?_ (le_tsum _ u)
        simp only [hu, ↓reduceIte]
        exact mul_le_mul' le_rfl (h3 w hw u hu)
      · simp only [hR, not_false_eq_true, ↓reduceIte]
        exact le_add_right (mul_le_of_le_one_right' (prEvent_le_one _))
    · rw [prEvent_eq_zero_of_not_mem_support X hw, zero_mul]
      exact zero_le
  rw [e]
  refine (tsum_le_tsum hpt).trans ?_
  rw [tsum_add, tsum_comm, add_comm, hfin, ← ENNReal.tsum_mul_left]
  refine add_le_add (tsum_le_tsum fun u ↦ ?_) ?_
  · rw [ENNReal.tsum_mul_right, ← prEvent_eq_tsum_ite X fun w ↦ R w u]
    exact mul_le_mul' (h1 u) le_rfl
  · rw [← prEvent_eq_tsum_ite X fun w ↦ ¬∃ u, R w u]
    exact h2

/-! ## The rooted states of the simulator -/

/-- **A step of the simulator adds at most one rooted state.** -/
theorem rooted_simStep (q : Common.PermutationQuery Common.KState320) (s : RomSim) (c : RomCache)
    {w : (Common.KState320 × RomSim) × RomCache} (hw : w ∈ support (simStep q s c)) :
    w.1.2.chains.length ≤ s.chains.length + 1 := by
  cases q with
  | inverse y =>
    rcases hy : Common.inverseLookup s.edges y with _ | x
    · rw [simStep_inverse_new c hy] at hw
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨x, -, rfl⟩ := hw
      simp
    · rw [simStep_inverse_hit c hy] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      simp
  | forward x =>
    rcases hx : Common.forwardLookup s.edges x with _ | y
    · rcases hch : Common.chainOf s.chains x with _ | ⟨r, β⟩
      · rw [simStep_of_chain_none c hx hch] at hw
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        simp
      · rcases hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) with _ | m
        · rw [simStep_of_unpad_none c hx hch hm] at hw
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
          obtain ⟨v, hv, rfl⟩ := hw
          simp
        · rw [simStep_of_unpad_some c hx hch hm] at hw
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
          obtain ⟨v, hv, ec, -, rfl⟩ := hw
          simp
    · rw [simStep_hit c hx] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      simp

/-- **A call adds at most its cost to the rooted states.** -/
theorem rooted_query (s : RomSim) (c : RomCache) (t : LSpec.Domain) :
    ∀ w ∈ support (runS (liftM (LSpec.query t)) s c),
      w.1.2.chains.length ≤ s.chains.length + callCost t := by
  intro w hw
  rcases t with (n | data | q) | ⟨data, digest⟩ | leaves
  · rw [runS_coin] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨i, -, rfl⟩ := hw
    exact Nat.le_add_right _ _
  · rw [show (liftM (LSpec.query (.inl (.inr (.inl data)))) : OracleComp LSpec _) =
      lazyOps.hash data from rfl, runS_hash] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact Nat.le_add_right _ _
  · rw [runS_permQuery] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact rooted_simStep _ s c hv
  · rw [show (liftM (LSpec.query (.inr (.inl (data, digest)))) : OracleComp LSpec _) =
      lazyOps.program data digest from rfl, runS_program] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact Nat.le_add_right _ _
  · rw [show (liftM (LSpec.query (.inr (.inr leaves))) : OracleComp LSpec _) =
      lazyOps.note leaves from rfl, runS_note] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact Nat.le_add_right _ _

/-- **A computation of cost at most `Q` adds at most `Q` rooted states.** -/
theorem rooted_of_mem_support_runS {α : Type} (X : OracleComp LSpec α) {Q : Nat} {s : RomSim}
    {c : RomCache} (hX : Common.QueryCostAtMost X callCost Q) :
    ∀ w ∈ support (runS X s c), w.1.2.chains.length ≤ s.chains.length + Q := by
  induction X using OracleComp.inductionOn generalizing Q s c with
  | pure a =>
    intro w hw
    rw [runS_pure] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact Nat.le_add_right _ _
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at hX
    intro w hw
    rw [runS_bind] at hw
    simp only [mem_support_bind_iff] at hw
    obtain ⟨v, hv, hw⟩ := hw
    have h1 := rooted_query s c t v hv
    have h2 := ih v.1.1 (hX.2 v.1.1) w hw
    have h3 := hX.1
    omega

/-- **A computation of cost at most `Q` takes states of size `N`, the rooted states counted, to
states of size `N + Q`.** -/
theorem sized3_of_mem_support_runS {α : Type} (X : OracleComp LSpec α) {Q N : Nat} {s : RomSim}
    {c : RomCache} (hX : Common.QueryCostAtMost X callCost Q) (h : Sized3 N s c) :
    ∀ w ∈ support (runS X s c), Sized3 (N + Q) w.1.2 w.2 := by
  intro w hw
  refine ⟨sized_of_mem_support_runS X hX h.1 w hw, ?_⟩
  have h1 := rooted_of_mem_support_runS X hX w hw
  have h2 := h.2
  omega

/-! ## The calls of a point, on the whole support -/

/-- A new edge keeps the answers of the simulator and answers its input. -/
theorem forwardLookup_cons_new {edges : Common.PermutationEdges Common.KState320}
    {x : Common.KState320} (y : Common.KState320) (hx : Common.forwardLookup edges x = none) :
    (∀ x' y', Common.forwardLookup edges x' = some y' →
      Common.forwardLookup ((x, y) :: edges) x' = some y') ∧
      Common.forwardLookup ((x, y) :: edges) x = some y := by
  refine ⟨fun x' y' h ↦ ?_, forwardLookup_cons_self _ _ _⟩
  rw [forwardLookup_cons_of_ne fun e ↦ by rw [e, h] at hx; cases hx]
  exact h

/-- **A call of `π` keeps the answers of the simulator and leaves its input answered.** -/
theorem simStep_forward_support {s : RomSim} {c : RomCache} {x : Common.KState320}
    {w : (Common.KState320 × RomSim) × RomCache} (hw : w ∈ support (simStep (.forward x) s c)) :
    (∀ x' y', Common.forwardLookup s.edges x' = some y' →
      Common.forwardLookup w.1.2.edges x' = some y') ∧
      Common.forwardLookup w.1.2.edges x = some w.1.1 := by
  rcases hx : Common.forwardLookup s.edges x with _ | y
  · rcases hch : Common.chainOf s.chains x with _ | ⟨r, β⟩
    · rw [simStep_of_chain_none c hx hch] at hw
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact forwardLookup_cons_new _ hx
    · rcases hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) with _ | m
      · rw [simStep_of_unpad_none c hx hch hm] at hw
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        exact forwardLookup_cons_new _ hx
      · rw [simStep_of_unpad_some c hx hch hm] at hw
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨v, hv, ec, -, rfl⟩ := hw
        exact forwardLookup_cons_new _ hx
  · rw [simStep_hit c hx] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨fun _ _ h ↦ h, hx⟩

/-- An event computed after a draw is bounded by an event of the draw plus a bound that holds
outside it. -/
theorem prEvent_bind_le_bad {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop) (p : α → Prop)
    {ε : ℝ≥0∞} (h : ∀ a ∈ support mx, ¬p a → Pr{let b ← f a}[b] ≤ ε) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let a ← mx}[p a] + ε := by
  have h' := prEvent_bind_le_prEvent_add_of_support mx f p (fun b ↦ b) (ε := ε)
    (by simpa only [id_map'] using h)
  simpa only [id_map'] using h'

end LeanPcs.Zk

end
