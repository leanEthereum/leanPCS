-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `EagerFlag`). The counting is
-- `formal/EndToEnd/ZK/ProverBridgeEager.lean`'s (`card_mul_prEvent`), here for the game's oracles with their final
-- state; the model is leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0: `Statement/RandomPermutation.lean`).
import PlainZkTable.CoinsCompose

/-!
# The game's lazily sampled permutation is a permutation drawn first, edges recorded (`EagerFlag`)

The game's oracles (`worldImpl`, no fixed edges: coins, `π` and `π⁻¹` lazily sampled, a deterministic data oracle)
against the same oracles with a permutation `π` drawn first answering, its edges recorded as the lazy one records
them (`worldImplπ`): **`card_mul_prEvent_world`**, for every list of edges `E` and data state, `|C(E)|` times the
probability of an event of the result **and the final state** is the sum over the permutations `π` through `E` of
its probability with `π` (`ProverBridgeEager.lean`'s induction, the state carried along: a fresh answer `b` leaves
the same edges `(x, b) :: E` in both runs). **`eagerFlag`**: `EagerFlag L` for every layout.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.Coins

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open OracleComp OracleSpec Common MerkleHide PcsQuotient.EndToEnd.Eager
open scoped ENNReal

set_option autoImplicit false

noncomputable section

section Generic

variable {S : Type} [DecidableEq S] [Fintype S] [SampleableType S]

/-- `permRec` on any finite state type. -/
def permRecG (π : Equiv.Perm S) :
    QueryImpl (permutationOracleSpec S) (StateT (PermutationEdges S) ProbComp)
  | .forward x => StateT.mk fun E ↦ match forwardLookup E x with
    | some y => pure (y, E)
    | none => pure (π x, (x, π x) :: E)
  | .inverse y => StateT.mk fun E ↦ match inverseLookup E y with
    | some x => pure (x, E)
    | none => pure (π.symm y, (π.symm y, y) :: E)

/-- `worldImplπ` on any finite state type. -/
def worldImplπG {Ω DS DQ DA : Type} {N : ℕ} (π : Equiv.Perm S) (D : DataOracle Ω DS DQ DA N) (ω : Ω) :
    QueryImpl (GSpec S DQ DA) (StateT (PermutationEdges S × DS) ProbComp)
  | .inl (.inl n) => StateT.mk fun s ↦ (fun u ↦ (u, s)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))
  | .inl (.inr q) => StateT.mk fun s ↦ (fun p ↦ (p.1, (p.2, s.2))) <$> (permRecG π q).run s.1
  | .inr d => StateT.mk fun s ↦ pure ((D.step ω s.2 d).1, (s.1, (D.step ω s.2 d).2))

variable {Ω DS DQ DA : Type} {N : ℕ} (D : DataOracle Ω DS DQ DA N) (ω : Ω)

omit [Fintype S] [SampleableType S] in
theorem permWith_nilG [Fintype S] [SampleableType S] : permWith (S := S) [] = lazyRandomPermutation := by
  funext q
  cases q <;> simp only [permWith, lazyRandomPermutation, List.append_nil] <;> congr 1

theorem run_query_bind' {σ α : Type} {ι : Type} {spec : OracleSpec ι} (impl : QueryImpl spec (StateT σ ProbComp))
    (t : ι) (k : spec.Range t → OracleComp spec α) (s : σ) :
    (simulateQ impl ((liftM (spec.query t) : OracleComp spec (spec.Range t)) >>= k)).run s =
      (impl t).run s >>= fun p ↦ (simulateQ impl (k p.1)).run p.2 := by
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

/-- **The game's oracles, counted**: from the edges `E` and the data state `ds`, `|C(E)|` times the probability of an
event of the result and the final state is the sum over the permutations through `E` of its probability with the
permutation drawn first. -/
theorem card_mul_prEvent_world {α : Type} (P : α × (PermutationEdges S × DS) → Prop)
    (X : OracleComp (GSpec S DQ DA) α) :
    ∀ (E : PermutationEdges S) (ds : DS), ((cons E).card : ℝ≥0∞) *
        Pr{let z ← (simulateQ (worldImpl D ω fun _ ↦ []) X).run (E, ds)}[P z] =
      ∑ π ∈ cons E, Pr{let z ← (simulateQ (worldImplπG π D ω) X).run (E, ds)}[P z] := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro E ds
    simp only [simulateQ_pure, StateT.run_pure, Finset.sum_const, nsmul_eq_mul]
  | query_bind t k ih =>
    intro E ds
    rw [run_query_bind']
    simp only [run_query_bind']
    rcases t with (n | (x | y)) | d
    · -- a coin
      have h1 : (worldImpl D ω (fun _ ↦ []) (.inl (.inl n))).run (E, ds) =
          (fun u ↦ (u, (E, ds))) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := rfl
      have h2 : ∀ π : Equiv.Perm S, (worldImplπG π D ω (.inl (.inl n))).run (E, ds) =
          (fun u ↦ (u, (E, ds))) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := fun _ ↦ rfl
      simp only [h1, h2, bind_map_left]
      rw [prEvent_bind_eq_sum_fintype, Finset.mul_sum]
      simp only [prEvent_bind_eq_sum_fintype]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [mul_left_comm, ih u E ds, Finset.mul_sum]
    · -- a forward query
      have h1 : (worldImpl D ω (fun _ ↦ []) (.inl (.inr (.forward x)))).run (E, ds) =
          (fun p ↦ (p.1, (p.2, ds))) <$> (lazyRandomPermutation (.forward x)).run E := by
        rw [← permWith_nilG]; rfl
      have h2 : ∀ π : Equiv.Perm S, (worldImplπG π D ω (.inl (.inr (.forward x)))).run (E, ds) =
          (fun p ↦ (p.1, (p.2, ds))) <$> (permRecG π (.forward x)).run E := fun _ ↦ rfl
      simp only [h1, h2, bind_map_left]
      rcases hl : forwardLookup E x with _ | y
      · have hx := forwardLookup_none hl
        have hπ : ∀ π : Equiv.Perm S, (permRecG π (.forward x)).run E = pure (π x, (x, π x) :: E) := fun π ↦ by
          simp only [permRecG, StateT.run_mk, hl]
        simp only [hπ, pure_bind]
        rw [show (lazyRandomPermutation (.forward x)).run E =
            (fun y ↦ (y, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.snd) by
          simp only [lazyRandomPermutation, StateT.run_mk, hl], bind_map_left]
        by_cases hout : ∃ y, y ∉ E.map Prod.snd
        · rw [prEvent_bind_eq_sum_fintype, Finset.mul_sum]
          simp only [prEvent_uniformAvoiding _ hout, ite_mul, zero_mul, mul_ite, mul_zero]
          rw [sum_outside]
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun π ↦ π x) (t := outside (E.map Prod.snd))
            fun π hπ ↦ mem_outside.mpr (mapsTo_fwd hx hπ)]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hb' := mem_outside.mp hb
          rw [filter_fwd]
          rw [Finset.sum_congr rfl fun π hπ ↦ by rw [(mem_cons_cons.mp hπ).1]]
          rw [← ih b ((x, b) :: E) ds, ← mul_assoc]
          congr 1
          rw [card_cons_fwd E hx hb', Nat.cast_mul, mul_comm ((outside _).card : ℝ≥0∞),
            mul_assoc, ENNReal.mul_inv_cancel, mul_one]
          · exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨b, hb⟩)
          · exact ENNReal.natCast_ne_top _
        · have hE : cons E = ∅ := Finset.eq_empty_of_forall_notMem fun π hπ ↦
            hout ⟨π x, mapsTo_fwd hx hπ⟩
          rw [hE]
          simp
      · have hπ : ∀ π : Equiv.Perm S, (permRecG π (.forward x)).run E = pure (y, E) := fun π ↦ by
          simp only [permRecG, StateT.run_mk, hl]
        simp only [hπ, pure_bind]
        rw [show (lazyRandomPermutation (.forward x)).run E = pure (y, E) by
          simp only [lazyRandomPermutation, StateT.run_mk, hl], pure_bind]
        exact ih y E ds
    · -- an inverse query
      have h1 : (worldImpl D ω (fun _ ↦ []) (.inl (.inr (.inverse y)))).run (E, ds) =
          (fun p ↦ (p.1, (p.2, ds))) <$> (lazyRandomPermutation (.inverse y)).run E := by
        rw [← permWith_nilG]; rfl
      have h2 : ∀ π : Equiv.Perm S, (worldImplπG π D ω (.inl (.inr (.inverse y)))).run (E, ds) =
          (fun p ↦ (p.1, (p.2, ds))) <$> (permRecG π (.inverse y)).run E := fun _ ↦ rfl
      simp only [h1, h2, bind_map_left]
      rcases hl : inverseLookup E y with _ | x
      · have hy := inverseLookup_none hl
        have hπ : ∀ π : Equiv.Perm S, (permRecG π (.inverse y)).run E =
            pure (π.symm y, (π.symm y, y) :: E) := fun π ↦ by
          simp only [permRecG, StateT.run_mk, hl]
        simp only [hπ, pure_bind]
        rw [show (lazyRandomPermutation (.inverse y)).run E =
            (fun x ↦ (x, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.fst) by
          simp only [lazyRandomPermutation, StateT.run_mk, hl], bind_map_left]
        by_cases hout : ∃ x, x ∉ E.map Prod.fst
        · rw [prEvent_bind_eq_sum_fintype, Finset.mul_sum]
          simp only [prEvent_uniformAvoiding _ hout, ite_mul, zero_mul, mul_ite, mul_zero]
          rw [sum_outside]
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun π ↦ π.symm y)
            (t := outside (E.map Prod.fst)) fun π hπ ↦ mem_outside.mpr (mapsTo_inv hy hπ)]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hb' := mem_outside.mp hb
          rw [filter_inv]
          rw [Finset.sum_congr rfl fun π hπ ↦ by
            rw [(Equiv.symm_apply_eq π).mpr (mem_cons_cons.mp hπ).1.symm]]
          rw [← ih b ((b, y) :: E) ds, ← mul_assoc]
          congr 1
          rw [card_cons_inv E hy hb', Nat.cast_mul, mul_comm ((outside _).card : ℝ≥0∞),
            mul_assoc, ENNReal.mul_inv_cancel, mul_one]
          · exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨b, hb⟩)
          · exact ENNReal.natCast_ne_top _
        · have hE : cons E = ∅ := Finset.eq_empty_of_forall_notMem fun π hπ ↦
            hout ⟨π.symm y, mapsTo_inv hy hπ⟩
          rw [hE]
          simp
      · have hπ : ∀ π : Equiv.Perm S, (permRecG π (.inverse y)).run E = pure (x, E) := fun π ↦ by
          simp only [permRecG, StateT.run_mk, hl]
        simp only [hπ, pure_bind]
        rw [show (lazyRandomPermutation (.inverse y)).run E = pure (x, E) by
          simp only [lazyRandomPermutation, StateT.run_mk, hl], pure_bind]
        exact ih x E ds
    · -- a data query
      have h1 : (worldImpl D ω (fun _ ↦ []) (.inr d)).run (E, ds) =
          pure ((D.step ω ds d).1, (E, (D.step ω ds d).2)) := rfl
      have h2 : ∀ π : Equiv.Perm S, (worldImplπG π D ω (.inr d)).run (E, ds) =
          pure ((D.step ω ds d).1, (E, (D.step ω ds d).2)) := fun _ ↦ rfl
      simp only [h1, h2, pure_bind]
      exact ih _ E _

end Generic

theorem worldImplπ_eq {Ω DS DQ DA : Type} {N : ℕ} (π : Equiv.Perm KeccakState) (D : DataOracle Ω DS DQ DA N)
    (ω : Ω) : worldImplπ π D ω = worldImplπG π D ω := by
  funext t
  rcases t with (n | (x | y)) | d
  · rfl
  · refine StateT.ext fun s ↦ ?_
    simp only [worldImplπ, worldImplπG, permRec, permRecG, StateT.run_mk]
    cases forwardLookup s.1 x <;> rfl
  · refine StateT.ext fun s ↦ ?_
    simp only [worldImplπ, worldImplπG, permRec, permRecG, StateT.run_mk]
    cases inverseLookup s.1 y <;> rfl
  · rfl

/-- **`EagerFlag`**: the flagged real run is the average over a permutation drawn first. -/
theorem eagerFlag (L : Layout) : EagerFlag L := by
  intro Γ bad D p A ω P
  have h : ((cons ([] : PermutationEdges KeccakState)).card : ℝ≥0∞) * Pr{let z ← Γ.flagRun bad D p A ω}[P z] =
      ∑ π ∈ cons ([] : PermutationEdges KeccakState), Pr{let z ← flagRunπ Γ bad D p A ω π}[P z] := by
    unfold TGame.flagRun TGame.implFlag flagRunπ
    simp only [worldImplπ_eq]
    exact card_mul_prEvent_world _ ω P _ [] _
  rw [cons_nil, Finset.card_univ] at h
  rw [← h, ← mul_assoc, ENNReal.inv_mul_cancel nPerm_ne_zero (ENNReal.natCast_ne_top _), one_mul]

end

/-- info: 'V5zCore.PlainZkTable.Coins.eagerFlag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eagerFlag

end V5zCore.PlainZkTable.Coins
