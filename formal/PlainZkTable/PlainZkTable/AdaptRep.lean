-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I/WP-P: `represents` and `queries` of the adaptive table game). The game's
-- oracles are WP-H's (`formal/MerkleHide`), the permutation leanerVM `mumbai`'s lazily sampled one (6175f1a0, MIT OR
-- Apache-2.0: `Statement/RandomPermutation.lean`).
import PlainZkTable.AdaptGame

/-!
# The adaptive game's run: driving the two-phase oracle is running the prover

* **`run_driveA`**: from a state at a phase's computation `c` (after the answers `h`), driving the oracle `k` calls
  is running `c` against the lazily sampled permutation (`lazyFwd`), when `c` makes at most `k` calls; the oracle
  ends in the phase's stop state.
* **`run_adaptG`**: the game, run from any state, is `adaptRef`: the first phase against the permutation, `mid` on
  its public output against the model's oracles, the second phase on the input, `post` on its output.
* **`queryCost_adaptG`**: the game makes at most `Qm + Qq + Q₁ + V` calls of `π`, `π⁻¹` when `mid` makes `Qm`,
  `post` `Qq`, and every `Q₂ i ≤ V`.
-/

namespace V5zCore.PlainZkTable

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

noncomputable section

section Run

variable {Ω A I P Out : Type} {N : ℕ}

/-! ## The step's equations -/

section Step

variable (c₁ : Ω → (Fin N → Digest) → OracleComp (KeccakState →ₒ KeccakState) A) (pub : A → P)
  (c₂ : Ω → (Fin N → Digest) → A → I → OracleComp (KeccakState →ₒ KeccakState) Out) (ω : Ω)

theorem astep_start (s : ADS N A I Out) (dg : Fin N → Digest) :
    astep c₁ pub c₂ ω s (.inl dg) =
      rstep (c₁ ω dg) (fun a ↦ .inl (pub a)) (dg, .commit []) fun a ↦ (dg, .asked a) := rfl

theorem astep_commit (dg : Fin N → Digest) (h : List KeccakState) (y : KeccakState) :
    astep c₁ pub c₂ ω (dg, .commit h) (.inr (.inl y)) =
      rstep (advance (c₁ ω dg) (h ++ [y])) (fun a ↦ .inl (pub a)) (dg, .commit (h ++ [y]))
        fun a ↦ (dg, .asked a) := rfl

theorem astep_opening (dg : Fin N → Digest) (a : A) (i : I) (h : List KeccakState) (y : KeccakState) :
    astep c₁ pub c₂ ω (dg, .opening a i h) (.inr (.inl y)) =
      rstep (advance (c₂ ω dg a i) (h ++ [y])) .inr (dg, .opening a i (h ++ [y]))
        fun o ↦ (dg, .done a i o) := rfl

theorem astep_asked (dg : Fin N → Digest) (a : A) (i : I) :
    astep c₁ pub c₂ ω (dg, .asked a) (.inr (.inr i)) =
      rstep (c₂ ω dg a i) .inr (dg, .opening a i []) fun o ↦ (dg, .done a i o) := rfl

end Step

/-! ## Driving one phase -/

/-- **Driving the oracle through one phase is running the phase's computation**: if the oracle's step on an answer
replays `c` (`hstep`), then from a state at `c` after the answers `h`, `k` calls (at least `c`'s after `h`) run the
rest of `c` against the lazily sampled permutation, the oracle stopping in `stop` of its output. -/
theorem run_driveA (D : DataOracle Ω (ADS N A I Out) (ADQ N I) (ADA P Out) N) (ω : Ω) {β : Type}
    (c : OracleComp (KeccakState →ₒ KeccakState) β) (g : β → P ⊕ Out) (run : List KeccakState → ADS N A I Out)
    (stop : β → ADS N A I Out)
    (hstep : ∀ h y, D.step ω (run h) (.inr (.inl y)) = rstep (advance c (h ++ [y])) g (run (h ++ [y])) stop) :
    ∀ (c' : OracleComp (KeccakState →ₒ KeccakState) β) (k : ℕ), QueryCostAtMost c' (fun _ ↦ 1) k →
      ∀ (h : List KeccakState) (E : PermutationEdges KeccakState), advance c h = c' →
        (simulateQ (worldImpl D ω fun _ ↦ []) (driveA (N := N) (I := I) k (rstep c' g (run h) stop).1)).run
            (E, (rstep c' g (run h) stop).2) =
          (fun p ↦ (some (g p.1), (p.2, stop p.1))) <$> (simulateQ lazyFwd c').run E := by
  intro c'
  induction c' using OracleComp.inductionOn with
  | pure b =>
    intro k _ h E _
    cases k <;> simp [rstep, head_pure, driveA]
  | query_bind t κ ih =>
    intro k hk h E hc
    rw [isWeightBound_query_bind_iff] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk2 : ∀ u, QueryCostAtMost (κ u) (fun _ ↦ 1) k := fun u ↦ by simpa using hk.2 u
    have hr : rstep ((liftM ((KeccakState →ₒ KeccakState).query t) : OracleComp (KeccakState →ₒ KeccakState)
        KeccakState) >>= κ) g (run h) stop = (.inl t, run h) := rfl
    rw [hr]
    simp only [driveA, fwd]
    rw [run_query_bind, run_query_bind]
    erw [worldImpl_inl_run]
    rw [bind_map_left, map_bind]
    refine bind_congr fun p ↦ ?_
    simp only [adataQ]
    rw [run_query_bind]
    have hadv : advance c (h ++ [p.1]) = κ p.1 := by
      rw [advance_concat, hc, feed_query_bind]
    change (pure ((D.step ω (run h) (.inr (.inl p.1))).1, (p.2, (D.step ω (run h) (.inr (.inl p.1))).2)) >>= _)
      = _
    rw [pure_bind, hstep, hadv]
    exact ih p.1 k (hk2 p.1) (h ++ [p.1]) p.2 hadv

/-! ## The game's run -/

/-- **The adaptive run, by reference**: the first phase `c₁` against the permutation, `mid` on its public output,
the second phase `c₂` on the input, `post` on its output; all from the edges `E`. -/
def adaptRef {σ : Type} (c₁ : OracleComp (KeccakState →ₒ KeccakState) A) (pub : A → P)
    (c₂ : A → I → OracleComp (KeccakState →ₒ KeccakState) Out)
    (mid : P → OracleComp RandomPermutationOracles (Bool ⊕ (σ × I)))
    (post : σ → Out → OracleComp RandomPermutationOracles Bool) (E : PermutationEdges KeccakState) :
    ProbComp Bool :=
  (simulateQ lazyFwd c₁).run E >>= fun p ↦
    (simulateQ lazyRandomPermutationOracles (mid (pub p.1))).run p.2 >>= fun q ↦
      match q.1 with
      | .inl b => pure b
      | .inr (st, i) => (simulateQ lazyFwd (c₂ p.1 i)).run q.2 >>= fun u ↦
          (simulateQ lazyRandomPermutationOracles (post st u.1)).run' u.2

variable (c₁ : Ω → (Fin N → Digest) → OracleComp (KeccakState →ₒ KeccakState) A) (pub : A → P)
  (c₂ : Ω → (Fin N → Digest) → A → I → OracleComp (KeccakState →ₒ KeccakState) Out)
  (rev : I → Out → Finset (Fin N)) (ω : Ω)

/-- **The game run** from any state is the reference run, when the first phase makes at most `Q₁` calls and the
second at most `Q₂ i` on the input `i`. -/
theorem run_adaptG {σ : Type} (Q₁ : ℕ) (Q₂ : I → ℕ) (mid : P → OracleComp RandomPermutationOracles (Bool ⊕ (σ × I)))
    (post : σ → Out → OracleComp RandomPermutationOracles Bool)
    (hQ₁ : ∀ dg, QueryCostAtMost (c₁ ω dg) (fun _ ↦ 1) Q₁)
    (hQ₂ : ∀ dg a i, QueryCostAtMost (c₂ ω dg a i) (fun _ ↦ 1) (Q₂ i)) (dg : Fin N → Digest)
    (E : PermutationEdges KeccakState) (s : ADS N A I Out) :
    (simulateQ (worldImpl (adaptOracle c₁ pub c₂ rev) ω fun _ ↦ []) (adaptG Q₁ Q₂ mid post dg)).run' (E, s) =
      adaptRef (c₁ ω dg) pub (c₂ ω dg) mid post E := by
  set D := adaptOracle c₁ pub c₂ rev
  have h1 := run_driveA D ω (c₁ ω dg) (fun a ↦ (Sum.inl (pub a) : P ⊕ Out))
    (fun h ↦ ((dg, APh.commit h) : ADS N A I Out)) (fun a ↦ ((dg, APh.asked a) : ADS N A I Out))
    (fun h y ↦ astep_commit c₁ pub c₂ ω dg h y) (c₁ ω dg) Q₁ (hQ₁ dg) [] E rfl
  unfold adaptG
  rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind]
  simp only [adataQ]
  rw [simulateQ_spec_query]
  change Prod.fst <$> (pure ((D.step ω s (.inl dg)).1, (E, (D.step ω s (.inl dg)).2)) >>= _) = _
  rw [pure_bind]
  change Prod.fst <$> ((simulateQ (worldImpl D ω fun _ ↦ []) (driveA Q₁ (rstep (c₁ ω dg)
    (fun a ↦ (Sum.inl (pub a) : P ⊕ Out)) ((dg, APh.commit []) : ADS N A I Out)
    fun a ↦ ((dg, APh.asked a) : ADS N A I Out)).1 >>= _)).run (E, (rstep (c₁ ω dg)
    (fun a ↦ (Sum.inl (pub a) : P ⊕ Out)) ((dg, APh.commit []) : ADS N A I Out)
    fun a ↦ ((dg, APh.asked a) : ADS N A I Out)).2)) = _
  rw [simulateQ_bind, StateT.run_bind, h1, bind_map_left, map_bind]
  unfold adaptRef
  refine bind_congr fun p ↦ ?_
  simp only
  rw [simulateQ_bind, StateT.run_bind]
  erw [run_liftComp_worldImpl]
  rw [bind_map_left, map_bind]
  refine bind_congr fun q ↦ ?_
  obtain ⟨e, E₂⟩ := q
  rcases e with b | ⟨st, i⟩
  · simp
  · simp only
    have h2 := run_driveA D ω (c₂ ω dg p.1 i) (Sum.inr : Out → P ⊕ Out)
      (fun h ↦ ((dg, APh.opening p.1 i h) : ADS N A I Out)) (fun o ↦ ((dg, APh.done p.1 i o) : ADS N A I Out)) (fun h y ↦ astep_opening c₁ pub c₂ ω dg p.1 i h y) (c₂ ω dg p.1 i) (Q₂ i)
      (hQ₂ dg p.1 i) [] E₂ rfl
    rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    change Prod.fst <$> (pure ((D.step ω (dg, .asked p.1) (.inr (.inr i))).1,
      (E₂, (D.step ω (dg, .asked p.1) (.inr (.inr i))).2)) >>= _) = _
    rw [pure_bind]
    change Prod.fst <$> ((simulateQ (worldImpl D ω fun _ ↦ []) (driveA (Q₂ i) (rstep (c₂ ω dg p.1 i)
      (Sum.inr : Out → P ⊕ Out) ((dg, APh.opening p.1 i []) : ADS N A I Out)
      fun o ↦ ((dg, APh.done p.1 i o) : ADS N A I Out)).1 >>= _)).run (E₂, (rstep (c₂ ω dg p.1 i)
      (Sum.inr : Out → P ⊕ Out) ((dg, APh.opening p.1 i []) : ADS N A I Out)
      fun o ↦ ((dg, APh.done p.1 i o) : ADS N A I Out)).2)) = _
    rw [simulateQ_bind, StateT.run_bind, h2, bind_map_left, map_bind]
    refine bind_congr fun u ↦ ?_
    simp only
    erw [run_liftComp_worldImpl]
    rw [Functor.map_map, StateT.run'_eq]

/-! ## The game's calls of `π`, `π⁻¹` -/

/-- Driving the oracle `k` calls makes at most `k` calls of `π`. -/
theorem queryCost_driveA : ∀ (k : ℕ) (a : ADA P Out),
    QueryCostAtMost (driveA (N := N) (I := I) k a)
      (permCost (S := KeccakState) (DQ := ADQ N I) (DA := ADA P Out)) k
  | _, .inr o => by simp only [driveA]; trivial
  | 0, .inl _ => by simp only [driveA]; trivial
  | k + 1, .inl x => by
    simp only [driveA, fwd, adataQ]
    rw [isWeightBound_query_bind_iff]
    refine ⟨le_add_self, fun y ↦ ?_⟩
    rw [isWeightBound_query_bind_iff]
    refine ⟨Nat.zero_le _, fun a ↦ ?_⟩
    exact (queryCost_driveA k a).mono (by simp [permCost])

/-- **The adaptive game's calls**: at most `Qm + Qq + Q₁ + V` calls of `π`, `π⁻¹`, `mid` making at most `Qm`,
`post` at most `Qq`, every `Q₂ i ≤ V`. -/
theorem queryCost_adaptG {σ : Type} (Q₁ : ℕ) (Q₂ : I → ℕ) {V Qm Qq : ℕ} (hV : ∀ i, Q₂ i ≤ V)
    (mid : P → OracleComp RandomPermutationOracles (Bool ⊕ (σ × I)))
    (post : σ → Out → OracleComp RandomPermutationOracles Bool)
    (hmid : ∀ c, QueryCostAtMost (mid c) permutationCallCost Qm)
    (hpost : ∀ st o, QueryCostAtMost (post st o) permutationCallCost Qq) (dg : Fin N → Digest) :
    QueryCostAtMost (adaptG Q₁ Q₂ mid post dg)
      (permCost (S := KeccakState) (DQ := ADQ N I) (DA := ADA P Out)) (Qm + Qq + Q₁ + V) := by
  unfold adaptG
  simp only [adataQ]
  rw [isWeightBound_query_bind_iff]
  refine ⟨Nat.zero_le _, fun a ↦ ?_⟩
  refine ((queryCost_driveA Q₁ a).bind (b := Qm + Qq + V) fun r ↦ ?_).mono (by simp [permCost]; omega)
  rcases r with _ | com | o
  · trivial
  · refine ((queryCost_liftComp (mid com) (hmid com)).bind (b := Qq + V) fun e ↦ ?_).mono (by omega)
    rcases e with b | ⟨st, i⟩
    · trivial
    · simp only
      rw [isWeightBound_query_bind_iff]
      refine ⟨Nat.zero_le _, fun a ↦ ?_⟩
      refine ((queryCost_driveA (Q₂ i) a).bind (b := Qq) fun r ↦ ?_).mono (by simp [permCost]; have := hV i; omega)
      rcases r with _ | c | o
      · trivial
      · trivial
      · exact queryCost_liftComp (post st o) (hpost st o)
  · trivial

end Run

end

end V5zCore.PlainZkTable
