module

public import PcsUse.Zk.Step.RunIdealInv
public import PcsUse.Zk.Step.RefuseBound
public import Base.Rpm.Weight

/-!
# The run against the ideal opening: the environment's choice

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/RunIdealChoice.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`.

`choice_step_proved`: after the choice of an environment of at most `Q` calls, an event that is
bounded whenever the choice leaves states of bounded size with the invariant of the simulator
(`SimInv`) is bounded, with the error of the calls of the choice.

* `simInv_init`, `sized3_init`: the first states have the invariant and size `0`.
* `choiceErr`: the error of `B` calls of an environment of at most `Q` calls; `choiceErr_step`:
  the error of a call and of the calls after it.
* `choice_query`: one call of the choice, then the rest of it.
* `choice_run_le`: by induction on the environment, with the budget left and the size of the
  states.
-/

@[expose] public section

-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The first states -/

omit [ZkLayout] [ZkLayoutFacts] in
/-- **The first states have the invariant of the simulator**: no edge and no answer. -/
theorem simInv_init : SimInv (Common.SimState.init Common.KState320.zero) ∅ := by
  refine ⟨fun x hx ↦ absurd rfl hx, fun x y hl ↦ ?_, fun x y hl ↦ ?_, fun x y hc ↦ ?_⟩
  · have h : (none : Option Common.KState320) = some y := hl
    exact absurd h (by simp)
  · have h : (none : Option Common.KState320) = some y := hl
    exact absurd h (by simp)
  · have h : (none : Option Common.KState320) = some y := hc
    exact absurd h (by simp)

omit [ZkLayoutFacts] in
/-- **The first states have size `0`**, the first rooted state counted. -/
theorem sized3_init : Sized3 0 (Common.SimState.init Common.KState320.zero) ∅ :=
  ⟨sized_init, Nat.le_refl 1⟩

/-! ## The error of the calls of the choice -/

/-- **The error of `B` calls of an environment of at most `Q` calls**: a fresh answer of `F`
has a zero challenge, `1 / 2^192` a call; or the invariant of the simulator is lost by a
coincidence of capacities, at most `(2 Q + 3) / 2^512` a call. -/
noncomputable def choiceErr (Q B : Nat) : ℝ :=
  (B : ℝ) / 2 ^ 192 + (B : ℝ) * (2 * Q + 3) / 2 ^ 512

omit [ZkLayout] [ZkLayoutFacts] in
/-- The error of a call from states of size at most that of the budget, and of the calls after
it, is at most the error of them all, the denominators being any. -/
theorem choiceErr_step_real (P D a N M Q : ℝ) (hD : 0 < D) (ha : 0 ≤ a) (hN : N ≤ Q) :
    a * (1 / P + (2 * N + 2) * (1 / D)) + (M / P + M * (2 * Q + 3) / D) ≤
      (a + M) / P + (a + M) * (2 * Q + 3) / D := by
  have e : (a + M) / P + (a + M) * (2 * Q + 3) / D -
      (a * (1 / P + (2 * N + 2) * (1 / D)) + (M / P + M * (2 * Q + 3) / D)) =
        a * (2 * (Q - N) + 1) / D := by
    ring
  have hQN : 0 ≤ Q - N := sub_nonneg.mpr hN
  have h : 0 ≤ a * (2 * (Q - N) + 1) / D := by positivity
  linarith

/-- **The error of a call and of the calls after it is at most the error of them all**, from
states of size `N` with a budget `B`, `N + B ≤ Q`. -/
theorem choiceErr_step {N B Q a : Nat} (hNB : N + B ≤ Q) (h : a ≤ B) :
    (a : ℝ≥0∞) * (1 / 2 ^ 192 + ((2 * N + 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512)) +
        ENNReal.ofReal (choiceErr Q (B - a)) ≤ ENNReal.ofReal (choiceErr Q B) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le h
  have h0 : 0 ≤ choiceErr Q M := by
    unfold choiceErr
    positivity
  have hN : (N : ℝ) ≤ Q := Nat.cast_le.mpr (by omega)
  rw [Nat.add_sub_cancel_left, callErr_eq_ofReal, ← ENNReal.ofReal_add (by positivity) h0]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold choiceErr
  rw [Nat.cast_add a M]
  exact choiceErr_step_real _ _ _ _ _ _ (by positivity) (Nat.cast_nonneg a) hN

/-! ## A call of the choice -/

/-- **A call of the choice, then the rest of it.** From states of size `N` with the invariant of
the simulator and a budget `B`, `N + B ≤ Q`: if the event after the rest of the choice has
probability at most `β` and the error of the budget left, from the states with the invariant
that the call leaves, then the event after the call and the rest has probability at most `β` and
the error of the budget. -/
theorem choice_query {γ : Type} (G : (γ × RomSim) × RomCache → ProbComp Prop) (t : LSpec.Domain)
    (f : LSpec.Range t → OracleComp LSpec γ) {N B Q : Nat} {s : RomSim} {c : RomCache}
    {β : ℝ≥0∞} (hNB : N + B ≤ Q) (hB : callCost t ≤ B) (hs : Sized3 N s c) (hinv : SimInv s c)
    (ih : ∀ u s' c', Sized3 (N + callCost t) s' c' → SimInv s' c' →
      Pr{let b ← runS (f u) s' c' >>= G}[b] ≤
        β + ENNReal.ofReal (choiceErr Q (B - callCost t))) :
    Pr{let b ← runS (liftM (LSpec.query t) >>= f) s c >>= G}[b] ≤
      β + ENNReal.ofReal (choiceErr Q B) := by
  obtain ⟨hsz, hq⟩ := query_inv t hs hinv
  rw [runS_bind, bind_assoc]
  have h' := prEvent_bind_le_prEvent_add_of_support (runS (liftM (LSpec.query t)) s c)
    (fun w ↦ runS (f w.1.1) w.1.2 w.2 >>= G) (fun w ↦ ¬SimInv w.1.2 w.2) (fun b ↦ b)
    (ε := β + ENNReal.ofReal (choiceErr Q (B - callCost t)))
    (by
      simp only [id_map']
      exact fun w hw hw' ↦ ih w.1.1 w.1.2 w.2 (hsz w hw) (not_not.mp hw'))
  simp only [id_map'] at h'
  refine h'.trans ((add_le_add hq le_rfl).trans ?_)
  rw [add_left_comm]
  exact add_le_add le_rfl (choiceErr_step hNB hB)

/-! ## The choice -/

/-- **The choice from any states**, by induction on the environment. From states of size `N`
with the invariant of the simulator, for an environment whose three phases cost at most `B`
together, `N + B ≤ Q`: an event that has probability at most `β` and `Q₂ / 2^192` whenever the
choice leaves states of size `Q₁` with the invariant and chooses its point in at most `Q₂` calls,
`Q₁ + Q₂ ≤ Q`, has after the choice probability at most `β` and the error of `B` calls. -/
theorem choice_run_le {Q : Nat} (K : EnvChoice × (RomSim × RomCache) → ProbComp Prop)
    (β : ℝ≥0∞)
    (h : ∀ (c : EnvChoice × (RomSim × RomCache)) (Q₁ Q₂ : Nat), Q₁ + Q₂ ≤ Q →
      Sized3 Q₁ c.2.1 c.2.2 → SimInv c.2.1 c.2.2 →
      (∀ commitment, Common.QueryCostAtMost (lazyOps.env (c.1.choosePoint commitment)) callCost
        Q₂) →
      Pr{let b ← K c}[b] ≤ β + ENNReal.ofReal ((Q₂ : ℝ) / 2 ^ 192))
    (D : OracleComp ESpec EnvChoice) (B N : Nat) (s : RomSim) (c : RomCache)
    (hNB : N + B ≤ Q) (hs : Sized3 N s c) (hinv : SimInv s c)
    (hD : ∀ commitment proof, Common.QueryCostAtMost
      (D >>= fun c ↦ c.choosePoint commitment >>= fun pd ↦ pd.2 proof) envCost B) :
    Pr{let b ← runS (lazyOps.env D) s c >>= fun r ↦ K (r.1.1, (r.1.2, r.2))}[b] ≤
      β + ENNReal.ofReal (choiceErr Q B) := by
  induction D using OracleComp.inductionOn generalizing B N s c with
  | pure choice =>
    have e : runS (lazyOps.env (pure choice : OracleComp ESpec EnvChoice)) s c =
        pure ((choice, s), c) := by
      rw [lazyOps_env, embedE_pure]
      exact runS_pure choice s c
    rw [e, pure_bind]
    refine (h (choice, (s, c)) N B hNB hs hinv fun commitment ↦ ?_).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    · exact embedE_cost callCost askE_callCost _ B
        ((by simpa using hD commitment none : Common.QueryCostAtMost
          (choice.choosePoint commitment >>= fun pd ↦ pd.2 none) envCost B).of_bind)
    · unfold choiceErr
      exact le_add_of_nonneg_right (by positivity)
  | query_bind t k ih =>
    have hD' : ∀ commitment proof, envCost t ≤ B ∧ ∀ u, Common.QueryCostAtMost
        (k u >>= fun c ↦ c.choosePoint commitment >>= fun pd ↦ pd.2 proof) envCost
          (B - envCost t) := fun commitment proof ↦
      (Common.isWeightBound_query_bind_iff _ _ _ _).mp (by
        simpa only [bind_assoc] using hD commitment proof)
    have hB : envCost t ≤ B := (hD' ⟨default, 0⟩ none).1
    rw [lazyOps_env, embedE_bind]
    have hq : embedE (liftM (ESpec.query t) : OracleComp ESpec (ESpec.Range t)) = askE t := by
      simp [embedE]
    rw [hq]
    rcases t with t | ⟨data, digest⟩
    · have hc : callCost (.inl t) = envCost (.inl t) := by
        rcases t with _ | _ | _ <;> rfl
      refine choice_query _ (.inl t) (fun r ↦ embedE (k r)) hNB (hc ▸ hB) hs hinv
        fun u s' c' hs' hinv' ↦ ?_
      rw [hc]
      exact ih u _ _ s' c' (by omega) (hc ▸ hs') hinv' fun commitment proof ↦
        (hD' commitment proof).2 u
    · have hB2 : 2 ≤ B := hB
      have e : askE (.inr (data, digest)) >>= (fun r ↦ embedE (k r)) =
          liftM (LSpec.query (.inl (.inr (.inl data)))) >>= fun _ ↦
            liftM (LSpec.query (.inr (.inl (data, digest)))) >>= fun r ↦ embedE (k r) := by
        simp only [askE, bind_assoc]
        rfl
      rw [e]
      refine choice_query _ (.inl (.inr (.inl data))) _ hNB (by simp only [callCost]; omega) hs
        hinv fun u s' c' hs' hinv' ↦ ?_
      have hNB' : N + callCost (.inl (.inr (.inl data)) : LSpec.Domain) + (B - 1) ≤ Q := by
        simp only [callCost]; omega
      have h2 := choice_query (fun r ↦ K (r.1.1, (r.1.2, r.2))) (.inr (.inl (data, digest)))
        (fun r ↦ embedE (k r)) hNB' (by simp only [callCost]; omega) hs' hinv'
        fun u' s'' c'' hs'' hinv'' ↦ by
          have := ih u' (B - 2) (N + 2) s'' c'' (by omega) (by simpa [callCost] using hs'')
            hinv'' fun commitment proof ↦ (hD' commitment proof).2 u'
          simpa [callCost, envCost, show B - 1 - 1 = B - 2 by omega] using this
      simpa [callCost] using h2

/-- **The environment's choice.** Let an event after the choice have probability at most `β`
plus `Q₂ / 2^192` whenever the choice leaves states of size `Q₁` with the invariant of the
simulator and chooses its point in at most `Q₂` calls, `Q₁ + Q₂ ≤ Q`. Then after the choice of a
environment of at most `Q` calls the event has probability at most `β`, `Q / 2^192` and the
coincidences of capacities: a call of the choice is paid once, by the invariant if the choice
makes it and by the event if it is left for the point. -/
theorem choice_step_proved {env : Environment} {Q : Nat}
    (hD : env.CallsAtMost Q)
    (K : EnvChoice × (RomSim × RomCache) → ProbComp Prop) (β : ℝ≥0∞)
    (h : ∀ (c : EnvChoice × (RomSim × RomCache)) (Q₁ Q₂ : Nat), Q₁ + Q₂ ≤ Q →
      Sized3 Q₁ c.2.1 c.2.2 → SimInv c.2.1 c.2.2 →
      (∀ commitment, Common.QueryCostAtMost (lazyOps.env (c.1.choosePoint commitment)) callCost
        Q₂) →
      Pr{let b ← K c}[b] ≤ β + ENNReal.ofReal ((Q₂ : ℝ) / 2 ^ 192)) :
    Pr{let b ← choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅) >>=
        K}[b] ≤
      β + ENNReal.ofReal ((Q : ℝ) / 2 ^ 192 + (Q : ℝ) * (2 * Q + 3) / 2 ^ 512) := by
  have hrun := choice_run_le K β h env Q 0 _ _ (by omega) sized3_init simInv_init hD
  rw [choiceRun, inRom_run, bind_map_left]
  exact hrun

end LeanPcs.Zk.Masked

end
