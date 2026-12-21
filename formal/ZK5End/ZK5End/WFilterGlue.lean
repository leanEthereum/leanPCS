-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW` with `T` simulated first): `AdaptGlueW`'s reduction of `AdaptiveSimW2` to `AdaptOne wLayout`
-- with `T`'s leaves kept private behind `T`'s prover's own forward calls (`emulate2`, `EmulateShadow.lean`).
import ZK5End.WFilterLog
import ZK5End.NoConfStart

/-!
# `W`'s step with `T`'s prover's calls in front of `T`'s leaves

`AdaptGlueW` keeps `T`'s programmed leaves `vOf x` private (`emulate`), which needs them not to conflict with the
state (`NoConf`); `T`'s prover, run on the fake table before the leaves are programmed, may already have called an
opened leaf's first input (the edge it made then shadows the programmed one). Here `W`'s environment logs `T`'s
prover's forward calls (`logRun`) and keeps privately, for forward calls, **the log in front of the leaves**
(`emulate2 (log ++ vOf x) (vOf x)`, `postL`): a forward call the prover made is answered as the oracle answers it
(the oracle's own edge comes first), so the shadowed leaves cost nothing.

* **`coreP_eqL`**: the hybrid's run is `bodyX` with the log (`postPreL`), then `progK`, programming `vOf` (the log is
  dropped: `fst_logRun`).
* **`within_tl2`**: programming `vOf x` is within the expected `emuErr2` of the private lookup, charged `1` where the
  lookups do not agree (`Agree`).
* **`adaptiveSimW2_of_noConfL`**: `AdaptiveSimW2` from `AdaptOne wLayout` and **`NoConfBoundWL`** (the lookups
  disagree with probability at most `κ Q`), within `epsW ε κ` (`AdaptGlueW`'s form).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd (CloseF StateIndep)
open V5zCore.PlainZkTable.Emulate (PE emulate2 Agree δ close_prog_emulate2 close_emulate_prog2 cInv)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT.GlueW

noncomputable section

/-! ### Programming against the private lookup with a forward list -/

section Emu2

variable {β : Type} (V Vf : β → PE) (tl : β → OracleComp RandomPermutationOracles Bool)

/-- **The private continuation**: the tail with the outcome's edges kept private, forward calls looked up in
`Vf`, inverse calls in `V`. -/
def emuK2 : Bool ⊕ β → StateT SimState ProbComp Bool
  | .inl b => pure b
  | .inr x => liftSim (simulateQ (emulate2 (Vf x) (V x)) (tl x))

/-- **The emulation's error at an outcome**: `2 Qt δ` if the outcome is `ok`, the lookups agree and all fits below
`Lmax`, else `1`. -/
def emuErr2 (ok : β → Prop) (Qt Lmax : ℕ) : (Bool ⊕ β) × SimState → ℝ≥0∞
  | (.inl _, _) => 0
  | (.inr x, s) => by
    classical
    exact if ok x ∧ Agree (V x) (Vf x) s.2 s.1 ∧ s.1.length + (V x).length + s.2.length + Qt ≤ Lmax then
      2 * Qt * δ (V x) Lmax else 1

variable {V Vf tl}

theorem run'_emuK2 (x : β) (s : SimState) :
    (emuK2 V Vf tl (.inr x)).run' s =
      (fun z ↦ z.1) <$> ((fun z ↦ (z.1, z.2.1)) <$>
        (simulateQ V5zCore.PlainZkTable.Emulate.progImpl
          (simulateQ (emulate2 (Vf x) (V x)) (tl x))).run (s.1, s.2)) := by
  rw [Functor.map_map, progImpl_eq]
  simp [emuK2, liftSim, StateT.run'_eq]

theorem close_K2 {ok : β → Prop} {Qt Lmax : ℕ} (hL : Lmax < Fintype.card KeccakState)
    (hQ : ∀ x, ok x → QueryCostAtMost (tl x) permutationCallCost Qt) (z : (Bool ⊕ β) × SimState) :
    CloseF ((progK V tl z.1).run' z.2) ((emuK2 V Vf tl z.1).run' z.2) (emuErr2 V Vf ok Qt Lmax z) ∧
      CloseF ((emuK2 V Vf tl z.1).run' z.2) ((progK V tl z.1).run' z.2) (emuErr2 V Vf ok Qt Lmax z) := by
  rcases z with ⟨b | x, s⟩
  · exact ⟨(CloseF.refl _).mono bot_le, (CloseF.refl _).mono bot_le⟩
  · simp only [emuErr2]
    split_ifs with h
    · obtain ⟨hok, hA, hlen⟩ := h
      rw [run'_progK, run'_emuK2]
      refine ⟨?_, ?_⟩
      · refine (MerkleHide.CloseF.map
          (close_prog_emulate2 (V x) (Vf x) s.2 hL (tl x) (hQ x hok) s.1 hA hlen) _).mono ?_
        calc (Qt : ℝ≥0∞) * δ (V x) Lmax = 1 * Qt * δ (V x) Lmax := by ring
          _ ≤ 2 * Qt * δ (V x) Lmax := by gcongr; norm_num
      · exact MerkleHide.CloseF.map (close_emulate_prog2 (V x) (Vf x) s.2 hL (tl x) (hQ x hok) s.1 hA hlen) _
    · exact ⟨CloseF.of_one_le le_rfl, CloseF.of_one_le le_rfl⟩

/-- **Programming the edges of an outcome is within the expected `emuErr2` of the private lookup.** -/
theorem within_tl2 {ok : β → Prop} {Qt Lmax : ℕ} (hL : Lmax < Fintype.card KeccakState)
    (hQ : ∀ x, ok x → QueryCostAtMost (tl x) permutationCallCost Qt) (X : StateT SimState ProbComp (Bool ⊕ β))
    (s : SimState) :
    Within ((X >>= progK V tl).run' s) ((X >>= emuK2 V Vf tl).run' s)
      (∑' z, Pr{let y ← X.run s}[y = z] * emuErr2 V Vf ok Qt Lmax z) := by
  have e : ∀ k : Bool ⊕ β → StateT SimState ProbComp Bool,
      (X >>= k).run' s = X.run s >>= fun z ↦ (k z.1).run' z.2 := by
    intro k
    simp only [StateT.run'_eq, StateT.run_bind, map_bind]
  rw [e, e]
  exact within_of_closeF (CloseF.bind_left _ _ fun z ↦ (close_K2 hL hQ z).1)
    (CloseF.bind_left _ _ fun z ↦ (close_K2 hL hQ z).2)

variable (V Vf)

/-- **A bad outcome for the emulation**: a tail not `ok`, lookups that disagree, or no fit below `Lmax`. -/
def EmuBad2 (ok : β → Prop) (Qt Lmax : ℕ) : (Bool ⊕ β) × SimState → Prop
  | (.inl _, _) => False
  | (.inr x, s) => ¬ (ok x ∧ Agree (V x) (Vf x) s.2 s.1 ∧ s.1.length + (V x).length + s.2.length + Qt ≤ Lmax)

theorem emuErr2_le (ok : β → Prop) (Qt Lmax n : ℕ) (hV : ∀ x, (V x).length ≤ n) (z : (Bool ⊕ β) × SimState) :
    emuErr2 V Vf ok Qt Lmax z ≤ 2 * Qt * (n * cInv KeccakState Lmax) +
      (by classical exact if EmuBad2 V Vf ok Qt Lmax z then 1 else 0) := by
  classical
  rcases z with ⟨b | x, s⟩
  · exact zero_le
  · by_cases h : ok x ∧ Agree (V x) (Vf x) s.2 s.1 ∧ s.1.length + (V x).length + s.2.length + Qt ≤ Lmax
    · have e1 : emuErr2 V Vf ok Qt Lmax (.inr x, s) = 2 * Qt * δ (V x) Lmax := by
        simp only [emuErr2]; exact if_pos h
      have e2 : (if EmuBad2 V Vf ok Qt Lmax (.inr x, s) then (1 : ℝ≥0∞) else 0) = 0 :=
        if_neg (by simp only [EmuBad2]; exact not_not.2 h)
      rw [e1, e2, add_zero]
      show 2 * (Qt : ℝ≥0∞) * ((V x).length * cInv KeccakState Lmax) ≤ _
      gcongr
      exact_mod_cast hV x
    · have e1 : emuErr2 V Vf ok Qt Lmax (.inr x, s) = 1 := by
        simp only [emuErr2]; exact if_neg h
      have e2 : (if EmuBad2 V Vf ok Qt Lmax (.inr x, s) then (1 : ℝ≥0∞) else 0) = 1 :=
        if_pos (by simp only [EmuBad2]; exact h)
      rw [e1, e2]
      exact le_add_self

/-- **The emulation's expected error** is at most `2 Qt n / (|state| − Lmax)` plus the probability of a bad
outcome. -/
theorem tsum_emuErr2_le (ok : β → Prop) (Qt Lmax n : ℕ) (hV : ∀ x, (V x).length ≤ n)
    (X : ProbComp ((Bool ⊕ β) × SimState)) :
    ∑' z, Pr{let y ← X}[y = z] * emuErr2 V Vf ok Qt Lmax z ≤
      2 * Qt * (n * cInv KeccakState Lmax) + Pr{let z ← X}[EmuBad2 V Vf ok Qt Lmax z] := by
  classical
  calc ∑' z, Pr{let y ← X}[y = z] * emuErr2 V Vf ok Qt Lmax z
      ≤ ∑' z, Pr{let y ← X}[y = z] * (2 * Qt * (n * cInv KeccakState Lmax) +
          if EmuBad2 V Vf ok Qt Lmax z then 1 else 0) :=
        ENNReal.tsum_le_tsum fun z ↦ by gcongr; exact emuErr2_le V Vf ok Qt Lmax n hV z
    _ = 2 * Qt * (n * cInv KeccakState Lmax) + Pr{let z ← X}[EmuBad2 V Vf ok Qt Lmax z] := by
        simp only [mul_add, mul_ite, mul_one, mul_zero]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul,
          prEvent_eq_tsum_ite X]

end Emu2

theorem queryCost_emulate2 (Vf Vi : PE) {α : Type} {X : OracleComp RandomPermutationOracles α} {Q : ℕ}
    (h : QCR X Q) : QCR (simulateQ (emulate2 Vf Vi) X) Q := by
  refine isWeightBound_simulateQ (emulate2 Vf Vi) permutationCallCost permutationCallCost (fun t ↦ ?_) h
  rcases t with n | (x | y)
  · exact isWeightBound_query permutationCallCost (.inl n)
  · simp only [emulate2]
    split
    · exact isWeightBound_pure _ _ _
    · exact isWeightBound_query permutationCallCost _
  · simp only [emulate2]
    split
    · exact isWeightBound_pure _ _ _
    · exact isWeightBound_query permutationCallCost _

/-! ### `W`'s environment, `T`'s prover logged -/

/-- `T`'s opening's outcome before its leaves, with `T`'s prover's log. -/
abbrev TInL (σ₄ : Type) : Type := TIn σ₄ × PE

variable {σ₁ σ₂ σ₃ σ₄ : Type}

/-- The edges programmed: `T`'s opened leaves. -/
def vL (x : TInL σ₄) : PE := vOf x.1

/-- The forward list kept private: `T`'s prover's log in front of `T`'s opened leaves. -/
def vfL (x : TInL σ₄) : PE := x.2 ++ vOf x.1

/-- What follows `T`'s leaves. -/
def tTailL (post₂ : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (x : TInL σ₄) :
    OracleComp RandomPermutationOracles Bool :=
  tTail post₂ x.1

/-- The log dropped. -/
def outFst : Bool ⊕ TInL σ₄ → Bool ⊕ TIn σ₄ := Sum.map id Prod.fst

/-- **`W`'s `post`, `T`'s leaves kept private behind `T`'s prover's log**: `post₁`, `T`'s fake table, its opening
logged, `post₂` under `emulate2`. -/
def postL (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (post₂ : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (q : σ₃ × TH)
    (o : Option Compile.Proof) : OracleComp RandomPermutationOracles Bool := do
  let e₃ ← post₁ q.1 o
  match e₃ with
  | .inl b => pure b
  | .inr (st₄, cT, clT) => do
    let table ← fakeTable tLayout clT q.2.2.2 cT.ood
    let p ← logRun (proveClaimWith queryPermutation nonceFuel
      ⟨height tLayout.n, stackWordFast tLayout.n logInvRate table, q.2.2.1.toArray⟩ table cT clT)
    simulateQ (emulate2 (vfL ((q.2, st₄, cT, clT, table, p.1), p.2)) (vL ((q.2, st₄, cT, clT, table, p.1), p.2)))
      (tTailL post₂ ((q.2, st₄, cT, clT, table, p.1), p.2))

/-- **`W`'s `post`, run to `T`'s proof and its log.** -/
def postPreL (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (q : σ₃ × TH) (o : Option Compile.Proof) : StateT SimState ProbComp (Bool ⊕ TInL σ₄) := do
  let e₃ ← liftSim (post₁ q.1 o)
  match e₃ with
  | .inl b => pure (.inl b)
  | .inr (st₄, cT, clT) => do
    let table ← liftSim (fakeTable tLayout clT q.2.2.2 cT.ood)
    let p ← liftSim (logRun (proveClaimWith queryPermutation nonceFuel
      ⟨height tLayout.n, stackWordFast tLayout.n logInvRate table, q.2.2.1.toArray⟩ table cT clT))
    pure (.inr ((q.2, st₄, cT, clT, table, p.1), p.2))

variable (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
  (post₂ : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)

theorem liftSim_postL (q : σ₃ × TH) (o : Option Compile.Proof) :
    liftSim (postL post₁ post₂ q o) = postPreL post₁ q o >>= emuK2 vL vfL (tTailL post₂) := by
  unfold postL postPreL
  simp only [liftSim, simulateQ_bind, bind_assoc]
  refine bind_congr fun e ↦ ?_
  rcases e with b | ⟨st₄, cT, clT⟩
  · simp [emuK2]
  · simp only [simulateQ_bind, bind_assoc, pure_bind]
    rfl

/-- **The log dropped, `postPreL` is `postPre`.** -/
theorem postPre_eq_mapL (q : σ₃ × TH) (o : Option Compile.Proof) :
    postPre post₁ q o = outFst <$> postPreL post₁ q o := by
  unfold postPre postPreL
  rw [map_bind]
  refine bind_congr fun e ↦ ?_
  rcases e with b | ⟨st₄, cT, clT⟩
  · simp [outFst]
  · simp only [map_bind, map_pure]
    refine bind_congr fun table ↦ ?_
    conv_lhs => rw [← fst_logRun (proveClaimWith queryPermutation nonceFuel _ table cT clT)]
    rw [liftSim_map', bind_map_left]
    rfl

theorem bodyX_mapL (simX : Bool) (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ ((σ₃ × TH) × Commitment × Claim))) :
    bodyX simX D mid (postPre post₁) = outFst (σ₄ := σ₄) <$> bodyX simX D mid (postPreL post₁) := by
  have h : (postPre post₁ : σ₃ × TH → Option Compile.Proof → StateT SimState ProbComp (Bool ⊕ TIn σ₄)) =
      fun q o ↦ postPreL post₁ q o >>= fun e ↦ pure (outFst e) := by
    funext q o
    rw [postPre_eq_mapL, map_eq_bind_pure_comp]
    rfl
  rw [h, bodyX_bindK simX D mid (postPreL post₁) (fun e ↦ pure (outFst e)) (fun _ ↦ rfl),
    map_eq_bind_pure_comp]
  rfl

/-- **`adaptOne`'s body is `bodyX` with the log, then the private continuation.** -/
theorem adaptOneBody_eqWL (simX : Bool) (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ ((σ₃ × TH) × Commitment × Claim))) :
    adaptOneBody wLayout simX D mid (postL post₁ post₂) =
      bodyX simX D mid (postPreL post₁) >>= emuK2 vL vfL (tTailL post₂) := by
  unfold adaptOneBody bodyX
  simp only [bind_assoc]
  refine bind_congr fun r ↦ ?_
  have h : emuK2 vL vfL (tTailL post₂) =
      verdict (fun x : TInL σ₄ ↦ emuK2 vL vfL (tTailL post₂) (.inr x)) := by
    funext z; rcases z with b | x <;> rfl
  rw [h, bodyR_bind]
  refine bind_congr fun p ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st, c, claim⟩
  · rfl
  · refine bind_congr fun o ↦ ?_
    rw [liftSim_postL, ← h]

/-- **The hybrid's run with the log**: `coreP` is `bodyX` with the log, then programming `vOf`. -/
theorem coreP_eqL (simW : Bool)
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (st₁ : σ₁) (D : Fin wLayout.dataDim → K) :
    coreP post₁ post₂ simW mid₁ mid₂ st₁ D =
      bodyX simW D (midE mid₁ mid₂ st₁) (postPreL post₁) >>= progK vL (tTailL post₂) := by
  unfold coreP
  rw [bodyX_mapL post₁ simW D, bind_map_left]
  refine bind_congr fun e ↦ ?_
  rcases e with b | x <;> rfl

/-! ### The two worlds, mixed over the prefix -/

section Assembly

variable {σ₀ : Type} (pre₀ : OracleComp RandomPermutationOracles σ₀)
  (pre₁ : σ₀ → OracleComp RandomPermutationOracles (Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K))))
  (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
  (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))

/-- **The emulation's expected error** at the prefix's outcome `(st₁, D)` and edges `E₀`, in the world `simW`. -/
def errWL (simW : Bool) (ok : TInL σ₄ → Prop) (Qt Lmax : ℕ) (y : σ₁ × (Fin wLayout.dataDim → K)) (E₀ : Edges) :
    ℝ≥0∞ :=
  ∑' z, Pr{let w ← (bodyX simW y.2 (midE mid₁ mid₂ y.1) (postPreL post₁)).run (E₀, [])}[w = z] *
    emuErr2 vL vfL ok Qt Lmax z

/-- **The step's error at a prefix outcome**: the two emulations, `AdaptOne`'s `ε`, its bad opening. -/
def stepErrL (good : List E → Prop) (ε : ℕ → ℝ≥0∞) (ok : TInL σ₄ → Prop) (Qt Lmax Qtot : ℕ)
    (z : (Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K))) × Edges) : ℝ≥0∞ :=
  match z.1 with
  | .inl _ => 0
  | .inr y => errWL (post₁ := post₁) (mid₁ := mid₁) (mid₂ := mid₂) false ok Qt Lmax y z.2 +
      (ε Qtot + Pr{let b ← flagOne wLayout good y.2 (midE mid₁ mid₂ y.1) z.2}[b = true]) +
      errWL (post₁ := post₁) (mid₁ := mid₁) (mid₂ := mid₂) true ok Qt Lmax y z.2

/-- **`W`'s two worlds (`T` simulated) are within the mixed step error**, from `AdaptOne wLayout`, the private
lookup of `T`'s leaves behind `T`'s prover's log, and the calls of the prefix, `mid` and `post`. -/
theorem within_hybWL {good : List E → Prop} {ε : ℕ → ℝ≥0∞} (hA : ∀ Qpre, AdaptOne wLayout good ε Qpre)
    {ok : TInL σ₄ → Prop} {Qt Lmax : ℕ} (hL : Lmax < Fintype.card KeccakState)
    (hQt : ∀ x, ok x → QueryCostAtMost (tTailL post₂ x) permutationCallCost Qt) {Qp Q₁ Q₂ Qtot : ℕ}
    (hsum : Qp + Q₁ + Q₂ ≤ Qtot) (hpre : QueryCostAtMost (pre₀ >>= pre₁) permutationCallCost Qp)
    (hmid : ∀ st₁ c, QueryCostAtMost (midE mid₁ mid₂ st₁ c) permutationCallCost Q₁)
    (hpost : ∀ q o, QueryCostAtMost (postL post₁ post₂ q o) permutationCallCost Q₂) :
    Within (adaptExpW2 false true pre₀ pre₁ mid₁ mid₂ post₁ post₂) (adaptExpW2 true true pre₀ pre₁ mid₁ mid₂ post₁ post₂)
      (∑' z, Pr{let w ← preRunW pre₀ pre₁}[w = z] *
        stepErrL (post₁ := post₁) (mid₁ := mid₁) (mid₂ := mid₂) good ε ok Qt Lmax Qtot z) := by
  refine within_congr ?_ (adaptExpW2_eqd post₁ post₂ pre₀ pre₁ mid₁ mid₂ false).symm
    (adaptExpW2_eqd post₁ post₂ pre₀ pre₁ mid₁ mid₂ true).symm
  refine within_bind _ _ fun z hz ↦ ?_
  rcases z with ⟨b | ⟨st₁, D⟩, E₀⟩
  · simp only [verdict, StateT.run'_eq, StateT.run_pure, map_pure, stepErrL]
    exact ⟨le_self_add, le_self_add⟩
  · have hE₀ : E₀.length ≤ Qp := by
      have hz' : ((Sum.inr (st₁, D) : Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K))),
          (E₀, ([] : PermutationEdges KeccakState))) ∈ support ((liftSim (pre₀ >>= pre₁)).run ([], [])) := by
        simp only [liftSim]
        rw [run_simulateQ_progOracle, support_map]
        exact ⟨_, hz, rfl⟩
      simpa using (liftSim_len _ Qp hpre ([], []) _ hz').1
    have hP := fun simW ↦ within_tl2 (V := vL) (Vf := vfL) (tl := tTailL post₂) hL hQt
      (bodyX simW D (midE mid₁ mid₂ st₁) (postPreL post₁)) (E₀, [])
    have hAD := hA Qp (σ := σ₃ × TH) E₀ D (midE mid₁ mid₂ st₁) (postL post₁ post₂) Q₁ Q₂ (Qtot - Qp) hE₀
      (by omega) (hmid st₁) hpost
    rw [Nat.sub_add_cancel (by omega)] at hAD
    simp only [verdict, stepErrL]
    rw [coreP_eqL, coreP_eqL]
    refine ((hP false).trans ?_).trans (Within.symm' (hP true))
    unfold adaptOne at hAD
    rw [adaptOneBody_eqWL, adaptOneBody_eqWL] at hAD
    exact hAD

end Assembly

/-! ### The calls of `W`'s environment -/

/-- `T`'s claim short. -/
def okL (x : TInL σ₄) : Prop := okT x.1

theorem queryCost_postL {qo Q₄ Q₅ : ℕ}
    (hqo : ∀ tree t c (cl : Claim), cl.point.length ≤ tLayout.n →
      QCR (proveClaimWith queryPermutation nonceFuel tree t c cl) qo)
    (h₄ : ∀ s o, QCR (post₁ s o) Q₄) (h₅ : ∀ s o, QCR (post₂ s o) Q₅)
    (hs : ∀ s o, ShortClaims tLayout.n (post₁ s o)) (q : σ₃ × TH) (o : Option Compile.Proof) :
    QCR (postL post₁ post₂ q o) (Q₄ + (qo + Q₅)) := by
  unfold postL
  have hT : ∀ x : TInL σ₄, QCR (tTailL post₂ x) Q₅ := fun x ↦ h₅ _ _
  generalize tTailL post₂ = T at hT ⊢
  refine queryCost_bind_of_support (h₄ q.1 o) fun e he ↦ ?_
  rcases e with b | ⟨st₄, cT, clT⟩
  · exact qcr_pure _ _
  · have hl : clT.point.length ≤ tLayout.n := hs q.1 o st₄ cT clT he
    dsimp only
    generalize hF : fakeTable tLayout clT q.2.2.2 cT.ood = F
    refine (queryCost_fakeTable hF).bind_le (b := qo + Q₅) (fun table ↦ ?_) (le_of_eq (Nat.zero_add _))
    exact (qcr_logRun (hqo _ _ _ _ hl)).bind_le (fun p ↦ queryCost_emulate2 _ _ (hT _)) le_rfl

/-! ### `AdaptiveSimW2` from `AdaptOne wLayout` and the lookups' agreement -/

section Final

/-- **The emulation costs at most `η Q`** (`errWL`, at every prefix outcome of at most `Qp` edges), for every
environment of at most `Q` calls with short claims. -/
def EmuBoundWL (qo Lmax : ℕ) (η : ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ₁ σ₂ σ₃ σ₄ : Type}
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (Qp Q₂ Q₃ Q₄ Q₅ Q : ℕ), Qp + Q₂ + Q₃ + Q₄ + Q₅ + 2 * qo ≤ Q →
    (∀ s c, QCR (mid₁ s c) Q₂) → (∀ s c, QCR (mid₂ s c) Q₃) → (∀ s o, QCR (post₁ s o) Q₄) →
    (∀ s c, ShortClaims wLayout.n (mid₂ s c)) → (∀ s o, ShortClaims tLayout.n (post₁ s o)) →
    ∀ (simW : Bool) (y : σ₁ × (Fin wLayout.dataDim → K)) (E₀ : Edges), E₀.length ≤ Qp →
      errWL (post₁ := post₁) (mid₁ := mid₁) (mid₂ := mid₂) simW (okL (σ₄ := σ₄)) Q₅ Lmax y E₀ ≤ η Q

/-- **`AdaptiveSimW2` from `AdaptOne wLayout`**, `T`'s commitment and opening making at most `qo` calls each, and
the emulation's bound: within `ε Q + 2 η Q` plus `W`'s bad opening. -/
theorem adaptiveSimW2_of_adaptOneL {good : List E → Prop} {ε : ℕ → ℝ≥0∞} {qo Lmax : ℕ} {η : ℕ → ℝ≥0∞}
    (hA : ∀ Qpre, AdaptOne wLayout good ε Qpre) (hqc : ∀ tt, QCR (tCommitM tt) qo)
    (hqo : ∀ tree t c (cl : Claim), cl.point.length ≤ tLayout.n →
      QCR (proveClaimWith queryPermutation nonceFuel tree t c cl) qo)
    (hL : Lmax < Fintype.card KeccakState) (hE : EmuBoundWL qo Lmax η) :
    AdaptiveSimW2 good true qo fun Q ↦ ε Q + 2 * η Q := by
  intro σ₀ σ₁ σ₂ σ₃ σ₄ pre₀ pre₁ mid₁ mid₂ post₁ post₂ Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ Q hsum h₀ h₁ h₂ h₃ h₄ h₅ hs₂ hs₄
  have hpre : QCR (pre₀ >>= pre₁) (Q₀ + Q₁) := QCR.bind_le h₀ h₁ le_rfl
  have hm : ∀ st₁ c, QCR (midE mid₁ mid₂ st₁ c) (Q₂ + (qo + Q₃)) := queryCost_midE hqc mid₁ mid₂ h₂ h₃
  have hp : ∀ q o, QCR (postL post₁ post₂ q o) (Q₄ + (qo + Q₅)) := queryCost_postL post₁ post₂ hqo h₄ h₅ hs₄
  have ht : ∀ x : TInL σ₄, okL x → QCR (tTailL post₂ x) Q₅ := fun x _ ↦ h₅ _ _
  have hW := within_hybWL post₁ post₂ pre₀ pre₁ mid₁ mid₂ hA hL ht
    (Qp := Q₀ + Q₁) (Q₁ := Q₂ + (qo + Q₃)) (Q₂ := Q₄ + (qo + Q₅)) (Qtot := Q) (by omega) hpre hm hp
  refine Within.mono hW ?_
  set c : ℝ≥0∞ := ε Q + 2 * η Q
  set fl : (Bool ⊕ (σ₁ × (Fin wLayout.dataDim → K))) × Edges → ℝ≥0∞ := fun z ↦
    Pr{let b ← (Sum.elim (fun _ ↦ (pure false : ProbComp Bool))
      (fun y : σ₁ × (Fin wLayout.dataDim → K) ↦ flagOne wLayout good y.2 (midE mid₁ mid₂ y.1) z.2) z.1)}[b = true]
  have hpt : ∀ z ∈ support (preRunW pre₀ pre₁),
      stepErrL (post₁ := post₁) (mid₁ := mid₁) (mid₂ := mid₂) good ε okL Q₅ Lmax Q z ≤ c + fl z := by
    rintro ⟨b | ⟨st₁, D⟩, E₀⟩ hz
    · exact zero_le
    · have hE₀ : E₀.length ≤ Q₀ + Q₁ := by
        simpa using length_run_lazy (pre₀ >>= pre₁) hpre [] _ hz
      have ef := hE mid₁ mid₂ post₁ (Q₀ + Q₁) Q₂ Q₃ Q₄ Q₅ Q (by omega) h₂ h₃ h₄ hs₂ hs₄ false (st₁, D) E₀ hE₀
      have et := hE mid₁ mid₂ post₁ (Q₀ + Q₁) Q₂ Q₃ Q₄ Q₅ Q (by omega) h₂ h₃ h₄ hs₂ hs₄ true (st₁, D) E₀ hE₀
      show _ + (ε Q + _) + _ ≤ c + Pr{let b ← (Sum.elim (fun _ ↦ (pure false : ProbComp Bool))
        (fun y : σ₁ × (Fin wLayout.dataDim → K) ↦ flagOne wLayout good y.2 (midE mid₁ mid₂ y.1) E₀)
          (Sum.inr (st₁, D)))}[b = true]
      rw [Sum.elim_inr]
      calc _ ≤ η Q + (ε Q + Pr{let b ← flagOne wLayout good D (midE mid₁ mid₂ st₁) E₀}[b = true]) + η Q :=
            add_le_add (add_le_add ef le_rfl) et
        _ = c + Pr{let b ← flagOne wLayout good D (midE mid₁ mid₂ st₁) E₀}[b = true] := by
            simp only [c]; ring
  calc ∑' z, Pr{let w ← preRunW pre₀ pre₁}[w = z] *
        stepErrL (post₁ := post₁) (mid₁ := mid₁) (mid₂ := mid₂) good ε okL Q₅ Lmax Q z
      ≤ ∑' z, Pr{let w ← preRunW pre₀ pre₁}[w = z] * (c + fl z) := by
        refine ENNReal.tsum_le_tsum fun z ↦ ?_
        by_cases hz : z ∈ support (preRunW pre₀ pre₁)
        · gcongr
          exact hpt z hz
        · simp [prEvent_eq_zero_of_not_mem_support _ hz]
    _ = c + ∑' z, Pr{let w ← preRunW pre₀ pre₁}[w = z] * fl z := by
        simp only [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
    _ = c + Pr{let b ← flagExpW2 good false true pre₀ pre₁ mid₁ mid₂}[b = true] := by
        rw [(flagExpW2_eqd pre₀ pre₁ mid₁ mid₂ good hs₂).prEvent_eq, prEvent_bind_eq_tsum]

/-- **The lookups' disagreement's bound with the fit**: in either world, the probability of a bad outcome for the
emulation (`EmuBad2`) is at most `κ Q`. -/
def ConfBoundWL (qo Lmax : ℕ) (κ : ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ₁ σ₂ σ₃ σ₄ : Type}
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (Qp Q₂ Q₃ Q₄ Q₅ Q : ℕ), Qp + Q₂ + Q₃ + Q₄ + Q₅ + 2 * qo ≤ Q →
    (∀ s c, QCR (mid₁ s c) Q₂) → (∀ s c, QCR (mid₂ s c) Q₃) → (∀ s o, QCR (post₁ s o) Q₄) →
    (∀ s c, ShortClaims wLayout.n (mid₂ s c)) → (∀ s o, ShortClaims tLayout.n (post₁ s o)) →
    ∀ (simW : Bool) (y : σ₁ × (Fin wLayout.dataDim → K)) (E₀ : Edges), E₀.length ≤ Qp →
      Pr{let z ← (bodyX simW y.2 (midE mid₁ mid₂ y.1) (postPreL post₁)).run (E₀, [])}[
        EmuBad2 (vL (σ₄ := σ₄)) vfL okL Q₅ Lmax z] ≤ κ Q

theorem emuBoundWL_of_conf {qo Lmax : ℕ} {κ : ℕ → ℝ≥0∞} (hC : ConfBoundWL qo Lmax κ) :
    EmuBoundWL qo Lmax fun Q ↦ 2 * Q * ((4 * 2 ^ height tLayout.n : ℕ) * cInv KeccakState Lmax) + κ Q := by
  intro σ₁ σ₂ σ₃ σ₄ mid₁ mid₂ post₁ Qp Q₂ Q₃ Q₄ Q₅ Q hsum h₂ h₃ h₄ hs₂ hs₄ simW y E₀ hE₀
  unfold errWL
  refine (tsum_emuErr2_le (vL (σ₄ := σ₄)) vfL okL Q₅ Lmax (4 * 2 ^ height tLayout.n)
    (fun x ↦ length_vOf x.1) _).trans ?_
  refine add_le_add ?_ (hC mid₁ mid₂ post₁ Qp Q₂ Q₃ Q₄ Q₅ Q hsum h₂ h₃ h₄ hs₂ hs₄ simW y E₀ hE₀)
  have hq : ((Q₅ : ℕ) : ℝ≥0∞) ≤ Q := by exact_mod_cast (by omega : Q₅ ≤ Q)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq zero_le) zero_le

/-- **The lookups disagree** at `T`'s programming. -/
def ConfTL (z : (Bool ⊕ TInL σ₄) × SimState) : Prop := ∃ x, z.1 = .inr x ∧ ¬ Agree (vL x) (vfL x) z.2.2 z.2.1

/-- **The lookups' disagreement's bound**: in either world, for every environment of at most `Q` calls with
short claims, the lookups disagree with probability at most `κ Q`. -/
def NoConfBoundWL (qo : ℕ) (κ : ℕ → ℝ≥0∞) : Prop :=
  ∀ {σ₁ σ₂ σ₃ σ₄ : Type}
    (mid₁ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × Array K)))
    (mid₂ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (post₁ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (Qp Q₂ Q₃ Q₄ Q₅ Q : ℕ), Qp + Q₂ + Q₃ + Q₄ + Q₅ + 2 * qo ≤ Q →
    (∀ s c, QCR (mid₁ s c) Q₂) → (∀ s c, QCR (mid₂ s c) Q₃) → (∀ s o, QCR (post₁ s o) Q₄) →
    (∀ s c, ShortClaims wLayout.n (mid₂ s c)) → (∀ s o, ShortClaims tLayout.n (post₁ s o)) →
    ∀ (simW : Bool) (y : σ₁ × (Fin wLayout.dataDim → K)) (E₀ : Edges), E₀.length ≤ Qp →
      Pr{let z ← (bodyX simW y.2 (midE mid₁ mid₂ y.1) (postPreL post₁)).run (E₀, [])}[ConfTL (σ₄ := σ₄) z] ≤ κ Q

/-- **The run with the log, mapped, is the run.** -/
theorem run_bodyX_mapL (simX : Bool) (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ ((σ₃ × TH) × Commitment × Claim))) (s : SimState) :
    (bodyX simX D mid (postPre post₁)).run s =
      Prod.map (outFst (σ₄ := σ₄)) id <$> (bodyX simX D mid (postPreL post₁)).run s := by
  rw [bodyX_mapL post₁ simX D mid, StateT.run_map]
  rfl

/-- `f` of a support point is in the support of `f <$>`, at any types. -/
theorem mem_support_map_of_mem {α β : Type} (f : α → β) (X : ProbComp α) (z : α) (hz : z ∈ support X) :
    f z ∈ support (f <$> X) := by
  rw [support_map]
  exact Set.mem_image_of_mem _ hz

set_option linter.constructorNameAsVariable false in
theorem confBoundWL_of_noConf {qo Lmax : ℕ} {κ : ℕ → ℝ≥0∞} (hqc : ∀ tt, QCR (tCommitM tt) qo)
    (hqo : ∀ tree t c (cl : Claim), cl.point.length ≤ tLayout.n →
      QCR (proveClaimWith queryPermutation nonceFuel tree t c cl) qo)
    (hN : NoConfBoundWL qo κ) :
    ConfBoundWL qo Lmax fun Q ↦ (if Q + cW ≤ Lmax then 0 else 1) + κ Q := by
  intro σ₁ σ₂ σ₃ σ₄ mid₁ mid₂ post₁ Qp Q₂ Q₃ Q₄ Q₅ Q hsum h₂ h₃ h₄ hs₂ hs₄ simW y E₀ hE₀
  have hI := inv_bodyX post₁ hqc hqo mid₁ mid₂ h₂ h₃ h₄ hs₂ hs₄ simW y.1 y.2
  unfold Inv at hI
  have hI3 := hI (E₀, [])
  have hmap := run_bodyX_mapL post₁ simW y.2 (midE mid₁ mid₂ y.1) (E₀, [])
  have hC := hN mid₁ mid₂ post₁ Qp Q₂ Q₃ Q₄ Q₅ Q hsum h₂ h₃ h₄ hs₂ hs₄ simW y E₀ hE₀
  beta_reduce
  unfold cW
  generalize (bodyX simW y.2 (midE mid₁ mid₂ y.1) (postPre post₁)).run (E₀, []) = R' at hI3 hmap
  generalize (bodyX simW y.2 (midE mid₁ mid₂ y.1) (postPreL post₁)).run (E₀, []) = X at hmap hC ⊢
  subst hmap
  have hI2 : ∀ z ∈ support X, z.2.1.length ≤ E₀.length + (E2ECompleteness.Pcs.Cost.comCost wLayout.n +
        (Q₂ + (qo + Q₃)) + (V5zCore.PlainZkTable.qpo wLayout.n + (Q₄ + qo))) ∧
      z.2.2.length ≤ 4 * 2 ^ height wLayout.n ∧ OkOut (outFst (σ₄ := σ₄) z.1) := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hI3 (Prod.map outFst id z) (mem_support_map_of_mem _ X z hz)
    rw [List.length_nil, zero_add] at h2
    exact ⟨h1, h2, h3⟩
  generalize E2ECompleteness.Pcs.Cost.comCost wLayout.n = cc at hI2 ⊢
  generalize V5zCore.PlainZkTable.qpo wLayout.n = qp at hI2 ⊢
  generalize 4 * 2 ^ height wLayout.n = MW at hI2 ⊢
  split_ifs with hQ
  · rw [zero_add]
    refine le_trans (prEvent_mono_of_support _ _ _ fun z hz hb ↦ ?_) hC
    obtain ⟨hl1, hl2, hok⟩ := hI2 z hz
    rcases z with ⟨b | x, s'⟩
    · exact hb.elim
    · refine ⟨x, rfl, fun hA ↦ hb ⟨hok x.1 rfl, hA, ?_⟩⟩
      have hv := length_vOf x.1
      change s'.1.length ≤ _ at hl1
      change s'.2.length ≤ _ at hl2
      show s'.1.length + (vOf x.1).length + s'.2.length + Q₅ ≤ Lmax
      generalize 4 * 2 ^ height tLayout.n = MT at hQ hv ⊢
      omega
  · exact le_add_right (prEvent_le_one _)

/-- **`AdaptiveSimW2` from `AdaptOne wLayout` and the lookups' disagreement's bound**, `T`'s operations counted
`qoT` each: within `epsW ε κ Q` plus `W`'s bad opening. -/
theorem adaptiveSimW2_of_noConfL {good : List E → Prop} {ε : ℕ → ℝ≥0∞} {κ : ℕ → ℝ≥0∞}
    (hA : ∀ Qpre, AdaptOne wLayout good ε Qpre) (hN : NoConfBoundWL qoT κ) :
    AdaptiveSimW2 good true qoT (epsW ε κ) := by
  have hqc : ∀ tt, QCR (tCommitM tt) qoT := fun tt ↦
    (queryCost_tCommitM tt).mono (tCommit_le_comCost.trans (le_max_left _ _))
  have hqo : ∀ tree t c (cl : Claim), cl.point.length ≤ tLayout.n →
      QCR (proveClaimWith queryPermutation nonceFuel tree t c cl) qoT := fun tree t c cl hv ↦
    (queryCost_proveClaimWithT tree t c cl hv).mono (le_max_right _ _)
  intro σ₀ σ₁ σ₂ σ₃ σ₄
  exact adaptiveSimW2_of_adaptOneL (Lmax := 2 ^ 1599) hA hqc hqo
    (by rw [MerkleHide.KeccakLeaf.card_keccakState]; exact Nat.pow_lt_pow_right (by norm_num) (by norm_num))
    (emuBoundWL_of_conf (confBoundWL_of_noConf hqc hqo hN))

/-- **`StepW` from `AdaptOne wLayout` and the lookups' disagreement's bound** (`stepW_goodW`). -/
theorem stepW_of_noConfL (hW : C5.WiringCheck5) {ε : ℕ → ℝ≥0∞} {κ : ℕ → ℝ≥0∞}
    (hA : ∀ Qpre, AdaptOne wLayout goodW ε Qpre) (hN : NoConfBoundWL qoT κ) :
    StepW fun Q ↦ epsW ε κ (4 * Q + QrWT) + δT :=
  stepW_goodW hW (adaptiveSimW2_of_noConfL hA hN)

end Final

end

end V5z.StepWT.GlueW

/-- info: 'V5z.StepWT.GlueW.adaptiveSimW2_of_noConfL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.adaptiveSimW2_of_noConfL

/-- info: 'V5z.StepWT.GlueW.stepW_of_noConfL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.stepW_of_noConfL
