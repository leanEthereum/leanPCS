-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepT`): `AdaptiveSimT` (`StepWTT.lean`) from the single-table statement `AdaptOne` at `T`'s
-- layout (`AdaptOne.lean`): the run before `T`'s commitment is one model computation, `T`'s mask is drawn after it
-- in distribution, and the two worlds are the mixture over its outputs of `adaptOne`'s.
import ZK5End.AdaptOne
import ZK5End.StepReveal
import Common.Prob

/-!
# `StepT`'s glue: `AdaptiveSimT` from `AdaptOne tLayout`

With `W` real (`simW = false`), everything of `T`'s adaptive experiment (`adaptBodyT`) before `T`'s commitment —
`pre₀`, `pre₁`, `W`'s commitment (WHIR's), `pre₂` — is one computation of the model (`preRunT`), run against the
lazily sampled permutation (no programmed edge: `run_simulateQ_progOracle`). `T`'s mask is drawn after `pre₀` in
`adaptBodyT`, first in `adaptOne`: it reads no state, so it moves past `pre₁`, `W`'s commitment and `pre₂` in
distribution (`run_swap`). What follows `T`'s commitment is `adaptOne`'s environment: `mid` is `mid₁`, `W`'s real
opening, `mid₂` (`midRunT`); `post` is `post`. So (`bodyG_run`, for the experiment and for its flag)

  `adaptExpT false simT … =ᵈ M >>= kerG simT …`, `M = (simulateQ lazy preRunT).run []`,

`kerG` on `(.inr (st₂, D, W's tree and table), E₀)` the experiment `adaptOne tLayout simT D.vec (midRunT …) post E₀`
(`kerG_adapt`; the flag's, `flagOne`: `kerG_flag`). `T`'s table `MaskKer.embed 24 D` is `tLayout.table D.vec`,
pointwise (`embedT_toArray`, by `MaskKer.embed_eq_table`).

* **The mixture** (`Within.bind_of_support`): pointwise `Within (A x) (B x) (ε + Pr[F x])` on `M`'s support gives
  `Within (M >>= A) (M >>= B) (ε + Pr[M >>= F])`.
* **The edges** (`length_run_lazy`): a run of `Q` calls of `π`, `π⁻¹` adds at most `Q` edges, so on `M`'s support
  `|E₀| ≤ Qpre = Q₀ + Q₁ + qo + Q₂` (`W`'s commitment `qo` calls).
* **`adaptiveSimT_of_adaptOne`**: `(∀ Qpre, AdaptOne tLayout good ε Qpre) → AdaptiveSimT good false qo ε`, given
  that `W`'s commitment makes at most `qo` calls and its opening of a claim of at most `wLayout.n` coordinates too
  (`AdaptOne` is applied with `Q - Qpre`, so `ε ((Q - Qpre) + Qpre) = ε Q`).
* **`adaptiveSimT_of_adaptOne_qoW`**: the same with `W`'s calls explicit, `qoW = max (comCost 26) (qpo 26)`
  (`queryCost_commitmentWith`: `5 · 2^21 + 26` calls; `queryCost_proveClaimWithW`: `qpo 26`, by mumbai's block counts
  through `implR`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd (StateIndep lazy_coin)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### Generic lemmas -/

theorem Within.refl_add (A : ProbComp Bool) (ε : ℝ≥0∞) : Within A A ε := ⟨le_self_add, le_self_add⟩

theorem Within.of_evalDistEq {A A' B B' : ProbComp Bool} {ε : ℝ≥0∞} (hA : A =ᵈ A') (hB : B =ᵈ B')
    (h : Within A' B' ε) : Within A B ε := by
  have eA : Pr{let b ← A}[b = true] = Pr{let b ← A'}[b = true] := hA fun b ↦ b = true
  have eB : Pr{let b ← B}[b = true] = Pr{let b ← B'}[b = true] := hB fun b ↦ b = true
  unfold Within
  rw [eA, eB]
  exact h

/-- **The mixture**: pointwise closeness on the support, plus a pointwise flag, gives closeness of the mixtures
plus the mixed flag. -/
theorem Within.bind_of_support {α : Type} (M : ProbComp α) {A B F : α → ProbComp Bool} {ε : ℝ≥0∞}
    (h : ∀ x ∈ support M, Within (A x) (B x) (ε + Pr{let b ← F x}[b = true])) :
    Within (M >>= A) (M >>= B) (ε + Pr{let b ← M >>= F}[b = true]) := by
  have key : ∀ {A B : α → ProbComp Bool}, (∀ x ∈ support M, Pr{let b ← A x}[b = true] ≤
      Pr{let b ← B x}[b = true] + (ε + Pr{let b ← F x}[b = true])) →
      Pr{let b ← M >>= A}[b = true] ≤ Pr{let b ← M >>= B}[b = true] + (ε + Pr{let b ← M >>= F}[b = true]) := by
    intro A B hAB
    rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
    calc ∑' x, Pr{let z ← M}[z = x] * Pr{let b ← A x}[b = true]
        ≤ ∑' x, (Pr{let z ← M}[z = x] * Pr{let b ← B x}[b = true] +
            (Pr{let z ← M}[z = x] * ε + Pr{let z ← M}[z = x] * Pr{let b ← F x}[b = true])) := by
          refine ENNReal.tsum_le_tsum fun x ↦ ?_
          by_cases hx : x ∈ support M
          · rw [← mul_add, ← mul_add]
            gcongr
            exact hAB x hx
          · simp [prEvent_eq_zero_of_not_mem_support M hx]
      _ = _ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
  exact ⟨key fun x hx ↦ (h x hx).1, key fun x hx ↦ (h x hx).2⟩

/-- **A draw that reads no state commutes** with a stateful computation, in distribution. -/
theorem run_swap {σ α β γ : Type} {A : StateT σ ProbComp α} {U : ProbComp α} (hA : StateIndep A U)
    (B : StateT σ ProbComp β) (f : α → β → StateT σ ProbComp γ) (s : σ) :
    (A >>= fun a ↦ B >>= fun b ↦ f a b).run s =ᵈ (B >>= fun b ↦ A >>= fun a ↦ f a b).run s := by
  have hA' : ∀ s, A.run s = (fun a ↦ (a, s)) <$> U := hA
  simp only [StateT.run_bind, hA', bind_map_left]
  let : MeasurableSpace (γ × σ) := ⊤
  exact _root_.EvalDistEq.of_evalDist_eq
    (OracleComp.evalDist_bind_bind_swap U (B.run s) fun a p ↦ (f a p.1).run p.2)

/-- One step of the lazy permutation adds at most its cost in edges. -/
theorem lazy_step_length (t : RandomPermutationOracles.Domain) (E : Edges) :
    ∀ z ∈ support ((lazyRandomPermutationOracles t).run E), z.2.length ≤ E.length + permutationCallCost t := by
  intro z hz
  rcases t with n | q
  · rw [lazy_coin n E] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    simp [permutationCallCost]
  · rcases q with x | y
    · change z ∈ support ((lazyRandomPermutation (.forward x)).run E) at hz
      cases h : forwardLookup E x with
      | some y =>
        have e : (lazyRandomPermutation (.forward x)).run E = pure (y, E) := by
          simp only [lazyRandomPermutation, StateT.run, StateT.mk, h]
        rw [e] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp [permutationCallCost]
      | none =>
        have e : (lazyRandomPermutation (.forward x)).run E =
            (fun y ↦ (y, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.snd) := by
          simp only [lazyRandomPermutation, StateT.run, StateT.mk, h]
        rw [e] at hz
        simp only [support_map, Set.mem_image] at hz
        obtain ⟨y, -, rfl⟩ := hz
        simp [permutationCallCost]
    · change z ∈ support ((lazyRandomPermutation (.inverse y)).run E) at hz
      cases h : inverseLookup E y with
      | some x =>
        have e : (lazyRandomPermutation (.inverse y)).run E = pure (x, E) := by
          simp only [lazyRandomPermutation, StateT.run, StateT.mk, h]
        rw [e] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp [permutationCallCost]
      | none =>
        have e : (lazyRandomPermutation (.inverse y)).run E =
            (fun x ↦ (x, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.fst) := by
          simp only [lazyRandomPermutation, StateT.run, StateT.mk, h]
        rw [e] at hz
        simp only [support_map, Set.mem_image] at hz
        obtain ⟨x, -, rfl⟩ := hz
        simp [permutationCallCost]

/-- **A run of at most `Q` calls of `π`, `π⁻¹` adds at most `Q` edges.** -/
theorem length_run_lazy {α : Type} (X : OracleComp RandomPermutationOracles α) {Q : ℕ}
    (hX : QueryCostAtMost X permutationCallCost Q) (E : Edges) :
    ∀ z ∈ support ((simulateQ lazyRandomPermutationOracles X).run E), z.2.length ≤ E.length + Q :=
  size_le_of_mem_support_run lazyRandomPermutationOracles (fun _ ↦ True) permutationCallCost List.length
    (fun _ _ _ _ _ ↦ trivial) (fun t s _ z hz ↦ lazy_step_length t s z hz) X Q hX trivial

/-- Weight bounds add along a bind, the continuation's bound on the prefix's support only. -/
theorem queryCost_bind_of_support {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type} {oa : OracleComp spec α}
    {ob : α → OracleComp spec β} {w : ι → ℕ} {a b : ℕ} (ha : QueryCostAtMost oa w a)
    (hb : ∀ x ∈ support oa, QueryCostAtMost (ob x) w b) : QueryCostAtMost (oa >>= ob) w (a + b) := by
  induction oa using OracleComp.inductionOn generalizing a with
  | pure x =>
    rw [pure_bind]
    exact (hb x (by simp)).mono (Nat.le_add_left _ _)
  | query_bind t k ih =>
    rw [bind_assoc, isWeightBound_query_bind_iff]
    rw [isWeightBound_query_bind_iff] at ha
    have h1 := ha.1
    refine ⟨h1.trans (Nat.le_add_right _ _), fun u ↦ ?_⟩
    refine (ih u (ha.2 u) fun x hx ↦ hb x ?_).mono (by omega)
    rw [mem_support_bind_iff]
    exact ⟨u, mem_support_query t u, hx⟩

/-! ### `T`'s table -/

/-- Two arrays of one size with the same words are equal (at a generic size: no array is computed). -/
theorem array_eq_of_getD {a b : Array K} {N : ℕ} (ha : a.size = N) (hb : b.size = N)
    (h : ∀ i : ℕ, i < N → a.getD i 0 = b.getD i 0) : a = b := by
  apply Array.ext (ha.trans hb.symm)
  intro i h1 h2
  have e := h i (ha ▸ h1)
  rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some] at e

theorem toArray_getD {n : ℕ} (t : Table n) (i : ℕ) (hi : i < 2 ^ n) : t.toArray.getD i 0 = t ⟨i, hi⟩ := by
  unfold Table.toArray
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos hi]
  rfl

theorem size_toArray {n : ℕ} (t : Table n) : t.toArray.size = 2 ^ n := Array.size_ofFn

theorem size_embed24 (dt : MaskKer.TData) (c : RunCoins) : (MaskKer.embed 24 dt c).size = 2 ^ 28 :=
  Array.size_ofFn

/-- **`T`'s table is the layout's** (`MaskKer.embed_eq_table`, word for word). -/
theorem embedT_toArray (dt : MaskKer.TData) (r : Fin tLayout.maskDim → K) :
    MaskKer.embed 24 dt (RunCoins.ofMaskT r) = (tLayout.table dt.vec r).toArray :=
  array_eq_of_getD (N := 2 ^ 28) (size_embed24 dt _) (size_toArray (tLayout.table dt.vec r)) fun i hi ↦
    (MaskKer.embed_eq_table dt r ⟨i, hi⟩).trans (toArray_getD (tLayout.table dt.vec r) i hi).symm

/-! ### The run cut at `T`'s commitment -/

section Cut

variable {σ₀ σ₁ σ₂ σ₃ σ₄ : Type}

/-- **After `pre₀`, before `T`'s commitment**: `pre₁`, `W`'s commitment (WHIR's), `pre₂`; `W`'s tree and table
kept. -/
def preRun₁ (pre₁ : σ₀ → OracleComp RandomPermutationOracles (σ₁ × Array K))
    (pre₂ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × MaskKer.TData))) (st₀ : σ₀) :
    OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × MaskKer.TData × (Tree × Array K))) := do
  let q ← pre₁ st₀
  let w ← commitmentWith queryPermutation wLayout.n q.2
  let e ← pre₂ q.1 w.2
  match e with
  | .inl b => pure (.inl b)
  | .inr (st₂, D) => pure (.inr (st₂, D, (w.1, q.2)))

/-- **The run before `T`'s commitment**, a computation of the model. -/
def preRunT (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (σ₁ × Array K))
    (pre₂ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × MaskKer.TData))) :
    OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × MaskKer.TData × (Tree × Array K))) :=
  pre₀ >>= preRun₁ pre₁ pre₂

/-- **`adaptOne`'s `mid`**: `mid₁`, `W`'s real opening, `mid₂`. -/
def midRunT (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (st₂ : σ₂) (wh : Tree × Array K) (tc : Commitment) :
    OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)) := do
  let e₁ ← mid₁ st₂ tc
  match e₁ with
  | .inl b => pure (.inl b)
  | .inr (st₃, cW, clW) => do
    let oW ← proveClaimWith queryPermutation nonceFuel wh.1 wh.2 cW clW
    mid₂ st₃ oW

/-- **The experiment and its flag, generic**: `stop` the verdict where the environment stops, `tail` what follows
`T`'s claim (its opening and `post`, or the flag). -/
def bodyG (simT : Bool) (stop : Bool → Bool)
    (tail : Hd5 → Array K → Commitment → σ₄ × Commitment × Claim → StateT SimState ProbComp Bool)
    (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (σ₁ × Array K))
    (pre₂ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × MaskKer.TData)))
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim))) :
    StateT SimState ProbComp Bool := do
  let st₀ ← liftSim pre₀
  let r ← liftSim (sampleWords tLayout.maskDim)
  let q ← liftSim (pre₁ st₀)
  let pW ← oneCommit wLayout false q.2
  let e ← liftSim (pre₂ q.1 pW.2)
  match e with
  | .inl b => pure (stop b)
  | .inr (st₂, D) => do
    let table := MaskKer.embed 24 D (RunCoins.ofMaskT r)
    let pT ← oneCommit tLayout simT table
    let e₁ ← liftSim (mid₁ st₂ pT.2)
    match e₁ with
    | .inl b => pure (stop b)
    | .inr (st₃, cW, clW) => do
      let oW ← simOpen pW.1 cW clW
      let e₂ ← liftSim (mid₂ st₃ oW)
      match e₂ with
      | .inl b => pure (stop b)
      | .inr y => tail pT.1 table pT.2 y

/-- The generic run after the prefix and `T`'s mask. -/
def contG (simT : Bool) (stop : Bool → Bool)
    (tail : Hd5 → Array K → Commitment → σ₄ × Commitment × Claim → StateT SimState ProbComp Bool)
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (x : Bool ⊕ (σ₂ × MaskKer.TData × (Tree × Array K))) (r : Fin tLayout.maskDim → K) :
    StateT SimState ProbComp Bool :=
  match x with
  | .inl b => pure (stop b)
  | .inr (st₂, D, wh) => do
    let table := MaskKer.embed 24 D (RunCoins.ofMaskT r)
    let pT ← oneCommit tLayout simT table
    let e ← liftSim (midRunT mid₁ mid₂ st₂ wh pT.2)
    match e with
    | .inl b => pure (stop b)
    | .inr y => tail pT.1 table pT.2 y

/-- **One table, generic** (`adaptOneBody tLayout`, `flagOne tLayout`'s body). -/
def oneG (simT : Bool) (stop : Bool → Bool)
    (tail : Hd5 → Array K → Commitment → σ₄ × Commitment × Claim → StateT SimState ProbComp Bool)
    (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim))) :
    StateT SimState ProbComp Bool := do
  let r ← liftSim (sampleWords tLayout.maskDim)
  let table := (tLayout.table D r).toArray
  let p ← oneCommit tLayout simT table
  let e ← liftSim (mid p.2)
  match e with
  | .inl b => pure (stop b)
  | .inr y => tail p.1 table p.2 y

/-- **The mixture's kernel**: the verdict where the prefix stops; otherwise one table from the prefix's edges. -/
def kerG (simT : Bool) (stop : Bool → Bool)
    (tail : Hd5 → Array K → Commitment → σ₄ × Commitment × Claim → StateT SimState ProbComp Bool)
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (p : (Bool ⊕ (σ₂ × MaskKer.TData × (Tree × Array K))) × Edges) : ProbComp Bool :=
  match p with
  | (.inl b, _) => pure (stop b)
  | (.inr (st₂, D, wh), E) => (oneG simT stop tail D.vec (midRunT mid₁ mid₂ st₂ wh)).run' (E, [])

/-- The experiment's tail: `T`'s opening, then `post`. -/
def tailA (post : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (h : Hd5) (_ : Array K)
    (_ : Commitment) (y : σ₄ × Commitment × Claim) : StateT SimState ProbComp Bool := do
  let o ← simOpen h y.2.1 y.2.2
  liftSim (post y.1 o)

/-- The flag's tail. -/
def tailF (bad : Array K → Commitment → Commitment → Claim → Bool) (_ : Hd5) (t : Array K) (com : Commitment)
    (y : σ₄ × Commitment × Claim) : StateT SimState ProbComp Bool :=
  pure (bad t com y.2.1 y.2.2)

theorem oneCommit_false (L : V5zCore.Layout) (t : Array K) :
    oneCommit L false t = (fun p ↦ (Hd5.real p.1 t, p.2)) <$> commitmentWith simPerm L.n t := by
  unfold oneCommit
  rw [ite_cond_eq_false _ _ (by decide), map_eq_bind_pure_comp]
  refine bind_congr fun p ↦ ?_
  rcases p with ⟨tree, c⟩
  rfl

/-- **The generic run cut**: the prefix, `T`'s mask, the rest of the run before `T`'s commitment, the rest. -/
theorem bodyG_split (simT : Bool) (stop : Bool → Bool)
    (tail : Hd5 → Array K → Commitment → σ₄ × Commitment × Claim → StateT SimState ProbComp Bool)
    (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (σ₁ × Array K))
    (pre₂ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × MaskKer.TData)))
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim))) :
    bodyG simT stop tail pre₀ pre₁ pre₂ mid₁ mid₂ =
      (liftSim pre₀ >>= fun st₀ ↦ liftSim (sampleWords tLayout.maskDim) >>= fun r ↦
        liftSim (preRun₁ pre₁ pre₂ st₀) >>= fun x ↦ contG simT stop tail mid₁ mid₂ x r) := by
  unfold bodyG
  refine bind_congr fun st₀ ↦ bind_congr fun r ↦ ?_
  simp only [preRun₁, liftSim, simulateQ_bind, bind_assoc]
  refine bind_congr fun q ↦ ?_
  rw [oneCommit_false, bind_map_left,
    show simulateQ progOracle (commitmentWith queryPermutation wLayout.n q.2) =
      commitmentWith simPerm wLayout.n q.2 from commitmentWith_hom (simHom progOracle) queryPermutation _ _]
  refine bind_congr fun w ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st₂, D⟩
  · simp [contG]
  · simp only [simulateQ_pure, pure_bind, contG]
    refine bind_congr fun pT ↦ ?_
    simp only [midRunT, liftSim, simulateQ_bind, bind_assoc]
    refine bind_congr fun e₁ ↦ ?_
    rcases e₁ with b | ⟨st₃, cW, clW⟩
    · simp
    · simp only [simulateQ_bind, bind_assoc, simOpen]
      rw [show simulateQ progOracle (proveClaimWith queryPermutation nonceFuel w.1 q.2 cW clW) =
        proveClaimWith simPerm nonceFuel w.1 q.2 cW clW from
          proveClaimWith_hom (simHom progOracle) queryPermutation _ _ _ _ _]

theorem oneG_eq_contG (simT : Bool) (stop : Bool → Bool)
    (tail : Hd5 → Array K → Commitment → σ₄ × Commitment × Claim → StateT SimState ProbComp Bool)
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (st₂ : σ₂) (D : MaskKer.TData) (wh : Tree × Array K) :
    (liftSim (sampleWords tLayout.maskDim) >>= fun r ↦ contG simT stop tail mid₁ mid₂ (.inr (st₂, D, wh)) r) =
      oneG simT stop tail D.vec (midRunT mid₁ mid₂ st₂ wh) := by
  unfold oneG
  refine bind_congr fun r ↦ ?_
  simp only [contG, embedT_toArray]

/-- **The generic run is the mixture over the prefix's run** (the prefix against the lazily sampled permutation,
`T`'s mask moved after it). -/
theorem bodyG_run (simT : Bool) (stop : Bool → Bool)
    (tail : Hd5 → Array K → Commitment → σ₄ × Commitment × Claim → StateT SimState ProbComp Bool)
    (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (σ₁ × Array K))
    (pre₂ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × MaskKer.TData)))
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim))) :
    (bodyG simT stop tail pre₀ pre₁ pre₂ mid₁ mid₂).run' simS₀ =ᵈ
      (simulateQ lazyRandomPermutationOracles (preRunT pre₀ pre₁ pre₂)).run [] >>=
        kerG simT stop tail mid₁ mid₂ := by
  rw [bodyG_split]
  have e : (liftSim (preRunT pre₀ pre₁ pre₂) >>= fun x ↦ liftSim (sampleWords tLayout.maskDim) >>= fun r ↦
      contG simT stop tail mid₁ mid₂ x r) = (liftSim pre₀ >>= fun st₀ ↦ liftSim (preRun₁ pre₁ pre₂ st₀) >>=
        fun x ↦ liftSim (sampleWords tLayout.maskDim) >>= fun r ↦ contG simT stop tail mid₁ mid₂ x r) := by
    simp only [preRunT, liftSim, simulateQ_bind, bind_assoc]
  have h1 : (liftSim pre₀ >>= fun st₀ ↦ liftSim (sampleWords tLayout.maskDim) >>= fun r ↦
      liftSim (preRun₁ pre₁ pre₂ st₀) >>= fun x ↦ contG simT stop tail mid₁ mid₂ x r).run simS₀ =ᵈ
      (liftSim (preRunT pre₀ pre₁ pre₂) >>= fun x ↦ liftSim (sampleWords tLayout.maskDim) >>= fun r ↦
        contG simT stop tail mid₁ mid₂ x r).run simS₀ := by
    rw [e, StateT.run_bind, StateT.run_bind]
    exact EvalDistEq.bind (EvalDistEq.refl _) fun p ↦ run_swap (indep_sampleWords _) _ _ _
  rw [StateT.run'_eq]
  refine (h1.map Prod.fst).trans ?_
  rw [StateT.run_bind]
  show Prod.fst <$> ((simulateQ progOracle (preRunT pre₀ pre₁ pre₂)).run ([], []) >>= _) =ᵈ _
  rw [run_simulateQ_progOracle, bind_map_left, map_bind]
  refine EvalDistEq.bind (EvalDistEq.refl _) fun p ↦ ?_
  rcases p with ⟨x, E⟩
  rcases x with b | ⟨st₂, D, wh⟩
  · dsimp only
    simp only [contG, kerG]
    rw [StateT.run_bind, indep_sampleWords _ _, bind_map_left]
    simp only [StateT.run_pure, map_bind, map_pure]
    exact EvalDistEq.bind_const _ _
  · dsimp only
    simp only [kerG]
    rw [oneG_eq_contG, StateT.run'_eq]

end Cut

/-! ### The experiment and its flag as the generic run -/

section Inst

variable {σ₀ σ₁ σ₂ σ₃ σ₄ : Type}

theorem adaptBodyT_eq (simT : Bool) (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (σ₁ × Array K))
    (pre₂ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × MaskKer.TData)))
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (post : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) :
    adaptBodyT false simT pre₀ pre₁ pre₂ mid₁ mid₂ post = bodyG simT id (tailA post) pre₀ pre₁ pre₂ mid₁ mid₂ := by
  unfold adaptBodyT bodyG
  simp only [hybPcs_commit_oneW, hybPcs_commit_oneT]
  refine bind_congr fun st₀ ↦ bind_congr fun r ↦ bind_congr fun q ↦ bind_congr fun pW ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st₂, D⟩
  · rfl
  · refine bind_congr fun pT ↦ bind_congr fun e₁ ↦ ?_
    rcases e₁ with b | ⟨st₃, cW, clW⟩
    · rfl
    · refine bind_congr fun oW ↦ bind_congr fun e₂ ↦ ?_
      rcases e₂ with b | ⟨st₄, cT, clT⟩ <;> rfl

theorem flagExpT_eq (good : List E → Prop) (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (σ₁ × Array K))
    (pre₂ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × MaskKer.TData)))
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim))) :
    flagExpT good false false pre₀ pre₁ pre₂ mid₁ mid₂ =
      (bodyG false (fun _ ↦ false) (tailF (BadOne tLayout good)) pre₀ pre₁ pre₂ mid₁ mid₂).run' simS₀ := by
  unfold flagExpT
  refine congrArg (fun x ↦ StateT.run' x simS₀) ?_
  unfold bodyG
  simp only [hybPcs_commit_oneW, hybPcs_commit_oneT]
  refine bind_congr fun st₀ ↦ bind_congr fun r ↦ bind_congr fun q ↦ bind_congr fun pW ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st₂, D⟩
  · rfl
  · refine bind_congr fun pT ↦ bind_congr fun e₁ ↦ ?_
    rcases e₁ with b | ⟨st₃, cW, clW⟩
    · rfl
    · refine bind_congr fun oW ↦ bind_congr fun e₂ ↦ ?_
      rcases e₂ with b | ⟨st₄, cT, clT⟩ <;> rfl

theorem adaptOneBody_eq_oneG (simT : Bool) (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (post : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) :
    adaptOneBody tLayout simT D mid post = oneG simT id (tailA post) D mid := by
  unfold adaptOneBody oneG
  refine bind_congr fun r ↦ bind_congr fun p ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st, c, claim⟩ <;> rfl

theorem flagOne_eq (good : List E → Prop) (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim))) (E₀ : Edges) :
    flagOne tLayout good D mid E₀ =
      (oneG false (fun _ ↦ false) (tailF (BadOne tLayout good)) D mid).run' (E₀, []) := by
  unfold flagOne
  refine congrArg (fun x ↦ StateT.run' x (E₀, [])) ?_
  unfold oneG
  refine bind_congr fun r ↦ bind_congr fun p ↦ bind_congr fun e ↦ ?_
  rcases e with b | ⟨st, c, claim⟩ <;> rfl

theorem kerG_adapt (simT : Bool)
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (post : σ₄ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (st₂ : σ₂) (D : MaskKer.TData)
    (wh : Tree × Array K) (E₀ : Edges) :
    kerG simT id (tailA post) mid₁ mid₂ (.inr (st₂, D, wh), E₀) =
      adaptOne tLayout simT D.vec (midRunT mid₁ mid₂ st₂ wh) post E₀ := by
  show (oneG simT id (tailA post) D.vec (midRunT mid₁ mid₂ st₂ wh)).run' (E₀, []) = _
  exact congrArg (fun x ↦ StateT.run' x (E₀, [])) (adaptOneBody_eq_oneG simT D.vec _ post).symm

theorem kerG_flag (good : List E → Prop)
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (st₂ : σ₂) (D : MaskKer.TData) (wh : Tree × Array K) (E₀ : Edges) :
    kerG false (fun _ ↦ false) (tailF (BadOne tLayout good)) mid₁ mid₂ (.inr (st₂, D, wh), E₀) =
      flagOne tLayout good D.vec (midRunT mid₁ mid₂ st₂ wh) E₀ := by
  show (oneG false (fun _ ↦ false) (tailF (BadOne tLayout good)) D.vec (midRunT mid₁ mid₂ st₂ wh)).run'
    (E₀, []) = _
  exact (flagOne_eq good D.vec _ E₀).symm

end Inst

/-! ### The calls -/

section Cost

variable {σ₀ σ₁ σ₂ σ₃ σ₄ : Type}

/-- **The prefix's calls**: `pre₀`, `pre₁`, `W`'s commitment, `pre₂`. -/
theorem cost_preRunT {qo Q₀ Q₁ Q₂ : ℕ} (pre₀ : OracleComp RandomPermutationOracles σ₀)
    (pre₁ : σ₀ → OracleComp RandomPermutationOracles (σ₁ × Array K))
    (pre₂ : σ₁ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₂ × MaskKer.TData)))
    (hqc : ∀ t, QueryCostAtMost (commitmentWith queryPermutation wLayout.n t) permutationCallCost qo)
    (h₀ : QueryCostAtMost pre₀ permutationCallCost Q₀) (h₁ : ∀ s, QueryCostAtMost (pre₁ s) permutationCallCost Q₁)
    (h₂ : ∀ s c, QueryCostAtMost (pre₂ s c) permutationCallCost Q₂) :
    QueryCostAtMost (preRunT pre₀ pre₁ pre₂) permutationCallCost (Q₀ + (Q₁ + (qo + (Q₂ + 0)))) := by
  unfold preRunT preRun₁
  exact h₀.bind fun st₀ ↦ (h₁ st₀).bind fun q ↦ (hqc q.2).bind fun w ↦ (h₂ q.1 w.2).bind fun e ↦ by
    rcases e with b | ⟨st₂, D⟩ <;> exact isQueryBound_pure _ _ _ _

/-- **`adaptOne`'s `mid`'s calls**: `mid₁`, `W`'s opening (a short claim), `mid₂`. -/
theorem cost_midRunT {qo Q₃ Q₄ : ℕ}
    (mid₁ : σ₂ → Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ₃ × Commitment × Claim)))
    (mid₂ : σ₃ → Option Compile.Proof → OracleComp RandomPermutationOracles (Bool ⊕ (σ₄ × Commitment × Claim)))
    (hqo : ∀ tree t c (cl : Claim), cl.point.length ≤ wLayout.n →
      QueryCostAtMost (proveClaimWith queryPermutation nonceFuel tree t c cl) permutationCallCost qo)
    (h₃ : ∀ s c, QueryCostAtMost (mid₁ s c) permutationCallCost Q₃)
    (h₄ : ∀ s o, QueryCostAtMost (mid₂ s o) permutationCallCost Q₄)
    (hs : ∀ s c, ShortClaims wLayout.n (mid₁ s c)) (st₂ : σ₂) (wh : Tree × Array K) (c : Commitment) :
    QueryCostAtMost (midRunT mid₁ mid₂ st₂ wh c) permutationCallCost (Q₃ + (qo + Q₄)) := by
  unfold midRunT
  refine queryCost_bind_of_support (h₃ st₂ c) fun e he ↦ ?_
  rcases e with b | ⟨st₃, cW, clW⟩
  · exact isQueryBound_pure _ _ _ _
  · exact (hqo _ _ _ _ (hs st₂ c st₃ cW clW he)).bind fun oW ↦ h₄ st₃ oW

end Cost

/-! ### `AdaptiveSimT` from `AdaptOne tLayout` -/

/-- **`AdaptiveSimT` from the single-table statement at `T`'s layout**: if `AdaptOne tLayout good ε Qpre` holds at
every `Qpre`, `W`'s commitment makes at most `qo` calls and its opening of a claim of at most `wLayout.n`
coordinates too, then `AdaptiveSimT good false qo ε`. The run before `T`'s commitment fixes `E₀` (at most
`Qpre = Q₀ + Q₁ + qo + Q₂` edges) and `T`'s data; `adaptOne`'s `mid` (`midRunT`) makes at most `Q₃ + qo + Q₄`
calls and `post` `Q₅`, so `AdaptOne` at `Qpre` and `Q - Qpre` gives `ε Q`. -/
theorem adaptiveSimT_of_adaptOne {good : List E → Prop} {qo : ℕ} {ε : ℕ → ℝ≥0∞}
    (hA : ∀ Qpre, AdaptOne tLayout good ε Qpre)
    (hqc : ∀ t, QueryCostAtMost (commitmentWith queryPermutation wLayout.n t) permutationCallCost qo)
    (hqo : ∀ tree t c (cl : Claim), cl.point.length ≤ wLayout.n →
      QueryCostAtMost (proveClaimWith queryPermutation nonceFuel tree t c cl) permutationCallCost qo) :
    AdaptiveSimT good false qo ε := by
  intro σ₀ σ₁ σ₂ σ₃ σ₄ pre₀ pre₁ pre₂ mid₁ mid₂ post Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ Q hsum h₀ h₁ h₂ h₃ h₄ h₅ hs
  have eA : ∀ simT, adaptExpT false simT pre₀ pre₁ pre₂ mid₁ mid₂ post =ᵈ
      (simulateQ lazyRandomPermutationOracles (preRunT pre₀ pre₁ pre₂)).run [] >>=
        kerG simT id (tailA post) mid₁ mid₂ := fun simT ↦ by
    rw [adaptExpT, adaptBodyT_eq]
    exact bodyG_run _ _ _ _ _ _ _ _
  have eF : Pr{let b ← flagExpT good false false pre₀ pre₁ pre₂ mid₁ mid₂}[b = true] =
      Pr{let b ← (simulateQ lazyRandomPermutationOracles (preRunT pre₀ pre₁ pre₂)).run [] >>=
        kerG false (fun _ ↦ false) (tailF (BadOne tLayout good)) mid₁ mid₂}[b = true] := by
    rw [flagExpT_eq]
    exact bodyG_run _ _ _ _ _ _ _ _ fun b ↦ b = true
  rw [eF]
  refine Within.of_evalDistEq (eA false) (eA true) (Within.bind_of_support _ fun p hp ↦ ?_)
  rcases p with ⟨b | ⟨st₂, D, wh⟩, E₀⟩
  · exact Within.refl_add _ _
  · have hE : E₀.length ≤ Q₀ + (Q₁ + (qo + (Q₂ + 0))) := by
      simpa using length_run_lazy _ (cost_preRunT pre₀ pre₁ pre₂ hqc h₀ h₁ h₂) [] _ hp
    have h := hA (Q₀ + (Q₁ + (qo + (Q₂ + 0)))) (σ := σ₄) E₀ D.vec (midRunT mid₁ mid₂ st₂ wh) post
      (Q₃ + (qo + Q₄)) Q₅ (Q - (Q₀ + (Q₁ + (qo + (Q₂ + 0))))) hE (by omega)
      (cost_midRunT mid₁ mid₂ hqo h₃ h₄ hs st₂ wh) h₅
    rw [Nat.sub_add_cancel (by omega)] at h
    rw [kerG_adapt, kerG_adapt, kerG_flag]
    exact h

/-! ### `W`'s calls, explicitly -/

section WCost

open LeanVM.Protocol.Compile.Rom (implH implF)
open V5zCore.PlainZkTable (implR qpo blk)
open LeanVM (KeccakCalls)

/-- Absorbing `n + 1` blocks over `π` is `n + 1` calls of `π`. -/
theorem queryCost_absorbWithR (n : ℕ) : ∀ (s : KeccakState) (d : List UInt8),
    QueryCostAtMost (absorbWith queryPermutation n s d) permutationCallCost (n + 1) := by
  induction n with
  | zero =>
    intro s d
    simp only [absorbWith]
    unfold absorbBlockWith queryPermutation
    exact isWeightBound_query permutationCallCost _
  | succ n ih =>
    intro s d
    simp only [absorbWith]
    refine (QueryCostAtMost.bind (b := n + 1)
      (?_ : QueryCostAtMost (absorbBlockWith queryPermutation s (List.take rate d)) permutationCallCost 1)
      fun s' ↦ ih s' (List.drop rate d)).mono (by omega)
    unfold absorbBlockWith queryPermutation
    exact isWeightBound_query permutationCallCost _

/-- Each call of Keccak-256 or Keccak-f[1600] in the model is at most its blocks' calls of `π`. -/
theorem queryCost_implR (t : KeccakCalls.Domain) :
    QueryCostAtMost (implR t) permutationCallCost (LeanVM.Rpm.hashBlocks t) := by
  rcases t with x | s
  · simp only [implR, KeccakHash.keccak256With, LeanVM.Rpm.hashBlocks]
    exact ((queryCost_absorbWithR _ _ _).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ _).mono (by simp [rate])
  · exact isWeightBound_query permutationCallCost _

/-- **A commitment of `2^μ` words makes at most `comCost μ` calls of `π`** (`5 · 2^(μ − 5) + μ`). -/
theorem queryCost_commitmentWith (μ : ℕ) (t : Array K) :
    QueryCostAtMost (commitmentWith queryPermutation μ t) permutationCallCost
      (E2ECompleteness.Pcs.Cost.comCost μ) := by
  rw [E2ECompleteness.Pcs.commitmentWith_eqH, show keccak256With queryPermutation = implH implR from rfl,
    ← E2ECompleteness.Pcs.simulateQ_commitmentWithH]
  exact isWeightBound_simulateQ implR LeanVM.Rpm.hashBlocks permutationCallCost queryCost_implR
    (E2ECompleteness.Pcs.Cost.qc_commitmentWithH μ t)

/-- **An opening of a claim of at most `wLayout.n` coordinates makes at most `qpo wLayout.n` calls of `π`.** -/
theorem queryCost_proveClaimWithW (tree : Tree) (t : Array K) (c : Commitment) (cl : Claim)
    (hv : cl.point.length ≤ wLayout.n) :
    QueryCostAtMost (proveClaimWith queryPermutation nonceFuel tree t c cl) permutationCallCost (qpo wLayout.n) := by
  rw [E2ECompleteness.Pcs.proveClaimWith_eqH, show keccak256With queryPermutation = implH implR from rfl,
    show queryPermutation = implF implR from rfl, ← E2ECompleteness.Pcs.simulateQ_proveClaimWithH]
  exact isWeightBound_simulateQ implR LeanVM.Rpm.hashBlocks permutationCallCost queryCost_implR
    (E2ECompleteness.Pcs.Cost.cost_proveClaimWithH nonceFuel tree t c cl wLayout.n (blk wLayout.n) hv
      (by unfold blk; rw [V5zCore.wLayout_n]; norm_num))

/-- **`W`'s two operations' calls**: its commitment (`comCost 26 = 5 · 2^21 + 26`) and its opening of a claim of at
most `26` coordinates (`qpo 26`), the larger. -/
def qoW : ℕ := max (E2ECompleteness.Pcs.Cost.comCost wLayout.n) (qpo wLayout.n)

/-- **`AdaptiveSimT` from `AdaptOne tLayout`**, `W`'s calls counted `qoW` each. -/
theorem adaptiveSimT_of_adaptOne_qoW {good : List E → Prop} {ε : ℕ → ℝ≥0∞}
    (hA : ∀ Qpre, AdaptOne tLayout good ε Qpre) : AdaptiveSimT good false qoW ε :=
  adaptiveSimT_of_adaptOne hA (fun t ↦ (queryCost_commitmentWith _ t).mono (le_max_left _ _))
    fun tree t c cl hv ↦ (queryCost_proveClaimWithW tree t c cl hv).mono (le_max_right _ _)

end WCost

end

end V5z.StepWT

/-- info: 'V5z.StepWT.adaptiveSimT_of_adaptOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.adaptiveSimT_of_adaptOne

/-- info: 'V5z.StepWT.adaptiveSimT_of_adaptOne_qoW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.adaptiveSimT_of_adaptOne_qoW
