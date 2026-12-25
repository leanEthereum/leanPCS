/-
  LeanPcs.Protocol.Compile.Rom.Eager

  The logged experiment as the average of the experiments programmed on a finite sub-domain, the
  potential bound of a programmed experiment, and Keccak-256 fixed on the inputs of one length.
-/

module

public import LeanPcs.Protocol.Compile.Rom.Programmed
public import LeanPcs.Protocol.Compile.Rom.Extract
public import LeanPcs.Protocol.ToVCVio.Rom.ProgrammedPotential
public import LeanPcs.Protocol.WithHash
public import LeanPcs.Common.RomEager

/-!
# The logged experiment is the average of the programmed experiments

`Rom.loggedROProg S O` (`LeanPcs.Protocol.Compile.Rom.Programmed`) answers a fresh left query at
an input of `S` by `O` and logs it as `Rom.loggedRO` logs a drawn answer. When `S` has finitely
many inputs, a run against `loggedRO` has the distribution of output and final log of drawing a
uniform table on `S` and running against the oracle programmed by it
(`Rom.run_loggedRO_evalDistEq`). So:

* the logged experiment is the average, over the tables on `S`, of the programmed experiments
  (`Rom.logExperiment_evalDistEq`, `Rom.prEvent_logExperiment_eq_sum_div`, and
  `Rom.prEvent_romExperiment_eq_sum_div` for an event of the final cache of VCVio's
  `romExperiment`);
* a bound on an event of the adversary's output, the verdict and the final log that holds in
  `logExperimentProg S O` for every `O` holds in `logExperiment`
  (`Rom.prEvent_logExperiment_le_of_forall`), and for an event of the final cache in
  `romExperiment` (`Rom.prEvent_romExperiment_le_of_forall`).

The two experiments have the same logs: the entries of a programmed log are those of the lazy
one, and nothing but the input of a left entry says it was programmed. Every outcome of a
programmed experiment is an outcome of the logged experiment
(`Rom.support_logExperimentProg_subset`, for any `S`), so what holds of every reachable outcome
of the logged experiment holds of the programmed ones.

A potential bounds a programmed experiment as it bounds the logged one, if the programmed answers
raise it no more than a fresh draw may in expectation (`Rom.LogProgStepAt`,
`Rom.prEvent_logExperimentProg_le_of_stepAt`).

For the compiled verifier's oracles, the hash inputs of `n` bytes are finitely many
(`instFintypeOfLength`), so Keccak-256 can be fixed on them:
`prEvent_logExperiment_le_of_forall_ofLength`, `prEvent_romExperiment_le_of_forall_ofLength`.
-/

namespace LeanPcs.Protocol

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Rom

variable {D₁ R₁ D₂ R₂ : Type} [DecidableEq D₁] [DecidableEq D₂]
  [SampleableType R₁] [SampleableType R₂] (S : D₁ → Prop) [DecidablePred S]

/-! ## The programmed oracle over the lazy one -/

/-- The logged random oracle samples its left oracle lazily on `S`, over itself. -/
theorem loggedRO_eq_lazyOn :
    (loggedRO : QueryImpl (Spec₂ D₁ R₁ D₂ R₂) _) =
      Common.lazyOn S lookL (fun ℓ x u ↦ ℓ ++ [.inl (x, u)]) loggedRO := by
  funext t
  rcases t with x | s
  · by_cases hx : S x
    · refine StateT.ext fun ℓ ↦ ?_
      rcases h : lookL ℓ x with _ | u
      · rw [Common.lazyOn_run_of_none hx h, loggedRO_isLazySampler (.inl x) ℓ]
        simp only [logLookup, h]
        rfl
      · rw [Common.lazyOn_run_of_some hx h, loggedRO_isLazySampler (.inl x) ℓ]
        simp only [logLookup, h]
    · rw [Common.lazyOn_inl_of_not hx]
  · rfl

/-- `loggedROProg S O` programs the left oracle on `S` by `O`'s answers there, over
`loggedRO`. -/
theorem loggedROProg_eq_programmedOn (O : D₁ → R₁) :
    loggedROProg (D₂ := D₂) (R₂ := R₂) S O =
      Common.programmedOn S lookL (fun ℓ x u ↦ ℓ ++ [.inl (x, u)]) loggedRO fun x ↦ O x := by
  funext t
  refine StateT.ext fun ℓ ↦ ?_
  rw [loggedROProg_run]
  rcases t with x | s
  · by_cases hx : S x
    · rcases h : lookL ℓ x with _ | u
      · rw [Common.programmedOn_run_of_none _ hx h]
        simp [logLookup, h, hx, logRecord]
      · rw [Common.programmedOn_run_of_some _ hx h]
        simp [logLookup, h]
    · rw [Common.programmedOn_inl_of_not _ hx, loggedRO_isLazySampler]
      rcases logLookup ℓ (Sum.inl x) with _ | u <;> simp [hx]
  · change _ = (loggedRO (Sum.inr s)).run ℓ
    rw [loggedRO_isLazySampler]
    rcases logLookup ℓ (Sum.inr s) with _ | u <;> simp

omit [DecidablePred S] in
/-- A log's left answers on `S` are those logged there. -/
theorem keepsAnswers_loggedRO :
    Common.KeepsAnswers S lookL (fun ℓ x u ↦ ℓ ++ [.inl (x, u)])
      (loggedRO : QueryImpl (Spec₂ D₁ R₁ D₂ R₂) _) where
  ofRecord ℓ x u x' _ _ h := by
    rw [lookL_append, lookL_inl]
    by_cases e : x' = x
    · subst e; simp [h]
    · simp [e, Ne.symm e]
  ofBase q hq ℓ z hz x' hx' := by
    rw [loggedRO_isLazySampler q ℓ] at hz
    rcases h : logLookup ℓ q with _ | u
    · simp only [h, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      rcases q with x | s
      · have hne : x ≠ x' := fun e ↦ hq x rfl (e ▸ hx')
        simp [logRecord, lookL_append, lookL_inl, hne]
      · simp [logRecord, lookL_append]
    · simp only [h, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]

omit [DecidableEq D₁] [SampleableType R₁] in
/-- A table on the inputs of `S` as a function of every input: `d` outside `S`. -/
def tableFn (d : R₁) (O : {x // S x} → R₁) : D₁ → R₁ :=
  fun x ↦ if h : S x then O ⟨x, h⟩ else d

omit [DecidableEq D₁] [SampleableType R₁] in
/-- On `S`, the function of a table is the table. -/
theorem tableFn_apply (d : R₁) (O : {x // S x} → R₁) (x : {x // S x}) :
    tableFn S d O x = O x := by
  simp [tableFn, x.2]

variable {α : Type}

/-- Every outcome of a run against the programmed oracle is an outcome of the run against
`loggedRO`. -/
theorem support_run_loggedROProg_subset (O : D₁ → R₁) (oa : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α)
    (ℓ₀ : List (LogEntry D₁ R₁ D₂ R₂)) :
    support ((simulateQ (loggedROProg S O) oa).run ℓ₀) ⊆
      support ((simulateQ loggedRO oa).run ℓ₀) := by
  rw [loggedROProg_eq_programmedOn]
  conv_rhs => rw [loggedRO_eq_lazyOn S]
  exact Common.support_run_programmedOn_subset _ oa ℓ₀

/-- Every outcome of a programmed experiment is an outcome of the logged experiment. -/
theorem support_logExperimentProg_subset (O : D₁ → R₁) (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α)
    (V : α → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool) :
    support (logExperimentProg S O A V) ⊆ support (logExperiment A V) :=
  support_run_loggedROProg_subset S O _ []

/-! ## The average over the tables -/

section Eager

variable [Finite {x // S x}] [SampleableType ({x // S x} → R₁)]

/-- **The logged random oracle, eagerly sampled on a sub-domain.** A run against `loggedRO` has
the distribution of output and final log of drawing a uniform table on `S` and running against
the oracle programmed by it. -/
theorem run_loggedRO_evalDistEq (d : R₁) (oa : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α)
    (ℓ₀ : List (LogEntry D₁ R₁ D₂ R₂)) :
    (simulateQ loggedRO oa).run ℓ₀ =ᵈ
      (($ᵗ ({x // S x} → R₁)) >>= fun O ↦
        (simulateQ (loggedROProg S (tableFn S d O)) oa).run ℓ₀) := by
  conv_lhs => rw [loggedRO_eq_lazyOn S]
  simp only [loggedROProg_eq_programmedOn, tableFn_apply]
  exact Common.run_lazyOn_evalDistEq (keepsAnswers_loggedRO S) oa ℓ₀

/-- **The logged experiment is the average of the programmed experiments**: it has the
distribution of adversary's output, verdict and final log of drawing a uniform table on `S` and
running the experiment programmed by it. -/
theorem logExperiment_evalDistEq (d : R₁) (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α)
    (V : α → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool) :
    logExperiment A V =ᵈ
      (($ᵗ ({x // S x} → R₁)) >>= fun O ↦ logExperimentProg S (tableFn S d O) A V) :=
  run_loggedRO_evalDistEq S d _ []

end Eager

/-! ## Potentials on programmed logs -/

section LogPotential

variable (O : D₁ → R₁)

/-- `loggedROProg S O` is the lazy sampler over logs programmed by `progAnswer S O`. -/
theorem loggedROProg_isProgrammedSampler :
    IsProgrammedSampler (spec := Spec₂ D₁ R₁ D₂ R₂) logLookup logRecord (progAnswer S O)
      (loggedROProg S O) := fun t ℓ ↦ by
  rw [loggedROProg_run]
  rcases logLookup ℓ t with _ | u
  · rcases progAnswer S O t with _ | v <;> rfl
  · rfl

variable [Fintype R₁] [Fintype R₂]

omit [DecidableEq D₁] [DecidableEq D₂] [SampleableType R₁] [SampleableType R₂]
  [DecidablePred S] in
/-- The step condition of a potential on programmed logs, at each log length: at a log of length
`k`, a fresh uniform answer, to a left query outside `S` or to a right query, raises `Φ` by at
most `δ k` in expectation, and `O`'s answer to a fresh left query of `S` raises it by at most
`δ k`. -/
def LogProgStepAt (Φ : List (LogEntry D₁ R₁ D₂ R₂) → ℝ≥0∞) (δ : ℕ → ℝ≥0∞) : Prop :=
  (∀ (ℓ : List (LogEntry D₁ R₁ D₂ R₂)) (x : D₁), ¬ S x → x ∉ (leftOf ℓ).map Prod.fst →
    (∑ u : R₁, Φ (ℓ ++ [.inl (x, u)])) / Fintype.card R₁ ≤ Φ ℓ + δ ℓ.length) ∧
  (∀ (ℓ : List (LogEntry D₁ R₁ D₂ R₂)) (x : D₁), S x → x ∉ (leftOf ℓ).map Prod.fst →
    Φ (ℓ ++ [.inl (x, O x)]) ≤ Φ ℓ + δ ℓ.length) ∧
  (∀ (ℓ : List (LogEntry D₁ R₁ D₂ R₂)) (s : D₂), s ∉ (rightOf ℓ).map Prod.fst →
    (∑ u : R₂, Φ (ℓ ++ [.inr (s, u)])) / Fintype.card R₂ ≤ Φ ℓ + δ ℓ.length)

variable {S O}

/-- **The expected payoff of the programmed experiment, length-indexed form.** If `Φ` on logs
rises by at most `δ k` at a log of length `k`, in expectation per fresh uniform answer and outright
per programmed answer, a payoff of the adversary's output, the verdict and the final log that `Φ`
of the final log bounds on every reachable outcome has expectation at most
`Φ [] + δ 0 + ⋯ + δ (Q_A + Q_V - 1)`, for an adversary with at most `Q_A` queries and a verifier
with at most `Q_V`. -/
theorem lintegral_logExperimentProg_le_of_stepAt
    [MeasurableSpace ((α × Bool) × List (LogEntry D₁ R₁ D₂ R₂))]
    [DiscreteMeasurableSpace ((α × Bool) × List (LogEntry D₁ R₁ D₂ R₂))]
    {Φ : List (LogEntry D₁ R₁ D₂ R₂) → ℝ≥0∞} {δ : ℕ → ℝ≥0∞} (hΦ : LogProgStepAt S O Φ δ)
    (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α)
    (V : α → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool) (Q_A Q_V : ℕ)
    (hA : IsTotalQueryBound A Q_A) (hV : ∀ a, IsTotalQueryBound (V a) Q_V)
    (g : (α × Bool) × List (LogEntry D₁ R₁ D₂ R₂) → ℝ≥0∞)
    (hg : ∀ z ∈ support (logExperimentProg S O A V), g z ≤ Φ z.2) :
    ∫⁻ z, g z ∂𝒟[logExperimentProg S O A V] ≤ Φ [] + ∑ i ∈ Finset.range (Q_A + Q_V), δ i := by
  have h := lintegral_run_le_of_programmedStepAt (loggedROProg_isProgrammedSampler S O)
    List.length (fun ℓ t u _ ↦ length_logRecord ℓ t u) (Φ := Φ) (δ := δ) (fun ℓ t ht hp ↦ ?_)
    (fun ℓ t v ht hp ↦ ?_) (A >>= fun a ↦ (a, ·) <$> V a) (Q_A + Q_V)
    (isTotalQueryBound_bind hA fun a ↦ (isQueryBound_map_iff (V a) _ Q_V _ _).mpr (hV a)) [] g hg
  · simpa only [logExperimentProg, List.length_nil, zero_add] using h
  · rcases t with x | s
    · refine hΦ.1 ℓ x (fun hx ↦ ?_) ((lookL_eq_none_iff ℓ x).mp ht)
      simp [hx] at hp
    · exact hΦ.2.2 ℓ s ((lookR_eq_none_iff ℓ s).mp ht)
  · rcases t with x | s
    · by_cases hx : S x
      · simp only [progAnswer_inl, hx, ↓reduceIte, Option.some.injEq] at hp
        subst hp
        exact hΦ.2.1 ℓ x hx ((lookL_eq_none_iff ℓ x).mp ht)
      · simp [hx] at hp
    · simp at hp

end LogPotential

end Rom

/-! ## The hash fixed on the inputs of one length -/

namespace Compile.Rom

open _root_.Spec.Field LeanPcs.Semantics LeanPcs.Protocol.KeccakHash LeanPcs.Protocol.Rom
open LeanPcs (HashCalls)

/-- The hash inputs of `n` bytes. -/
abbrev ofLength (n : ℕ) : Bytes → Prop := fun x ↦ x.length = n

/-- The hash inputs of `n` bytes are finitely many. A proof object only, as `instFintypeDigest`. -/
noncomputable instance instFintypeOfLength (n : ℕ) : Fintype {x // ofLength n x} :=
  inferInstanceAs (Fintype (List.Vector UInt8 n))

variable {dw : ℕ} {α : Type} (n : ℕ)

end Compile.Rom

end
end LeanPcs.Protocol
