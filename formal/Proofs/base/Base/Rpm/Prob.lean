-- Ported from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch `mumbai`, commit
-- 6175f1a07f0dc33bd3d640de0063d1006143ee91, file common/Common/Prob.lean (MIT OR Apache-2.0): the
-- declarations leanVM `3f48028f`'s `common` dropped. Changes: module style; only those declarations.
module

public import Common.Prob

@[expose] public section

/-!
# Game-playing lemmas: what leanVM `3f48028f`'s `Common.Prob` lacks

* `forall_mem_support_run_of_bad`: a simulation that keeps bad states bad, started bad, ends bad;
* `prEvent_run_and_not_bad_eq`, `prEvent_run_bad_eq`: two simulations identical until bad give
  every event away from a bad final state, and the bad final state itself, the same probability;
* `inv_of_mem_support_run`: an invariant every step keeps holds on every reachable final state.
-/

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Common

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α : Type}

section UntilBad

variable {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} [AnswerMeasure spec']

omit [AnswerMeasure spec'] in
/-- A simulation started from a bad state ends in a bad state whenever its handler keeps bad
states bad. -/
theorem forall_mem_support_run_of_bad
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_mono : ∀ t s, bad s → ∀ z ∈ support ((impl t).run s), bad z.2)
    (oa : OracleComp spec α) {s₀ : σ} (h_bad : bad s₀) :
    ∀ z ∈ support ((simulateQ impl oa).run s₀), bad z.2 := by
  induction oa using OracleComp.inductionOn generalizing s₀ with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact h_bad
  | query_bind t k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨us, hus, hz⟩ := hz
    exact ih us.1 (h_mono t s₀ h_bad us hus) z hz

/-- Two simulations whose handlers agree on good-to-good steps and keep bad states bad give every
event the same probability away from a bad final state (VCVio's
`prEvent_simulateQ_run_and_not_bad_eq`). -/
theorem prEvent_run_and_not_bad_eq
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → ∀ q : spec.Range t × σ → Prop,
      Pr{let z ← (impl₁ t).run s}[q z ∧ ¬bad z.2] =
        Pr{let z ← (impl₂ t).run s}[q z ∧ ¬bad z.2])
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (h_mono₂ : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) (p : α × σ → Prop) :
    Pr{let z ← (simulateQ impl₁ oa).run s₀}[p z ∧ ¬bad z.2] =
      Pr{let z ← (simulateQ impl₂ oa).run s₀}[p z ∧ ¬bad z.2] := by
  induction oa using OracleComp.inductionOn generalizing s₀ with
  | pure a => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind t k ih =>
    by_cases hb : bad s₀
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h =>
          h.2 (forall_mem_support_run_of_bad impl₁ bad h_mono₁ _ hb z hz),
        prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h =>
          h.2 (forall_mem_support_run_of_bad impl₂ bad h_mono₂ _ hb z hz)]
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind]
      let : MeasurableSpace (spec.Range t × σ) := ⊤
      let G : Set (spec.Range t × σ) := {us | ¬bad us.2}
      have hcont (impl : QueryImpl spec (StateT σ (OracleComp spec')))
          (h_mono : ∀ t s, bad s → ∀ z ∈ support ((impl t).run s), bad z.2)
          (us : spec.Range t × σ) :
          Pr{let z ← (simulateQ impl (k us.1)).run us.2}[p z ∧ ¬bad z.2] =
            G.indicator (fun us =>
              Pr{let z ← (simulateQ impl (k us.1)).run us.2}[p z ∧ ¬bad z.2]) us := by
        by_cases hus : bad us.2
        · rw [Set.indicator_of_notMem (by simpa [G] using hus),
            prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h =>
              h.2 (forall_mem_support_run_of_bad impl bad h_mono _ hus z hz)]
        · rw [Set.indicator_of_mem (by simpa [G] using hus)]
      have hrestrict : 𝒟[(impl₁ t).run s₀].restrict G = 𝒟[(impl₂ t).run s₀].restrict G := by
        refine Measure.ext fun A hA => ?_
        rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
        change 𝒟[(impl₁ t).run s₀] {z | z ∈ A ∧ ¬bad z.2} =
          𝒟[(impl₂ t).run s₀] {z | z ∈ A ∧ ¬bad z.2}
        rw [← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
        exact h_agree t s₀ hb (· ∈ A)
      rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
      calc ∫⁻ us, Pr{let z ← (simulateQ impl₁ (k us.1)).run us.2}[p z ∧ ¬bad z.2]
            ∂𝒟[(impl₁ t).run s₀]
          = ∫⁻ us, G.indicator (fun us =>
              Pr{let z ← (simulateQ impl₂ (k us.1)).run us.2}[p z ∧ ¬bad z.2]) us
              ∂𝒟[(impl₁ t).run s₀] := by
            refine lintegral_congr fun us => ?_
            rw [hcont impl₁ h_mono₁ us]
            by_cases hus : us ∈ G
            · rw [Set.indicator_of_mem hus, Set.indicator_of_mem hus, ih us.1 us.2]
            · rw [Set.indicator_of_notMem hus, Set.indicator_of_notMem hus]
        _ = ∫⁻ us, Pr{let z ← (simulateQ impl₂ (k us.1)).run us.2}[p z ∧ ¬bad z.2]
              ∂(𝒟[(impl₁ t).run s₀].restrict G) :=
            lintegral_indicator MeasurableSet.of_discrete _
        _ = ∫⁻ us, Pr{let z ← (simulateQ impl₂ (k us.1)).run us.2}[p z ∧ ¬bad z.2]
              ∂(𝒟[(impl₂ t).run s₀].restrict G) := by rw [hrestrict]
        _ = ∫⁻ us, Pr{let z ← (simulateQ impl₂ (k us.1)).run us.2}[p z ∧ ¬bad z.2]
              ∂𝒟[(impl₂ t).run s₀] := by
            rw [← lintegral_indicator MeasurableSet.of_discrete]
            exact lintegral_congr fun us => (hcont impl₂ h_mono₂ us).symm

/-- Two simulations identical until bad end in a bad state with the same probability. -/
theorem prEvent_run_bad_eq
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → ∀ q : spec.Range t × σ → Prop,
      Pr{let z ← (impl₁ t).run s}[q z ∧ ¬bad z.2] =
        Pr{let z ← (impl₂ t).run s}[q z ∧ ¬bad z.2])
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (h_mono₂ : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) :
    Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] =
      Pr{let z ← (simulateQ impl₂ oa).run s₀}[bad z.2] := by
  have h₁ := prEvent_add_prEvent_not_eq_prEvent_true ((simulateQ impl₁ oa).run s₀)
    fun z => bad z.2
  have h₂ := prEvent_add_prEvent_not_eq_prEvent_true ((simulateQ impl₂ oa).run s₀)
    fun z => bad z.2
  have hng := prEvent_run_and_not_bad_eq impl₁ impl₂ bad h_agree h_mono₁ h_mono₂ oa s₀
    (fun _ ↦ True)
  simp only [true_and] at hng
  rw [OracleComp.prEvent_true_eq_one] at h₁ h₂
  have hne : Pr{let z ← (simulateQ impl₂ oa).run s₀}[¬bad z.2] ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
  rw [ENNReal.eq_sub_of_add_eq (hng ▸ hne) h₁, ENNReal.eq_sub_of_add_eq hne h₂, hng]

end UntilBad

section Invariant

variable {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}

/-- Invariants preserved by every step hold on every reachable final state. -/
theorem inv_of_mem_support_run
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (inv : σ → Prop)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (oa : OracleComp spec α) {s : σ} (hs : inv s) :
    ∀ z ∈ support ((simulateQ impl oa).run s), inv z.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact hs
  | query_bind t k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨us, hus, hz⟩ := hz
    exact ih us.1 (hinv t s hs us hus) z hz

end Invariant

end Common

/-- info: 'Common.prEvent_run_and_not_bad_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Common.prEvent_run_and_not_bad_eq

/-- info: 'Common.prEvent_run_bad_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Common.prEvent_run_bad_eq

/-- info: 'Common.inv_of_mem_support_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Common.inv_of_mem_support_run
