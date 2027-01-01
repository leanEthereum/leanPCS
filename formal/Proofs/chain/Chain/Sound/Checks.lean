module

public import Chain.Sound.Holds
public import Pi2.Sound.CircuitSound
public import Pi2.Sound.CircuitSetup
public import Pi2.Eval.Sound.Checks

/-!
# π2's checks on a target, from evaluated ones

This file generalizes `Pi2.Sound.Checks` to a target. Each part of `Checks` follows from the evaluated check
`Target.setupCheck` at the first setup commitment (`checks_of`).
-/

open LeanPCS

@[expose] public section

namespace Chain.Target

open Polynomial Spec Spec.Pi2 Pi2.Circuit Pi2.Sound
open Pi2.Piop (omega)
open LeanPCS.Security.Recursion (Setup)

variable {T : Target} {st : Setup}

theorem instanceAt_circuit_layout (T : Target) (st : Setup) :
    (T.instanceAt st).circuit = adapt (compileLayout T.fold.rows (T.graph st.fixed) (T.iv st.fixed)) := rfl

theorem setupCheck_spec (h : T.setupCheck st.fixed = true) :
    acceptsCheck T.fold.rows (T.graph st.fixed) (T.iv st.fixed) = true ∧
      layoutCheck T.fold (T.graph st.fixed) (compileLayout T.fold.rows (T.graph st.fixed) (T.iv st.fixed))
        (runFlow T.fold.rows (T.graph st.fixed) (T.iv st.fixed))
        (runTrace T.fold.rows (T.graph st.fixed) (T.iv st.fixed)) = true ∧
      blockCheck T.fold (T.instanceAt st).circuit = true := by
  obtain ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨((Bool.and_eq_true _ _).mp h12).1, ((Bool.and_eq_true _ _).mp h12).2, h3⟩

theorem sigma_of (h : T.setupCheck st.fixed = true) :
    ∀ i < 2 ^ (T.instanceAt st).circuit.logN, (sigmaPolyOf (T.instanceAt st)).eval (omega i) =
      omega ((T.instanceAt st).circuit.sigma.getD i 0) := by
  have hS := shapeOk_spec (layoutCheck_spec (setupCheck_spec h).2.1).shape
  have h16 := hS.logN_ge
  have h24 := hS.logN_le
  rw [← instanceAt_circuit_layout] at h16 h24
  exact fun i hi ↦ sigmaPolyOf_eval_omega _ h16 (by unfold extBasis; omega) hi

/-- The check gives the facts that the bad sets take. -/
theorem facts_of (h : T.setupCheck st.fixed = true) : Facts (T.instanceAt st) := by
  have hl := layoutCheck_spec (setupCheck_spec h).2.1
  have hK := hl.kappa
  have hS := hl.shape
  have hsig := hl.sigma
  have hσ' := sigma_of h
  obtain ⟨h16, h24, h5, -, -, -, -, hJ, -, hmg, hgr⟩ := shapeOk_spec hS
  have hinst := instanceAt_circuit_layout T st
  rw [← hinst] at h16 h24 h5 hJ hmg hgr
  have hsh := shape_of hS hK
  rw [← hinst] at hsh
  have hJ' : (compileLayout T.fold.rows (T.graph st.fixed) (T.iv st.fixed)).ports.length ≤ 2 ^ 24 := by
    rw [hinst, pubJ_adapt] at hJ; exact hJ
  refine ⟨hsh, fun i hi ↦ ⟨_, ?_, hσ' i hi⟩, fun i hi ↦ ?_, fun j hj ↦ ?_, h16, h24, h5, hJ, hmg, hgr⟩
  · rw [hinst, adapt_logN] at hi
    have := (sigmaOf_eq hinst hS hsig hσ' hi).2.2
    rwa [hinst, adapt_sigma]
  · rw [hinst, adapt_logN] at hi
    obtain ⟨he, hlt, -⟩ := sigmaOf_eq hinst hS hsig hσ' hi
    rw [he, hinst, adapt_logN, pubJ_adapt]
    unfold Pi2.Piop.tags
    by_cases hN : (compileLayout T.fold.rows (T.graph st.fixed) (T.iv st.fixed)).sigma.getD i 0 <
        2 ^ (compileLayout T.fold.rows (T.graph st.fixed) (T.iv st.fixed)).logN
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hN)
    · have hle := Nat.le_of_not_lt hN
      have hj := Nat.sub_lt_left_of_lt_add hle hlt
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hj, ?_⟩)
      rw [tauAll_adapt hj]
      exact Nat.add_sub_cancel' hle
  · rw [hinst, pubJ_adapt] at hj
    rw [hinst, tauAll_adapt hj]
    have : 2 ^ 24 + 2 ^ 24 < 2 ^ extBasis := by unfold extBasis; norm_num
    have hN : 2 ^ (compileLayout T.fold.rows (T.graph st.fixed) (T.iv st.fixed)).logN ≤ 2 ^ 24 :=
      Nat.pow_le_pow_right (by norm_num) (by rw [hinst, adapt_logN] at h24; exact h24)
    omega

/-- The check gives the circuit part. -/
theorem circuitSound_of (h : T.setupCheck st.fixed = true) : T.CircuitSound st := by
  intro W P hashes hP hlen h40 hsat
  exact circuit_sound (instanceAt_circuit_layout T st) (setupCheck_spec h).1 (setupCheck_spec h).2.1
    (sigma_of h) W P hashes hP hlen h40 hsat

/-- The evaluated check at every first setup commitment gives `Checks`. -/
theorem checks_of (h : ∀ c, T.setupCheck c = true) : T.Checks where
  facts st := facts_of (h st.fixed)
  fold_eq st := (layoutCheck_spec (setupCheck_spec (h st.fixed)).2.1).fold
  logRow st := by
    rw [instanceAt_circuit_layout, adapt_logRow, (layoutCheck_spec (setupCheck_spec (h st.fixed)).2.1).logWidth]
  logN st := by
    rw [instanceAt_circuit_layout, adapt_logN, (layoutCheck_spec (setupCheck_spec (h st.fixed)).2.1).logN]
  reads st := (layoutCheck_spec (setupCheck_spec (h st.fixed)).2.1).reads
  calls st := (layoutCheck_spec (setupCheck_spec (h st.fixed)).2.1).calls
  circuit st := circuitSound_of (h st.fixed)
  blockDiag hfold st := by
    have hb := (setupCheck_spec (h st.fixed)).2.2
    rw [hfold] at hb
    exact hb

end Chain.Target

end
