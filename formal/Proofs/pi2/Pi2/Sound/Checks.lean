module

public import Pi2.Sound.CircuitSound
public import Pi2.Sound.CircuitSetup

/-!
# π2's checks, from evaluated ones

`Checks fold cells` (`Pi2.Sound.Holds`) asks, at every deployment of the fold and every π1 setup commitment (the
model's is random), the instance's `Facts`, its shape, and the circuit part (`CircuitSound`). Each is a consequence
of one evaluable check at that setup commitment (`setupCheck`: the compiled circuit's, `Pi2.Circuit.acceptsCheck`,
its layout's, `layoutCheck`, and with the block fold the view's `blockDiagonal`, `blockCheck`), `σ`'s setup words taking the layout's tags (`sigmaPolyOf_eval_omega`):
`checks_of`.

The check is evaluated at the deployed setup commitments (`deployedSetups`, `lake exe pi2-checks`). It is **not**
proved uniform in the setup commitment: the compiled circuit depends on it through constants (π1's contract IV, which
the seed's hash reads, and the setup claim's root and out-of-domain answer, which the claim's hash reads), which the
compiler lays out as fresh zeros and packed ones, so the layout's rows and `σ` move with their bits.
`SetupUniform` states it, as a hypothesis: `checks` discharges `Checks` from it and the evaluated checks.
-/

@[expose] public section

namespace Pi2.Sound

open Polynomial LeanVM.Parameters Spec Spec.Pi2 Pi2.Circuit
open Pi2.Piop (omega)
open Security.Recursion (deployments instanceAt programIv)

/-- **The block fold's condition** on a circuit's view (`Spec::block_diagonal`, which the Rust asserts): none with
the fold values. -/
def blockCheck : Fold → Circuit → Bool
  | .values, _ => true
  | .block, c => (VerifierSpec.of c).blockDiagonal

/-- **The evaluated check of a deployment at π1's setup commitment**: the compiled circuit's and its layout's, on
π1's verifier recorded there, with π1's contract IV there, and the block fold's condition on its view. -/
def setupCheck (d : Spec.Recursion.Deployment) (s : LeanPcs.Commitment) : Bool :=
  let graph := Spec.Pi1.record d.pi1Shape s
  let iv := Spec.Pi1.contractIv d.pi1Shape programIv s
  acceptsCheck d.fold.rows graph iv &&
    layoutCheck d.fold graph (compileLayout d.fold.rows graph iv) (runFlow d.fold.rows graph iv)
      (runTrace d.fold.rows graph iv) &&
    blockCheck d.fold (adapt (compileLayout d.fold.rows graph iv))

section Of

variable {d : Spec.Recursion.Deployment} {st : Security.Recursion.Setup}

theorem instanceAt_circuit_layout (d : Spec.Recursion.Deployment) (st : Security.Recursion.Setup) :
    (instanceAt d st).circuit = adapt (compileLayout d.fold.rows (Spec.Pi1.record d.pi1Shape st.pi1)
      (Spec.Pi1.contractIv d.pi1Shape programIv st.pi1)) := rfl

theorem setupCheck_spec (h : setupCheck d st.pi1 = true) :
    acceptsCheck d.fold.rows (Spec.Pi1.record d.pi1Shape st.pi1) (Spec.Pi1.contractIv d.pi1Shape programIv st.pi1)
        = true ∧
      layoutCheck d.fold (Spec.Pi1.record d.pi1Shape st.pi1)
        (compileLayout d.fold.rows (Spec.Pi1.record d.pi1Shape st.pi1) (Spec.Pi1.contractIv d.pi1Shape programIv st.pi1))
        (runFlow d.fold.rows (Spec.Pi1.record d.pi1Shape st.pi1) (Spec.Pi1.contractIv d.pi1Shape programIv st.pi1))
        (runTrace d.fold.rows (Spec.Pi1.record d.pi1Shape st.pi1) (Spec.Pi1.contractIv d.pi1Shape programIv st.pi1))
        = true ∧
      blockCheck d.fold (instanceAt d st).circuit = true := by
  obtain ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨((Bool.and_eq_true _ _).mp h12).1, ((Bool.and_eq_true _ _).mp h12).2, h3⟩

theorem sigma_of (h : setupCheck d st.pi1 = true) :
    ∀ i < 2 ^ (instanceAt d st).circuit.logN, (sigmaPolyOf (instanceAt d st)).eval (omega i) =
      omega ((instanceAt d st).circuit.sigma.getD i 0) := by
  obtain ⟨h16, h24, -⟩ := shapeOk_spec (layoutCheck_spec (setupCheck_spec h).2.1).2.2.2.2.2.2.2.2.2.2.1
  rw [← instanceAt_circuit_layout] at h16 h24
  exact fun i hi ↦ sigmaPolyOf_eval_omega _ h16 (by unfold extBasis; omega) hi

/-- **The facts the bad sets take**, from the check. -/
theorem facts_of (h : setupCheck d st.pi1 = true) : Facts (instanceAt d st) := by
  obtain ⟨-, -, -, -, -, -, -, hK, -, -, hS, hsig, -, -⟩ := layoutCheck_spec (setupCheck_spec h).2.1
  have hσ' := sigma_of h
  obtain ⟨h16, h24, h5, -, -, -, -, hJ, -, hmg, hgr⟩ := shapeOk_spec hS
  have hinst := instanceAt_circuit_layout d st
  rw [← hinst] at h16 h24 h5 hJ hmg hgr
  have hsh := shape_of hS hK
  rw [← hinst] at hsh
  have hJ' : (compileLayout d.fold.rows (Spec.Pi1.record d.pi1Shape st.pi1)
      (Spec.Pi1.contractIv d.pi1Shape programIv st.pi1)).ports.length ≤ 2 ^ 24 := by
    rw [hinst, pubJ_adapt] at hJ; exact hJ
  refine ⟨hsh, fun i hi ↦ ⟨_, ?_, hσ' i hi⟩, fun i hi ↦ ?_, fun j hj ↦ ?_, h16, h24, h5, hJ, hmg, hgr⟩
  · rw [hinst, adapt_logN] at hi
    have := (sigmaOf_eq hinst hS hsig hσ' hi).2.2
    rwa [hinst, adapt_sigma]
  · rw [hinst, adapt_logN] at hi
    obtain ⟨he, hlt, -⟩ := sigmaOf_eq hinst hS hsig hσ' hi
    rw [he, hinst, adapt_logN, pubJ_adapt]
    unfold Pi2.Piop.tags
    by_cases hN : (compileLayout d.fold.rows (Spec.Pi1.record d.pi1Shape st.pi1)
        (Spec.Pi1.contractIv d.pi1Shape programIv st.pi1)).sigma.getD i 0 <
        2 ^ (compileLayout d.fold.rows (Spec.Pi1.record d.pi1Shape st.pi1)
          (Spec.Pi1.contractIv d.pi1Shape programIv st.pi1)).logN
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hN)
    · have hle := Nat.le_of_not_lt hN
      have hj := Nat.sub_lt_left_of_lt_add hle hlt
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hj, ?_⟩)
      rw [tauAll_adapt hj]
      exact Nat.add_sub_cancel' hle
  · rw [hinst, pubJ_adapt] at hj
    rw [hinst, tauAll_adapt hj]
    have : 2 ^ 24 + 2 ^ 24 < 2 ^ extBasis := by unfold extBasis; norm_num
    have hN : 2 ^ (compileLayout d.fold.rows (Spec.Pi1.record d.pi1Shape st.pi1)
        (Spec.Pi1.contractIv d.pi1Shape programIv st.pi1)).logN ≤ 2 ^ 24 :=
      Nat.pow_le_pow_right (by norm_num) (by rw [hinst, adapt_logN] at h24; exact h24)
    omega

/-- **The circuit part**, from the check. -/
theorem circuitSound_of (h : setupCheck d st.pi1 = true) :
    CircuitSound d st (streamCells d st.pi1) := by
  intro W P hashes hP hlen h40 hsat
  exact circuit_sound (instanceAt_circuit_layout d st) (setupCheck_spec h).1 (setupCheck_spec h).2.1 (sigma_of h) W P hashes
    hP hlen h40 hsat

end Of

/-- **`Checks` from the evaluated check at every setup commitment.** -/
theorem checks_of {fold : Fold} (h : ∀ d ∈ deployments fold, ∀ s, setupCheck d s = true) :
    Checks fold streamCells where
  facts d hd st := facts_of (h d hd st.pi1)
  fold_eq d hd st := (layoutCheck_spec (setupCheck_spec (h d hd st.pi1)).2.1).2.2.1.trans (by
    rcases List.mem_cons.mp hd with rfl | hd
    · rfl
    · rcases List.mem_singleton.mp hd with rfl; rfl)
  logRow d hd st := by
    rw [instanceAt_circuit_layout, adapt_logRow, (layoutCheck_spec (setupCheck_spec (h d hd st.pi1)).2.1).2.1]
    rcases List.mem_cons.mp hd with rfl | hd
    · rfl
    · rcases List.mem_singleton.mp hd with rfl; rfl
  logN d hd st := by
    rw [instanceAt_circuit_layout, adapt_logN, (layoutCheck_spec (setupCheck_spec (h d hd st.pi1)).2.1).1]
    rcases List.mem_cons.mp hd with rfl | hd
    · rfl
    · rcases List.mem_singleton.mp hd with rfl; rfl
  reads d hd st := (layoutCheck_spec (setupCheck_spec (h d hd st.pi1)).2.1).2.2.2.1
  calls d hd st := (layoutCheck_spec (setupCheck_spec (h d hd st.pi1)).2.1).2.2.2.2.1
  circuit d hd st := circuitSound_of (h d hd st.pi1)
  blockDiag hfold d hd st := by
    have hb := (setupCheck_spec (h d hd st.pi1)).2.2
    have hdf : d.fold = fold := by
      rcases List.mem_cons.mp hd with rfl | hd
      · rfl
      · rcases List.mem_singleton.mp hd with rfl; rfl
    rw [hdf, hfold] at hb
    exact hb

/-! ## At the deployed setup commitments -/

/-- **The deployed π1 setup commitments** of a fold's deployments: the reference's (`SetupRoots::REFERENCE`) and the
benchmark's. -/
def deployedSetups (fold : Fold) : List (Spec.Recursion.Deployment × LeanPcs.Commitment) :=
  [(Spec.Recursion.reference fold, Spec.Pi1.Data.setupReference), (Spec.Recursion.bench8 fold, Spec.Pi1.Data.setupBench8)]

/-- **The check is uniform in π1's setup commitment** (not proved; see the module's docstring): at each deployment,
its value at every setup commitment is its value at the deployed one. -/
def SetupUniform (fold : Fold) : Prop := ∀ p ∈ deployedSetups fold, ∀ s, setupCheck p.1 s = setupCheck p.1 p.2

/-- **`Checks` from the uniformity and the checks evaluated at the deployed setup commitments.** -/
theorem checks {fold : Fold} (hu : SetupUniform fold) (he : ∀ p ∈ deployedSetups fold, setupCheck p.1 p.2 = true) :
    Checks fold streamCells := by
  refine checks_of fun d hd s ↦ ?_
  rcases List.mem_cons.mp hd with rfl | hd
  · exact (hu _ List.mem_cons_self s).trans (he _ List.mem_cons_self)
  · rcases List.mem_singleton.mp hd with rfl
    have hm : (Spec.Recursion.bench8 fold, Spec.Pi1.Data.setupBench8) ∈ deployedSetups fold := by simp [deployedSetups]
    exact (hu _ hm s).trans (he _ hm)

end Pi2.Sound

/-- info: 'Pi2.Sound.checks_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Sound.checks_of

/-- info: 'Pi2.Sound.checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Sound.checks

end
