module

public import LeanPcs.Zk.Masked.Instance
public import LeanPcs.Zk.Masked.RefusalRare
public import LeanPcs.Zk.Masked.Step.RomCloseLazy
public import LeanPcs.Zk.Stop.Real
public import LeanPcs.Complete.ZkRefusalLazy

/-!
# What the zero-knowledge proof gives the refusals' bound of completeness

The completeness of the zero-knowledge layout bounds the honest prover's refusals from two facts
on the Merkle-lazy world on the honest table in leanPCS's layout (`leanPcsLayout`), run with a
distinguisher's environment (`envOf`) (`LeanPcs.Complete.zkRefusal_le_of_zk`):

* `lazyLeReal`: the Merkle-lazy world says `true` at most `leaveError Q` more often than the real
  world, from the transfer (`LeanPcs.Zk.real_close_rom`) and the Merkle-lazy step
  (`rom_close_lazy`).
* `lazyRefusalRare`: for the distinguisher that counts the refusals, whose choices count the
  refusals (`refusal_counts`), the Merkle-lazy world says `false` within `refusalErrorZk Q`
  (`lazyFalse_le`).
-/

@[expose] public section

open Security

namespace LeanPcs.Zk.Masked

open Spec.LeanPcs Security.LeanPcs Spec.Field Spec.LeanIsa LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile Spec.Verifier.Compile LeanPcs.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

attribute [local instance] leanPcs_facts leanPcs_m2 leanPcs_rare

/-- The probability that the Merkle-lazy world on the honest table, in leanPCS's layout, says
`true` to a distinguisher. -/
noncomputable def lazyTrue (distinguisher : ZeroKnowledgeDistinguisher) : ℝ≥0∞ :=
  Pr{let b ← lazyWorld false (realPick leanPcsLayout) (envOf distinguisher)}[b = true]

/-! ## Leaving the real world -/

/-- **The error of leaving the real world** for the Merkle-lazy world on the honest table: the
transfer's `(Q + 2^82)² / 2^508`, then the Merkle-lazy step's `lazyError Q`. -/
noncomputable def leaveError (Q : ℕ) : ℚ := ((Q : ℚ) + 2 ^ 82) ^ 2 / 2 ^ 508 + lazyError leanPcsLayout Q

/-- **The Merkle-lazy world says `true` at most `leaveError Q` more often than the real world.** -/
theorem lazyLeReal : Complete.LazyLeReal lazyTrue leaveError := by
  intro distinguisher Q hD
  have h1 := (real_close_rom distinguisher Q hD).2
  rw [transferError_eq] at h1
  have h2 := (rom_close_lazy (envOf distinguisher) Q (envOf_callsAtMost hD)).2
  rw [← romWorld_eq_romWorldE] at h2
  have ht : (0 : ℝ) ≤ ((((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 : Rat) : ℝ) :=
    Rat.cast_nonneg.mpr (div_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _))
  have hl : (0 : ℝ) ≤ ((lazyError leanPcsLayout Q : Rat) : ℝ) := Rat.cast_nonneg.mpr (lazyError_nonneg Q)
  calc lazyTrue distinguisher
      ≤ Pr{let b ← romWorld distinguisher}[b = true] + ENNReal.ofReal (lazyError leanPcsLayout Q) := h2
    _ ≤ ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) +
          ENNReal.ofReal ((((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 : Rat) : ℝ) +
          ENNReal.ofReal (lazyError leanPcsLayout Q) := by gcongr
    _ = ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) +
          ENNReal.ofReal (leaveError Q) := by
        rw [add_assoc, ← ENNReal.ofReal_add ht hl, leaveError, Rat.cast_add]

/-! ## The distinguisher that counts the refusals -/

/-- A computation of the statement's model, mapped, in the game. -/
theorem lazyOps_lift_map {α β : Type} (f : α → β) (x : Rpm.Comp α) :
    lazyOps.lift (f <$> x) = f <$> lazyOps.lift x :=
  Rpm.Free.interp_map askL f x

/-- **How the choice that counts the refusals decides**, from its point: false exactly when the
point hides the data and it is given no proof; or always true. -/
theorem refusalChoice_decides (ch : ZkCompletenessChoice) (commitment : Commitment) (σ : RomSim)
    (c : RomCache) :
    ∀ y ∈ support (runS (lazyOps.lift ((Complete.refusalChoice ch).choosePoint commitment)) σ c),
      y.1.1.2 = (fun proof ↦ pure (!(Zk.hides y.1.1.1 && proof.isNone))) ∨
        y.1.1.2 = fun _ ↦ pure true := by
  have key : ∀ choice : ZeroKnowledgeChoice,
      (choice = ⟨ch.n, ch.logInvRate, ch.data, Complete.refusalPoint ch⟩ ∨
        choice = ⟨16, 1, Vector.replicate _ 0, Complete.countPoint 16⟩) →
      ∀ y ∈ support (runS (lazyOps.lift (choice.choosePoint commitment)) σ c),
        y.1.1.2 = (fun proof ↦ pure (!(Zk.hides y.1.1.1 && proof.isNone))) ∨
          y.1.1.2 = fun _ ↦ pure true := by
    rintro choice (rfl | rfl) y hy
    · have hy' : y ∈ support (runS ((fun p ↦ (p, fun proof : Option Proof ↦
          (pure (!(Zk.hides p && proof.isNone)) : Rpm.Comp Bool))) <$>
          lazyOps.lift (ch.choosePoint commitment)) σ c) := by
        rw [← lazyOps_lift_map]
        exact hy
      obtain ⟨y', -, rfl⟩ := mem_support_runS_map hy'
      exact Or.inl rfl
    · have hy' : y ∈ support (runS (pure (Vector.replicate 16 0, fun _ ↦ pure true)) σ c) := hy
      rw [runS_pure, support_pure, Set.mem_singleton_iff] at hy'
      subst hy'
      exact Or.inr rfl
  exact key _ (Complete.refusalChoice_cases ch)

/-- **The choices of the distinguisher that counts the refusals count the refusals**, as an
environment's: admitted, and its choice of the point a computation of the statement's model, which
keeps the cache, deciding as `RefusalDecides` says. -/
theorem refusal_counts (adversary : ZkCompletenessAdversary) (s : RomSim × RomCache) :
    ∀ c ∈ support (choiceRun plainBase (envOf (Complete.refusalDistinguisher adversary)) s),
      CountsRefusals c.1 := by
  intro c hc
  have hc' : ((c.1, c.2.1), c.2.2) ∈ support (runS ((fun ch : ZkCompletenessChoice ↦
      (⟨(Complete.refusalChoice ch).n, (Complete.refusalChoice ch).logInvRate,
        (Complete.refusalChoice ch).data, fun commitment ↦
        (fun pd ↦ (pd.1, fun proof ↦ liftE (pd.2 proof))) <$>
          liftE ((Complete.refusalChoice ch).choosePoint commitment)⟩ : EnvChoice leanPcsLayout)) <$>
      lazyOps.lift adversary) s.1 s.2) := by
    have h := mem_support_inRom_run hc
    simp only [lazyOps_env, envOf, Complete.refusalDistinguisher, embedE_map, embedE_liftE,
      lazyOps_lift_map, Functor.map_map] at h
    exact h
  obtain ⟨y, -, hy⟩ := mem_support_runS_map hc'
  rw [show c.1 = _ from congrArg (fun t ↦ t.1.1) hy]
  refine ⟨Complete.zkValid_refusalChoice _, fun commitment σ ch z hz ↦ ?_⟩
  simp only [lazyOps_env, embedE_map, embedE_liftE] at hz
  obtain ⟨z', hz', rfl⟩ := mem_support_runS_map hz
  refine ⟨?_, runS_cache_le (isZ_lift _) σ ch z' hz'⟩
  rcases refusalChoice_decides y.1.1 commitment σ ch z' hz' with h | h
  · left
    funext proof
    rw [h]
    rfl
  · right
    funext proof
    rw [h]
    rfl

/-- **The Merkle-lazy world makes a commitment and opens it on a point that hides the data**,
except with probability `refusalErrorZk Q`. -/
theorem lazyRefusalRare : Complete.LazyRefusalRare lazyTrue refusalErrorZk := by
  intro adversary Q hA
  have h := lazyFalse_le (fun _ ↦ trivial)
    (envOf_callsAtMost (Complete.refusalDistinguisher_calls hA)) (refusal_counts adversary _)
  have h1 : Pr{let b ← lazyWorld false (realPick leanPcsLayout) (envOf (Complete.refusalDistinguisher adversary))}[
      b = false] = 1 - lazyTrue (Complete.refusalDistinguisher adversary) := by
    unfold lazyTrue
    rw [← prEvent_not_eq_one_sub]
    exact prEvent_congr _ _ _ fun b ↦ by cases b <;> simp
  rw [h1] at h
  exact tsub_le_iff_left.mp h

end LeanPcs.Zk.Masked

end
