-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The pattern is membership's
-- (`Membership/Soundness/{Games,PcsBound}.lean`).
module

public import Pi1.Sound.Statement
public import PcsUse.Sponge
public import PcsUse.Multi
public import PcsUse.Basic
public import Security.Pi1
public import PcsUse.Chain

/-!
# π1's experiment as a game with openings

`Security.Pi1.knowledgeSoundnessExperiment` is the setup and the adversary (`game`), recorded, then π1's verifier
(`preU`) and, when it returns claims, the openings verified in order (`experiment_eq`: `PcsUse.openingExperiment`
read by `toOutcome`). Its events on public inputs of 32 bytes are no likelier in the **capped** game, whose verifier
returns nothing on other lengths (`preC`, `Pr_capped`), so that its calls are bounded by the verifier's on 32 bytes.

* `always_true`, `cost_bind`, `cost_pure`, `cost_map`, `cost_mono` (exported from `PcsUse`, `PcsUse.Chain`): the
  call lemmas the bounds use (the probability ones are `PcsUse`'s: `Pr_bind_le_prefix`, `Pr_run_le_of_always`).
-/

@[expose] public section

open Security

open OracleComp OracleSpec

namespace Pi1.Sound

open Spec Security.Pi1 LeanVM.Parameters LeanPcs.Field
open Security.Frame (recorded)
open PcsUse (Always)

/-! ## Probabilities and calls -/

export PcsUse (always_true)
export PcsUse.Chain (cost_bind cost_pure cost_map cost_mono)

/-! ## The game -/

variable (deployment : Deployment)

/-- The setup, its calls not recorded. -/
def setupC : Rpm.Comp (Option Spec.LeanPcs.Commitment) :=
  (·.map (·.commitment)) <$> Spec.LeanPcs.Prover.commit Rpm.queryPermutation (Spec.Pi1.setupShape deployment.shape)
    (Spec.Pi1.setupWords deployment.program deployment.shape)

/-- The adversary, given the setup's commitment (none: the default attempt). -/
def adv (adversary : Adversary) : Option Spec.LeanPcs.Commitment → Rpm.Comp Attempt
  | some setup => adversary setup
  | none => pure default

/-- **The setup, then the adversary.** -/
def game (adversary : Adversary) : Rpm.Comp (Option Spec.LeanPcs.Commitment × Attempt) :=
  setupC deployment >>= fun c ↦ (fun a ↦ (c, a)) <$> adv adversary c

/-- **π1's verifier** at the setup's commitment (none: nothing). -/
def preU (a : Option Spec.LeanPcs.Commitment × Attempt) : Rpm.Comp (Option (List Bytes)) :=
  match a.1 with
  | some setup => Spec.Pi1.verifyWith Rpm.queryPermutation deployment.shape setup deployment.programIv
      a.2.publicInput a.2.stream
  | none => pure none

/-- **π1's verifier on public inputs of 32 bytes** (nothing on others). -/
def preC (a : Option Spec.LeanPcs.Commitment × Attempt) : Rpm.Comp (Option (List Bytes)) :=
  if a.2.publicInput.length = 32 then preU deployment a else pure none

/-- The openings are verified when the verifier returns claims. -/
def gate (_ : Option Spec.LeanPcs.Commitment × Attempt) (b : Option (List Bytes)) : Bool := b.isSome

/-- The attempt's openings. -/
def openingsOf (a : Option Spec.LeanPcs.Commitment × Attempt) : List (Bytes × Bytes) := a.2.openings

/-- Nothing after the openings. -/
def post (_ : Option Spec.LeanPcs.Commitment × Attempt) (_ : Option (List Bytes)) (_ : List Bool) : Rpm.Comp Unit :=
  pure ()

/-- The verdict of `acceptsWith`: claims returned, the openings of exactly those, each well-formed, each accepted. -/
def verdict (a : Option Spec.LeanPcs.Commitment × Attempt) : Option (List Bytes) → List Bool → Bool
  | none, _ => false
  | some claims, verdicts =>
    a.2.openings.map Prod.fst == claims && claims.all Spec.Frame.wellFormed && verdicts.all id

/-- The game's outcome. -/
abbrev GOutcome : Type := PcsUse.OpeningOutcome (Option Spec.LeanPcs.Commitment × Attempt) (Option (List Bytes)) Unit

/-- `Security.Pi1`'s outcome of the game's. -/
def toOutcome (z : GOutcome) : Outcome := ⟨z.value.2, z.log, verdict z.value z.checked z.verdicts⟩

/-- **The game with openings**, with the verifier `pre`. -/
def experimentO (pre : Option Spec.LeanPcs.Commitment × Attempt → Rpm.Comp (Option (List Bytes)))
    (adversary : Adversary) : Rpm.Comp GOutcome :=
  PcsUse.openingExperiment (game deployment adversary) pre gate openingsOf post

/-- **The knowledge-soundness experiment is the game with openings**, with π1's verifier. -/
theorem experiment_eq (adversary : Adversary) :
    knowledgeSoundnessExperiment deployment adversary =
      toOutcome <$> experimentO deployment (preU deployment) adversary := by
  unfold knowledgeSoundnessExperiment experimentO PcsUse.openingExperiment game
  rw [PcsUse.recorded_bind]
  simp only [map_bind, bind_assoc]
  show recorded (setupC deployment) >>= _ = recorded (setupC deployment) >>= _
  refine bind_congr fun p ↦ ?_
  obtain ⟨setup, setupLog⟩ := p
  rcases setup with _ | setup
  · conv_lhs => rw [← List.append_nil setupLog]
    rfl
  · simp only [adv, PcsUse.recorded_map, bind_map_left]
    refine bind_congr fun q ↦ ?_
    obtain ⟨attempt, log⟩ := q
    simp only [preU, acceptsWith, bind_assoc]
    refine bind_congr fun b ↦ ?_
    rcases b with _ | claims
    · rfl
    · simp only [bind_assoc, pure_bind]
      rfl

/-- What follows the game keeps its value and log. -/
theorem always_restOpen {α β γ : Type} (pre : α → Rpm.Comp β) (gate : α → β → Bool)
    (openings : α → List (Bytes × Bytes)) (post : α → β → List Bool → Rpm.Comp γ) (a : α) (log : Rpm.Log) :
    Always (PcsUse.restOpen pre gate openings post a log) fun z ↦ z.value = a ∧ z.log = log := by
  unfold PcsUse.restOpen
  exact PcsUse.always_bind (always_true _) fun _ _ ↦ PcsUse.always_bind (always_true _) fun _ _ ↦
    PcsUse.always_bind (always_true _) fun _ _ ↦ ⟨rfl, rfl⟩

/-- An event no value of a computation has is of probability zero from any edges. -/
theorem Pr_runFrom_eq_zero_of_always {α : Type} {c : Rpm.Comp α} {P : α → Prop} (h : Always c P)
    (E : PcsUse.Edges) (q : α → Prop) (hq : ∀ a, P a → ¬ q a) : Pr{let y ← PcsUse.runFrom c E}[q y] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun y hy hqy ↦
    hq y (PcsUse.mem_support_of_always h y (support_simulateQ_run'_subset _ _ _ hy)) hqy

/-- **Events on 32-byte public inputs are no likelier in the capped game.** -/
theorem Pr_capped (adversary : Adversary) (E : GOutcome → Prop)
    (hE : ∀ z, E z → z.value.2.publicInput.length = 32) :
    Rpm.Pr (Rpm.run (experimentO deployment (preU deployment) adversary)) E ≤
      Rpm.Pr (Rpm.run (experimentO deployment (preC deployment) adversary)) E := by
  unfold experimentO
  rw [PcsUse.openingExperiment_eq, PcsUse.openingExperiment_eq]
  refine PcsUse.Pr_run_le_of_runFrom _ _ _ _ (PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun p E' ↦ ?_) [])
  by_cases h : p.1.2.publicInput.length = 32
  · unfold PcsUse.restOpen
    simp only [preC, h, ↓reduceIte]
    exact le_rfl
  · refine le_of_eq_of_le (Pr_runFrom_eq_zero_of_always (always_restOpen _ _ _ _ _ _) _ _
      fun z hz hEz ↦ h (hz.1 ▸ hE z hEz)) zero_le

end Pi1.Sound

end
