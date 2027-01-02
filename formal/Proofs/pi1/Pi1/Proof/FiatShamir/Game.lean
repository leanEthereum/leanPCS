-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from `Pi1/Sound/Game.lean` and
-- `Pi1/Sound/Pcs.lean` of `formal/Proofs/pi1` at `9c933c59a`.
module

public import Security.Pi1
public import PcsUse.Multi
public import PcsUse.Cost
public import PcsUse.Chain
public import PcsUse.Games
public import PcsUse.Complete

/-!
# π1's game with openings

`soundGame` is the setup and the adversary, recorded, then π1's verifier (`preU`), and the openings verified in order
when the verifier returns their claims (`experiment_eq`, `PcsUse.openingExperiment` read by `toOutcome`).

A break is one of three events. `OpeningsBroken` is an accepted attempt with an opening whose claim does not hold of
the words that the extractor reads (`Pr_openingsBroken_le`). `SetupNotExtracted` is a setup whose words the extractor
does not read (`Pr_setupNotExtracted_le`). `RoundsBreak` is an accepted attempt with its claims and setup extracted,
whose extracted proof fails.
-/

@[expose] public section

open Security

namespace Pi1.Proof.FiatShamir

open Spec Security.Pi1 LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Security.Frame (recorded)
open PcsUse (Always)

export PcsUse (always_true)
export PcsUse.Chain (cost_bind cost_pure cost_map cost_mono)

/-! ## The game -/

variable (m : Protocol)

/-- The setup, its calls not recorded. -/
def setupC : Rpm.Comp (Option Root) :=
  (·.map (·.commitment)) <$> Spec.LeanPcs.Prover.commit Rpm.queryPermutation m.fixedShape m.fixedWords

/-- The attempt of an adversary without a setup. -/
def noAttempt : Attempt := ⟨⟨[], Vector.replicate 3 ([], [])⟩, Vector.replicate 32 0⟩

/-- The adversary, given the setup's commitment (none: no attempt). -/
def adv (a : Root → Rpm.Comp Attempt) : Option Root → Rpm.Comp Attempt
  | some setup => a setup
  | none => pure noAttempt

/-- **The setup, then the adversary.** -/
def game (a : Root → Rpm.Comp Attempt) : Rpm.Comp (Option Root × Attempt) :=
  setupC m >>= fun c ↦ (fun x ↦ (c, x)) <$> adv a c

/-- **π1's verifier** at the setup's commitment (none: nothing). -/
def preU (x : Option Root × Attempt) : Rpm.Comp (Option (Vector Bytes 3)) :=
  match x.1 with
  | some root => m.claimsWith .verifier Rpm.queryPermutation root x.2.input x.2.stream
  | none => pure none

/-- The openings are verified when the verifier returns claims, the openings are of exactly those, each
well-formed. -/
def gate (x : Option Root × Attempt) : Option (Vector Bytes 3) → Bool
  | none => false
  | some claims => x.2.openings.toList.map Prod.fst == claims.toList && claims.toList.all Spec.Frame.wellFormed

/-- The attempt's openings. -/
def openingsOf (x : Option Root × Attempt) : List (Bytes × Bytes) := x.2.openings.toList

/-- Nothing after the openings. -/
def post (_ : Option Root × Attempt) (_ : Option (Vector Bytes 3)) (_ : List Bool) : Rpm.Comp Unit :=
  pure ()

/-- The verdict of `checked`: the gate open and each opening accepted. -/
def verdict (x : Option Root × Attempt) (b : Option (Vector Bytes 3)) (verdicts : List Bool) : Bool :=
  gate x b && verdicts.all id

/-- The game's outcome. -/
abbrev GOutcome : Type := PcsUse.OpeningOutcome (Option Root × Attempt) (Option (Vector Bytes 3)) Unit

/-- `soundGame`'s outcome of the game's: the input and the extracted proof of an accepted attempt. -/
def toOutcome (extract : Extractor) (z : GOutcome) : Option (Input × Option Bytes) :=
  match z.value.1 with
  | some root =>
    if verdict z.value z.checked z.verdicts then
      some (z.value.2.input, extract root z.value.2.input z.value.2.stream z.log)
    else none
  | none => none

/-- **The game with openings.** -/
def experimentO (a : Root → Rpm.Comp Attempt) : Rpm.Comp GOutcome :=
  PcsUse.openingExperiment (game m a) (preU m) gate openingsOf post

/-- **`soundGame` is the game with openings.** -/
theorem experiment_eq (extract : Extractor) (a : Root → Rpm.Comp Attempt) :
    soundGame m .verifier extract a = toOutcome extract <$> experimentO m a := by
  unfold soundGame experimentO PcsUse.openingExperiment game Protocol.setup Frame.honestCommitment
  rw [PcsUse.recorded_bind]
  simp only [map_bind, bind_assoc]
  show recorded (setupC m) >>= _ = recorded (setupC m) >>= _
  refine bind_congr fun p ↦ ?_
  obtain ⟨setup, setupLog⟩ := p
  rcases setup with _ | setup
  · simp only [adv, map_pure, PcsUse.recorded_pure, pure_bind, preU, gate, Bool.false_eq_true, ↓reduceIte, post,
      toOutcome]
  · simp only [adv, PcsUse.recorded_map, bind_map_left]
    refine bind_congr fun q ↦ ?_
    obtain ⟨attempt, log⟩ := q
    simp only [preU, checked, bind_assoc]
    refine bind_congr fun b ↦ ?_
    rcases b with _ | claims
    · simp only [pure_bind, gate, Bool.false_eq_true, ↓reduceIte, post, map_pure, toOutcome, verdict,
        Bool.false_and]
    · by_cases hg : gate (some setup, attempt) (some claims) = true
      · have hc : (attempt.openings.toList.map Prod.fst != claims.toList ||
            !claims.toList.all Spec.Frame.wellFormed) = false := by
          simp only [gate, Bool.and_eq_true] at hg
          simp only [bne, hg.1, hg.2, Bool.not_true, Bool.or_false]
        simp only [hc, hg, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, post, map_pure, openingsOf]
        refine bind_congr fun vs ↦ ?_
        simp only [toOutcome, verdict, hg, Bool.true_and]
        split_ifs <;> rfl
      · have hgf : gate (some setup, attempt) (some claims) = false := by simpa using hg
        have hc : (attempt.openings.toList.map Prod.fst != claims.toList ||
            !claims.toList.all Spec.Frame.wellFormed) = true := by
          simp only [gate] at hgf
          simp only [bne, ← Bool.not_and, hgf, Bool.not_false]
        simp only [hc, hgf, Bool.false_eq_true, ↓reduceIte, pure_bind, post, map_pure, toOutcome, verdict,
          Bool.false_and]

/-- What follows the game keeps its value and log. -/
theorem always_restOpen {α β γ : Type} (pre : α → Rpm.Comp β) (gate : α → β → Bool)
    (openings : α → List (Bytes × Bytes)) (post : α → β → List Bool → Rpm.Comp γ) (a : α) (log : Rpm.Log) :
    Always (PcsUse.restOpen pre gate openings post a log) fun z ↦ z.value = a ∧ z.log = log := by
  unfold PcsUse.restOpen
  exact PcsUse.always_bind (always_true _) fun _ _ ↦ PcsUse.always_bind (always_true _) fun _ _ ↦
    PcsUse.always_bind (always_true _) fun _ _ ↦ ⟨rfl, rfl⟩

/-! ## The events -/

/-- **An accepted attempt with one of its three openings' claims not extracted.** -/
def OpeningsBroken (z : GOutcome) : Prop :=
  verdict z.value z.checked z.verdicts = true ∧
    ∃ i < 3, ∃ op, (openingsOf z.value)[i]? = some op ∧ ¬ PcsUse.ClaimExtracted LeanPcs.pcsExtractor z.log op.1

/-- **The setup's words not extracted** under its commitment. -/
def SetupNotExtracted (z : GOutcome) : Prop :=
  ∃ setup, z.value.1 = some setup ∧ LeanPcs.pcsExtractor m.fixedShape setup z.log ≠ some m.fixedWords

/-- **The rounds' break**: an accepted attempt, its openings' claims and the setup's words extracted, whose extracted
proof fails. -/
def RoundsBreak (extract : Extractor) (z : GOutcome) : Prop :=
  verdict z.value z.checked z.verdicts = true ∧ ¬ OpeningsBroken z ∧ ¬ SetupNotExtracted m z ∧
    ∃ root, z.value.1 = some root ∧
      ¬ Extracts m z.value.2.input (extract root z.value.2.input z.value.2.stream z.log)

/-! ## The openings -/

/-- **π1's verifier makes at most `Qv` calls.** -/
def VerifierCost (m : Protocol) (Qv : ℕ) : Prop :=
  ∀ root i stream, (m.claimsWith .verifier Rpm.queryPermutation root i stream).QueryCostAtMost
    Rpm.permutationCallCost Qv

theorem setupC_cost : (setupC m).QueryCostAtMost Rpm.permutationCallCost (2 ^ 40) :=
  cost_map _ (PcsUse.commit_cost _ _)

theorem adv_cost {a : Root → Rpm.Comp Attempt} {Q : ℕ} (h : Budget a Q) :
    ∀ c, (adv a c).QueryCostAtMost Rpm.permutationCallCost Q
  | some setup => h setup
  | none => trivial

/-- The game makes at most `2^40 + Q` permutation calls. -/
theorem game_cost {a : Root → Rpm.Comp Attempt} {Q : ℕ} (h : Budget a Q) :
    (game m a).QueryCostAtMost Rpm.permutationCallCost (2 ^ 40 + Q) :=
  cost_bind (setupC_cost m) fun c ↦ cost_map _ (adv_cost h c)

/-- `preU` makes at most `Qv` calls, the verifier's bound. -/
theorem preU_cost {Qv : ℕ} (hv : VerifierCost m Qv) (x : Option Root × Attempt) :
    (preU m x).QueryCostAtMost Rpm.permutationCallCost Qv := by
  unfold preU
  rcases x with ⟨_ | root, attempt⟩
  · exact trivial
  · exact hv _ _ _

/-- An all-true list's entries are true. -/
theorem getElem?_of_all {xs : List Bool} (h : xs.all id = true) {i : ℕ} (hi : i < xs.length) :
    xs[i]? = some true := by
  rw [List.getElem?_eq_getElem hi]
  have := List.all_eq_true.mp h _ (List.getElem_mem hi)
  simpa using this

/-- With its verdicts fixed to the openings' number, an accepted attempt's broken opening is broken at its index. -/
theorem brokenAt_of_openingsBroken {z : GOutcome} (h : OpeningsBroken (PcsUse.fixVerdicts gate openingsOf z)) :
    ∃ i < 3, PcsUse.BrokenAt openingsOf LeanPcs.pcsExtractor i (PcsUse.fixVerdicts gate openingsOf z) := by
  obtain ⟨hv, i, hi, op, hop, hno⟩ := h
  refine ⟨i, hi, op, ?_, hop, hno⟩
  obtain ⟨x, log, b, verdicts, rest⟩ := z
  have hlt : i < (openingsOf x).length := (List.getElem?_eq_some_iff.mp hop).1
  simp only [PcsUse.fixVerdicts, verdict, Bool.and_eq_true] at hv ⊢
  obtain ⟨hg, hall⟩ := hv
  simp only [hg, ↓reduceIte] at hall ⊢
  exact getElem?_of_all hall (by rw [PcsUse.length_fixLen]; exact hlt)

/-- **The openings' bound.** -/
theorem Pr_openingsBroken_le {Qv : ℕ} (hv : VerifierCost m Qv) (a : Root → Rpm.Comp Attempt) {Q : ℕ}
    (h : Budget a Q) :
    Rpm.Pr (Rpm.run (experimentO m a)) OpeningsBroken ≤
      3 * Security.LeanPcs.extractionBound (2 ^ 40 + Q + (Qv + 3 * LeanPcs.verifierCallBound)) := by
  have e := PcsUse.openingExperiment_fixVerdicts (game m a) (preU m) gate openingsOf post
  unfold experimentO
  calc _ = Rpm.Pr (Rpm.run (PcsUse.openingExperiment (game m a) (preU m) gate openingsOf post))
          (fun z ↦ OpeningsBroken (PcsUse.fixVerdicts gate openingsOf z)) := by
        conv_lhs => rw [e]
        rw [PcsUse.Pr_run_map]
    _ ≤ Rpm.Pr (Rpm.run (PcsUse.openingExperiment (game m a) (preU m) gate openingsOf post))
          (fun z ↦ ∃ i < 3, PcsUse.BrokenAt openingsOf LeanPcs.pcsExtractor i
            (PcsUse.fixVerdicts gate openingsOf z)) :=
        PcsUse.Pr_run_mono _ fun z hz ↦ brokenAt_of_openingsBroken hz
    _ = Rpm.Pr (Rpm.run (PcsUse.openingExperiment (game m a) (preU m) gate openingsOf post))
          (fun z ↦ ∃ i < 3, PcsUse.BrokenAt openingsOf LeanPcs.pcsExtractor i z) := by
        conv_rhs => rw [e]
        rw [PcsUse.Pr_run_map]
    _ ≤ _ := by
        exact_mod_cast PcsUse.openings_extracted_lt (game m a) (preU m) gate openingsOf post
          LeanPcs.pcsExtractor LeanPcs.extraction_holds 3 (game_cost m h) (preU_cost m hv)

/-! ## The setup -/

/-- The setup and the adversary as a game with an honest commitment. -/
def setupGame (a : Root → Rpm.Comp Attempt) : Rpm.Comp (Unit × Option Root × Attempt) :=
  PcsUse.honestCommitGame m.fixedShape (pure ()) (fun _ ↦ m.fixedWords) (fun _ c ↦ adv a c)

theorem game_eq_setupGame (a : Root → Rpm.Comp Attempt) :
    game m a = (fun t ↦ (t.2.1, t.2.2)) <$> setupGame m a := by
  unfold game setupGame PcsUse.honestCommitGame setupC
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

/-- **The setup's bound**, its commitment within `Cc` calls and its honest opening within `Co`. -/
theorem Pr_setupNotExtracted_le (a : Root → Rpm.Comp Attempt) {Q : ℕ} (h : Budget a Q) (hQ : Q < 2 ^ 250)
    (hs : Spec.LeanPcs.ValidSize m.fixedShape) {Cc Co : ℕ} (hc : LeanPcs.Zk.Masked.Calls.commitCost m.fixedShape ≤ Cc)
    (ho : LeanPcs.Zk.Masked.Calls.openCost LeanVM.Prover.grindTries m.fixedShape ≤ Co) :
    Rpm.Pr (Rpm.run (experimentO m a)) (SetupNotExtracted m) ≤
      Security.LeanPcs.completenessBound (0 + Q) + Security.LeanPcs.extractionBound (0 + (Cc + (Q + Co))) +
        (m.fixedShape : ℚ) / 2 ^ 192 := by
  unfold experimentO
  rw [PcsUse.openingExperiment_eq]
  refine (PcsUse.Pr_bind_le_prefix _ _ (fun p ↦ ∃ setup, p.1.1 = some setup ∧
    LeanPcs.pcsExtractor m.fixedShape setup p.2 ≠ some m.fixedWords) (SetupNotExtracted m)
    fun p hp ↦ (always_restOpen _ _ _ _ _ _).mono fun z hz hb ↦ ?_).trans ?_
  · obtain ⟨s, h1, h2⟩ := hb
    rw [hz.1] at h1
    rw [hz.2] at h2
    exact hp ⟨s, h1, h2⟩
  rw [game_eq_setupGame, PcsUse.recorded_map, PcsUse.Pr_run_map]
  exact PcsUse.honest_extracted_of m.fixedShape (pure ()) (fun _ ↦ m.fixedWords) (fun _ c ↦ adv a c) hs
    (Qpre := 0) trivial (fun _ c ↦ adv_cost h c)
    (fun _ ↦ PcsUse.queryCostAtMost_mono _ (PcsUse.commit_cost' _ _) hc)
    (fun c z ↦ PcsUse.queryCostAtMost_mono _ (PcsUse.prove_cost' hs c z) ho) (by omega)

end Pi1.Proof.FiatShamir

end
