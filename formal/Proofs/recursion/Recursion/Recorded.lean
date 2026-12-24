-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Recursion.Couple
public import Pi1.Complete.NaturalC
public import Pi1.Hazard.Game
public import Pi1.Sound.Holds

/-!
# π1 accepted by its recorded graph

`Security.Pi1.RecordedKnowledgeSoundness`: π1 accepted by its recorded graph (`Spec.Pi1.record`, what π2's circuit
runs) is knowledge sound at `ksBound Q + hazardBound Q`. The recorded experiment, π1's knowledge-soundness experiment
and the merge hazard's game (`Pi1.Hazard.hazardExperiment`) share their first part, the setup and the adversary
(`pre`); with the permutation fixed (`Recursion.Couple`) each then computes a value: the graph's run, the verifier's
run and its prefix before its merges, each through a monad morphism (`runWith_natural`, `relsWith_natural`).
**`break_cases`**: where the graph accepts, the verifier accepts with the same claims, so the same openings, or the
stream is a merge hazard (`Pi1.Hazard.GraphOrHazard`).

* **`recordedKnowledgeSoundness_of`**: π1's knowledge soundness, `GraphOrHazard` and the hazard game's bound
  (`HazardBounded`) give `RecordedKnowledgeSoundness`;
* **`recordedKnowledgeSoundness`**: the same at π1's extractor, π1's knowledge soundness proved
  (`Pi1.Sound.knowledgeSoundness_holds`);
* **`pi1Accepts_eq`**: the recursion's π1 check is `recordedAcceptsWith` at Keccak-f[1600].
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Recursion.Recorded

open OracleComp Spec LeanVM.Parameters LeanVM.Semantics Recursion.Couple Pi1.Complete Pi1.Sound.Code Pi1.Flock

/-! ## The graph and the prefix through a monad morphism -/

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)

include hpure hbind

theorem foldlM_natural {α β : Type} (f : β → α → m β) (g : β → α → n β) (h : ∀ b a, φ (f b a) = g b a) :
    ∀ (l : List α) (b : β), φ (l.foldlM f b) = l.foldlM g b
  | [], b => hpure b
  | a :: l, b => by
    rw [List.foldlM_cons, List.foldlM_cons, hbind, h]
    exact bind_congr fun b' ↦ foldlM_natural f g h l b'

theorem evalWith_natural (g : Spec.Pi1.Graph) (iv publicInput stream : Bytes) (values : Array Spec.Pi1.Value)
    (node : Spec.Pi1.Node) :
    φ (node.evalWith π g iv publicInput stream values) =
      node.evalWith (fun x ↦ φ (π x)) g iv publicInput stream values := by
  cases node <;> simp only [Spec.Pi1.Node.evalWith, hpure, hbind, keccak256RateWith_natural φ hpure hbind]

/-- **The recorded graph's run through a monad morphism.** -/
theorem runWith_natural (g : Spec.Pi1.Graph) (iv publicInput stream : Bytes) :
    φ (g.runWith π iv publicInput stream) = g.runWith (fun x ↦ φ (π x)) iv publicInput stream := by
  unfold Spec.Pi1.Graph.runWith
  dsimp only
  split_ifs
  · exact hpure _
  · rw [hbind]
    have h := foldlM_natural φ hpure hbind
      (fun (values : Array Spec.Pi1.Value) (node : Spec.Pi1.Node) ↦ do
        pure (values.push (← node.evalWith π g iv publicInput stream values)))
      (fun values node ↦ do pure (values.push (← node.evalWith (fun x ↦ φ (π x)) g iv publicInput stream values)))
      (fun values node ↦ by
        rw [hbind, evalWith_natural φ hpure hbind]
        exact bind_congr fun _ ↦ hpure _)
      g.nodes.toList #[]
    rw [Array.foldlM_toList, Array.foldlM_toList] at h
    rw [h]
    exact bind_congr fun _ ↦ by split_ifs <;> exact hpure _

set_option maxHeartbeats 4000000 in
/-- **The verifier's prefix before its merges through a monad morphism.** -/
theorem reduceRels_natC (shape : Spec.Pi1.Shape) (pw : List E) :
    NatC (n := n) @φ π (Pi1.Hazard.reduceRels (S := E) (M := Spec.Pi1.ChannelM m) shape pw)
      (Pi1.Hazard.reduceRels (S := E) (M := Spec.Pi1.ChannelM n) shape pw) := by
  unfold Pi1.Hazard.reduceRels
  simp only [bits_eq, mul_eq, add_eq, one_eq, zero_eq, const_eq, mapM_pure_fun, squares_eq, eqKernel_eq, digits_eq,
    activeVanishingFromBits_eq, tablePart_eq _ _ _ (length_weights _), constraintRelation_eq, quotientTerms_eq,
    target_eq, verifyWalked_eq, equalRelation_eq, ite_pure, bind_assoc, map_bind, bind_map_left]
  repeat' (first
    | with_reducible refine natC_bind @φ hpure hbind π ?_ fun _ ↦ ?_
    | with_reducible exact natC_pure @φ hpure hbind π _
    | with_reducible refine natC_map @φ hpure hbind π _ ?_
    | with_reducible refine natC_mapM @φ hpure hbind π _ _ (fun _ ↦ ?_) _
    | with_reducible refine natC_foldlM @φ hpure hbind π _ _ (fun _ _ ↦ ?_) _ _
    | with_reducible refine natC_filterMapM @φ hpure hbind π _ _ (fun _ ↦ ?_) _
    | with_reducible exact natC_const @φ hpure hbind π _
    | with_reducible exact natC_add @φ hpure hbind π _ _
    | with_reducible exact natC_one @φ hpure hbind π
    | with_reducible exact natC_zero @φ hpure hbind π
    | with_reducible exact natC_mul @φ hpure hbind π _ _
    | with_reducible exact natC_bits @φ hpure hbind π _ _ _
    | with_reducible exact natC_ringWeight @φ hpure hbind π _ _ _
    | with_reducible exact natC_tablePart @φ hpure hbind π _ _ _ _ _
    | with_reducible exact natC_nextScalar @φ hpure hbind π
    | with_reducible exact natC_nextRoot @φ hpure hbind π
    | with_reducible exact natC_nextInteger @φ hpure hbind π _
    | with_reducible exact natC_nextScalars @φ hpure hbind π _
    | with_reducible exact natC_requireZero @φ hpure hbind π _
    | with_reducible exact natC_sample @φ hpure hbind π
    | with_reducible exact natC_sampleNarrow @φ hpure hbind π
    | with_reducible exact natC_sampleWide @φ hpure hbind π _
    | with_reducible exact natC_sumcheckRound @φ hpure hbind π _ _
    | with_reducible exact natC_batchRoundsRead @φ hpure hbind π _
    | with_reducible exact natC_reject @φ hpure hbind π _
    | with_reducible exact natC_throw @φ hpure hbind π _
    | with_reducible exact natC_get @φ hpure hbind π
    | split
    | simp only [])

/-- **The verifier's prefix on a stream through a monad morphism.** -/
theorem relsWith_natural (shape : Spec.Pi1.Shape) (iv publicInput stream : Bytes) :
    φ (Pi1.Hazard.relsWith π shape iv publicInput stream) =
      Pi1.Hazard.relsWith (fun x ↦ φ (π x)) shape iv publicInput stream := by
  unfold Pi1.Hazard.relsWith
  rw [hbind, initWith_natural φ hpure hbind]
  exact bind_congr fun c ↦ reduceRels_natC φ hpure hbind π shape _ c

end Natural

/-! ## The checks at a fixed permutation -/

section At

variable (σ : Equiv.Perm KeccakState)

/-- `Id` into coins. -/
theorem idHom_bind {α β : Type} (x : Id α) (f : α → Id β) :
    (pure (Id.run (x >>= f)) : ProbComp β) = pure (Id.run x) >>= fun a ↦ pure (Id.run (f a)) := by
  simp

/-- The contract's IV at `σ`. -/
def ivAt (deployment : Security.Pi1.Deployment) (setup : LeanPcs.Commitment) : Bytes :=
  Id.run (Spec.Pi1.contractIvWith (idPerm σ) deployment.shape deployment.programIv setup)

theorem atPerm_contractIvWith (deployment : Security.Pi1.Deployment) (setup : LeanPcs.Commitment) :
    atPerm σ (Spec.Pi1.contractIvWith Rpm.queryPermutation deployment.shape deployment.programIv setup) =
      pure (ivAt σ deployment setup) := by
  rw [contractIvWith_natural (atPerm σ) (atPerm_pure σ) (atPerm_bind σ)]
  simp only [atPerm_queryPermutation]
  exact (contractIvWith_natural (m := Id) (n := ProbComp) (fun x ↦ pure (Id.run x)) (fun _ ↦ rfl) idHom_bind
    (idPerm σ) _ _ _).symm

theorem atPerm_runWith (g : Spec.Pi1.Graph) (iv publicInput stream : Bytes) :
    atPerm σ (g.runWith Rpm.queryPermutation iv publicInput stream) =
      pure (Id.run (g.runWith (idPerm σ) iv publicInput stream)) := by
  rw [runWith_natural (atPerm σ) (atPerm_pure σ) (atPerm_bind σ)]
  simp only [atPerm_queryPermutation]
  exact (runWith_natural (m := Id) (n := ProbComp) (fun x ↦ pure (Id.run x)) (fun _ ↦ rfl) idHom_bind
    (idPerm σ) g iv publicInput stream).symm

theorem atPerm_pi1VerifyWith (shape : Spec.Pi1.Shape) (setup : LeanPcs.Commitment)
    (programIv publicInput stream : Bytes) :
    atPerm σ (Spec.Pi1.verifyWith Rpm.queryPermutation shape setup programIv publicInput stream) =
      pure (Id.run (Spec.Pi1.verifyWith (idPerm σ) shape setup programIv publicInput stream)) := by
  rw [verifyWith_natural (atPerm σ) (atPerm_pure σ) (atPerm_bind σ)]
  simp only [atPerm_queryPermutation]
  exact (verifyWith_natural (m := Id) (n := ProbComp) (fun x ↦ pure (Id.run x)) (fun _ ↦ rfl) idHom_bind
    (idPerm σ) shape setup programIv publicInput stream).symm

theorem atPerm_relsWith (shape : Spec.Pi1.Shape) (iv publicInput stream : Bytes) :
    atPerm σ (Pi1.Hazard.relsWith Rpm.queryPermutation shape iv publicInput stream) =
      pure (Id.run (Pi1.Hazard.relsWith (idPerm σ) shape iv publicInput stream)) := by
  rw [relsWith_natural (atPerm σ) (atPerm_pure σ) (atPerm_bind σ)]
  simp only [atPerm_queryPermutation]
  exact (relsWith_natural (m := Id) (n := ProbComp) (fun x ↦ pure (Id.run x)) (fun _ ↦ rfl) idHom_bind
    (idPerm σ) shape iv publicInput stream).symm

/-- The openings' check at `σ` on claims. -/
def checkAt (claims : List Bytes) (attempt : Security.Pi1.Attempt) : Bool :=
  attempt.openings.map Prod.fst == claims && claims.all Spec.Frame.wellFormed &&
    (attempt.openings.map (verifyAt σ)).all id

/-- The recorded graph's claims at `σ`. -/
def graphAt (deployment : Security.Pi1.Deployment) (setup : LeanPcs.Commitment) (attempt : Security.Pi1.Attempt) :
    Option (List Bytes) :=
  Id.run ((Spec.Pi1.record deployment.shape setup).runWith (idPerm σ) (ivAt σ deployment setup)
    attempt.publicInput attempt.stream)

/-- π1 accepted by its recorded graph at `σ`. -/
def recordedAt (deployment : Security.Pi1.Deployment) (setup : LeanPcs.Commitment) (attempt : Security.Pi1.Attempt) :
    Bool :=
  match graphAt σ deployment setup attempt with
  | none => false
  | some claims => checkAt σ claims attempt

/-- π1 accepted by its verifier at `σ`. -/
def verifierAt (deployment : Security.Pi1.Deployment) (setup : LeanPcs.Commitment) (attempt : Security.Pi1.Attempt) :
    Bool :=
  match Id.run (Spec.Pi1.verifyWith (idPerm σ) deployment.shape setup deployment.programIv attempt.publicInput
      attempt.stream) with
  | none => false
  | some claims => checkAt σ claims attempt

theorem atPerm_recordedAcceptsWith (deployment : Security.Pi1.Deployment) (setup : LeanPcs.Commitment)
    (attempt : Security.Pi1.Attempt) :
    atPerm σ (Security.Pi1.recordedAcceptsWith Rpm.queryPermutation deployment setup attempt) =
      pure (recordedAt σ deployment setup attempt) := by
  unfold Security.Pi1.recordedAcceptsWith recordedAt graphAt
  rw [atPerm_bind, atPerm_contractIvWith, pure_bind, atPerm_bind, atPerm_runWith, pure_bind]
  cases Id.run ((Spec.Pi1.record deployment.shape setup).runWith (idPerm σ) (ivAt σ deployment setup)
    attempt.publicInput attempt.stream) with
  | none => exact atPerm_pure σ _
  | some claims =>
    rw [atPerm_bind, atPerm_verdicts, pure_bind, atPerm_pure]
    rfl

theorem atPerm_acceptsWith (deployment : Security.Pi1.Deployment) (setup : LeanPcs.Commitment)
    (attempt : Security.Pi1.Attempt) :
    atPerm σ (Security.Pi1.acceptsWith Rpm.queryPermutation deployment setup attempt) =
      pure (verifierAt σ deployment setup attempt) := by
  unfold Security.Pi1.acceptsWith verifierAt
  rw [atPerm_bind, atPerm_pi1VerifyWith, pure_bind]
  cases Id.run (Spec.Pi1.verifyWith (idPerm σ) deployment.shape setup deployment.programIv attempt.publicInput
    attempt.stream) with
  | none => exact atPerm_pure σ _
  | some claims =>
    rw [atPerm_bind, atPerm_verdicts, pure_bind, atPerm_pure]
    rfl

end At

/-! ## The three games, their first part shared -/

section Games

variable (deployment : Security.Pi1.Deployment) (adversary : Security.Pi1.Adversary)

/-- What the first part leaves: the setup's calls, and the setup commitment, the attempt and the adversary's calls. -/
abbrev Pre : Type := Rpm.Log × Option (LeanPcs.Commitment × Security.Pi1.Attempt × Rpm.Log)

/-- **The first part**: the setup, then the adversary given its commitment, its calls recorded. -/
def pre : Rpm.Comp Pre := do
  let (commitment, setupLog) ← Security.Pi1.setup deployment
  match commitment with
  | none => pure (setupLog, none)
  | some commitment =>
    (fun p ↦ (setupLog, some (commitment, p.1, p.2))) <$> Security.Frame.recorded (adversary commitment)

/-- The recorded check after the first part. -/
def recordedSuffix : Pre → Rpm.Comp Security.Pi1.Outcome
  | (setupLog, none) => pure ⟨default, setupLog, false⟩
  | (setupLog, some (setup, attempt, log)) =>
    (fun accepted ↦ ⟨attempt, setupLog ++ log, accepted⟩) <$>
      Security.Pi1.recordedAcceptsWith Rpm.queryPermutation deployment setup attempt

/-- The verifier's check after the first part. -/
def verifierSuffix : Pre → Rpm.Comp Security.Pi1.Outcome
  | (setupLog, none) => pure ⟨default, setupLog, false⟩
  | (setupLog, some (setup, attempt, log)) =>
    (fun accepted ↦ ⟨attempt, setupLog ++ log, accepted⟩) <$>
      Security.Pi1.acceptsWith Rpm.queryPermutation deployment setup attempt

/-- The verifier's prefix after the first part. -/
def hazardSuffix : Pre → Rpm.Comp (Option (Except Spec.Pi1.Error (Pi1.Hazard.RelsOut E) × Spec.Pi1.KeccakChannel))
  | (_, none) => pure none
  | (_, some (setup, attempt, _)) =>
    if attempt.publicInput.length = 32 then do
      let iv ← Spec.Pi1.contractIvWith Rpm.queryPermutation deployment.shape deployment.programIv setup
      some <$> Pi1.Hazard.relsWith Rpm.queryPermutation deployment.shape iv attempt.publicInput attempt.stream
    else pure none

theorem recordedExperiment_eq :
    Security.Pi1.recordedExperiment deployment adversary = pre deployment adversary >>= recordedSuffix deployment := by
  unfold Security.Pi1.recordedExperiment pre
  simp only [bind_assoc]
  refine bind_congr fun s ↦ ?_
  obtain ⟨_ | setup, setupLog⟩ := s
  · dsimp only
    rw [pure_bind]
    rfl
  · dsimp only
    rw [bind_map_left]
    refine bind_congr fun p ↦ ?_
    obtain ⟨attempt, log⟩ := p
    simp only [recordedSuffix, map_eq_bind_pure_comp]
    rfl

theorem knowledgeSoundnessExperiment_eq :
    Security.Pi1.knowledgeSoundnessExperiment deployment adversary =
      pre deployment adversary >>= verifierSuffix deployment := by
  unfold Security.Pi1.knowledgeSoundnessExperiment pre
  simp only [bind_assoc]
  refine bind_congr fun s ↦ ?_
  obtain ⟨_ | setup, setupLog⟩ := s
  · dsimp only
    rw [pure_bind]
    rfl
  · dsimp only
    rw [bind_map_left]
    refine bind_congr fun p ↦ ?_
    obtain ⟨attempt, log⟩ := p
    simp only [verifierSuffix, map_eq_bind_pure_comp]
    rfl

theorem hazardExperiment_eq :
    Pi1.Hazard.hazardExperiment deployment adversary = pre deployment adversary >>= hazardSuffix deployment := by
  unfold Pi1.Hazard.hazardExperiment pre
  simp only [bind_assoc]
  refine bind_congr fun s ↦ ?_
  obtain ⟨_ | setup, setupLog⟩ := s
  · dsimp only
    rw [pure_bind]
    rfl
  · dsimp only
    rw [bind_map_left]
    refine bind_congr fun p ↦ ?_
    obtain ⟨attempt, log⟩ := p
    rfl

variable (σ : Equiv.Perm KeccakState)

/-- The recorded experiment's outcome at `σ`. -/
def recordedOutcomeAt : Pre → Security.Pi1.Outcome
  | (setupLog, none) => ⟨default, setupLog, false⟩
  | (setupLog, some (setup, attempt, log)) => ⟨attempt, setupLog ++ log, recordedAt σ deployment setup attempt⟩

/-- π1's experiment's outcome at `σ`. -/
def verifierOutcomeAt : Pre → Security.Pi1.Outcome
  | (setupLog, none) => ⟨default, setupLog, false⟩
  | (setupLog, some (setup, attempt, log)) => ⟨attempt, setupLog ++ log, verifierAt σ deployment setup attempt⟩

/-- The hazard game's outcome at `σ`. -/
def hazardOutcomeAt : Pre → Option (Except Spec.Pi1.Error (Pi1.Hazard.RelsOut E) × Spec.Pi1.KeccakChannel)
  | (_, none) => none
  | (_, some (setup, attempt, _)) =>
    if attempt.publicInput.length = 32 then
      some (Id.run (Pi1.Hazard.relsWith (idPerm σ) deployment.shape (ivAt σ deployment setup) attempt.publicInput
        attempt.stream))
    else none

theorem atPerm_recordedSuffix (x : Pre) :
    atPerm σ (recordedSuffix deployment x) = pure (recordedOutcomeAt deployment σ x) := by
  rcases x with ⟨setupLog, _ | ⟨setup, attempt, log⟩⟩
  · exact atPerm_pure σ _
  · rw [recordedSuffix, atPerm_map, atPerm_recordedAcceptsWith, map_pure]
    rfl

theorem atPerm_verifierSuffix (x : Pre) :
    atPerm σ (verifierSuffix deployment x) = pure (verifierOutcomeAt deployment σ x) := by
  rcases x with ⟨setupLog, _ | ⟨setup, attempt, log⟩⟩
  · exact atPerm_pure σ _
  · rw [verifierSuffix, atPerm_map, atPerm_acceptsWith, map_pure]
    rfl

theorem atPerm_hazardSuffix (x : Pre) :
    atPerm σ (hazardSuffix deployment x) = pure (hazardOutcomeAt deployment σ x) := by
  rcases x with ⟨setupLog, _ | ⟨setup, attempt, log⟩⟩
  · exact atPerm_pure σ _
  · rw [hazardSuffix, hazardOutcomeAt]
    split_ifs
    · rw [atPerm_bind, atPerm_contractIvWith, pure_bind, atPerm_map, atPerm_relsWith, map_pure]
    · exact atPerm_pure σ _

/-- **A recorded break at a fixed permutation is a verifier break or a merge hazard**: where the graph accepts, the
verifier returns the same claims (so the same openings are accepted), or the stream is a merge hazard. -/
theorem break_cases (hg : Pi1.Hazard.GraphOrHazard) (hs : deployment.shape ∈ Security.Pi1.shapes)
    (extractor : Security.Pi1.Extractor) (x : Pre)
    (hb : Security.Pi1.BreaksKnowledgeSoundness extractor deployment (recordedOutcomeAt deployment σ x)) :
    Security.Pi1.BreaksKnowledgeSoundness extractor deployment (verifierOutcomeAt deployment σ x) ∨
      Pi1.Hazard.HitsHazard deployment (hazardOutcomeAt deployment σ x) := by
  obtain ⟨hacc, hlen, hkv⟩ := hb
  rcases x with ⟨setupLog, _ | ⟨setup, attempt, log⟩⟩
  · simp [recordedOutcomeAt] at hacc
  change recordedAt σ deployment setup attempt = true at hacc
  unfold recordedAt at hacc
  rcases hgr : graphAt σ deployment setup attempt with _ | claims
  · rw [hgr] at hacc
    exact absurd hacc Bool.false_ne_true
  rw [hgr] at hacc
  rcases hg (idPerm σ) deployment.shape hs setup (ivAt σ deployment setup) attempt.publicInput attempt.stream claims
    hgr with hv | ⟨out, hout, hzb⟩
  · refine Or.inl ⟨?_, hlen, hkv⟩
    change verifierAt σ deployment setup attempt = true
    have hver : Id.run (Spec.Pi1.verifyWith (idPerm σ) deployment.shape setup deployment.programIv
        attempt.publicInput attempt.stream) = some claims := hv
    unfold verifierAt
    rw [hver]
    exact hacc
  · refine Or.inr ⟨_, out, ?_, hout, hzb⟩
    change (if attempt.publicInput.length = 32 then _ else none) = _
    rw [if_pos (show attempt.publicInput.length = 32 from hlen)]

end Games

/-! ## Knowledge soundness by the recorded graph -/

/-- **The merge hazard's game bounded** (`Pi1.Hazard.Pr_hazard_le`'s statement): at the reference shapes and every
program, an adversary of at most `Q` calls hits the merge hazard with probability at most `hazardBound Q`. -/
def HazardBounded : Prop :=
  ∀ deployment : Security.Pi1.Deployment, deployment.shape ∈ Security.Pi1.shapes →
  ∀ (adversary : Security.Pi1.Adversary) (Q : Nat),
    (∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) →
    Rpm.Pr (Rpm.run (Pi1.Hazard.hazardExperiment deployment adversary)) (Pi1.Hazard.HitsHazard deployment) ≤
      Security.Pi1.hazardBound Q

/-- **π1 accepted by its recorded graph is knowledge sound** for an extractor that is knowledge sound for π1's
verifier, given that the graph is the verifier off the merge hazard and the hazard game's bound. -/
theorem recordedKnowledgeSoundness_of (hg : Pi1.Hazard.GraphOrHazard) (hh : HazardBounded)
    {extractor : Security.Pi1.Extractor} (hks : Security.Pi1.KnowledgeSoundness extractor) :
    Security.Pi1.RecordedKnowledgeSoundness extractor := by
  intro deployment hs hv adversary Q hQ
  refine (Pr_le_add2 _ _ _ _ _ _ fun σ ↦ ?_).trans
    (add_le_add (hks deployment hs hv adversary Q hQ) (hh deployment hs adversary Q hQ))
  rw [recordedExperiment_eq, knowledgeSoundnessExperiment_eq, hazardExperiment_eq,
    Pr_atPerm_bind σ _ _ _ (atPerm_recordedSuffix deployment σ),
    Pr_atPerm_bind σ _ _ _ (atPerm_verifierSuffix deployment σ),
    Pr_atPerm_bind σ _ _ _ (atPerm_hazardSuffix deployment σ)]
  exact (prEvent_mono _ _ _ fun x hb ↦ break_cases deployment σ hg hs extractor x hb).trans (prEvent_or_le _ _ _)

/-- **π1-rec4 accepted by its recorded graph is knowledge sound** for π1's extractor, given that the graph is the
verifier off the merge hazard (`Pi1.Hazard.GraphOrHazard`) and the hazard game's bound (`HazardBounded`). -/
theorem recordedKnowledgeSoundness (hg : Pi1.Hazard.GraphOrHazard) (hh : HazardBounded) :
    Security.Pi1.RecordedKnowledgeSoundness (Pi1.Sound.extractor LeanPcs.pcsExtractor Pi1.Sound.decode) :=
  recordedKnowledgeSoundness_of hg hh Pi1.Sound.knowledgeSoundness_holds

/-! ## The recursion's π1 check -/

/-- **The recursion's π1 check is `recordedAcceptsWith` at Keccak-f[1600].** -/
theorem pi1Accepts_eq (deployment : Security.Pi1.Deployment) (setup : LeanPcs.Commitment)
    (attempt : Security.Pi1.Attempt) :
    Security.Recursion.pi1Accepts deployment setup attempt =
      Security.Pi1.recordedAcceptsWith Spec.Frame.keccakPermutation deployment setup attempt := by
  have hφ : ∀ {α β : Type} (x : Id α) (f : α → Id β),
      (pure (Id.run (x >>= f)) : Rpm.Comp β) = pure (Id.run x) >>= fun a ↦ pure (Id.run (f a)) := by
    intro α β x f
    rw [pure_bind]
    rfl
  have hiv : (pure (Spec.Pi1.contractIv deployment.shape deployment.programIv setup) : Rpm.Comp Bytes) =
      Spec.Pi1.contractIvWith Spec.Frame.keccakPermutation deployment.shape deployment.programIv setup :=
    contractIvWith_natural (m := Id) (n := Rpm.Comp) (fun x ↦ pure (Id.run x)) (fun _ ↦ rfl) hφ keccakPerm _ _ _
  have hrun : ∀ iv, (pure ((Spec.Pi1.record deployment.shape setup).run iv attempt.publicInput attempt.stream) :
      Rpm.Comp (Option (List Bytes))) =
      (Spec.Pi1.record deployment.shape setup).runWith Spec.Frame.keccakPermutation iv attempt.publicInput
        attempt.stream :=
    fun iv ↦ runWith_natural (m := Id) (n := Rpm.Comp) (fun x ↦ pure (Id.run x)) (fun _ ↦ rfl) hφ keccakPerm _ _ _ _
  unfold Security.Recursion.pi1Accepts Security.Pi1.recordedAcceptsWith
  rw [← hiv, pure_bind, ← hrun, pure_bind]

end Recursion.Recorded

end

/-- info: 'Recursion.Recorded.runWith_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.Recorded.runWith_natural

/-- info: 'Recursion.Recorded.relsWith_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.Recorded.relsWith_natural

/-- info: 'Recursion.Recorded.break_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.Recorded.break_cases

/-- info: 'Recursion.Recorded.recordedKnowledgeSoundness_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.Recorded.recordedKnowledgeSoundness_of

/-- info: 'Recursion.Recorded.recordedKnowledgeSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.Recorded.recordedKnowledgeSoundness

/-- info: 'Recursion.Recorded.pi1Accepts_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.Recorded.pi1Accepts_eq
