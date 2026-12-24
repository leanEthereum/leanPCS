module

public import Recursion.Couple
public import Pi2.Sound.Trace
import PcsUse.Basic

/-!
# The recursion's reduction

The three games of `Security.Recursion.KnowledgeSoundnessReduction` (the knowledge-soundness experiment, traced; π1's
experiment with `pi1Adversary`; the collision experiment) share their first part: the setups, then the adversary, its
calls recorded (`pre`). Each then checks the frame: the traced check (`acceptsT`), π1's check by its recorded graph
(`pi1Accepts`), the collision adversary's `h40` inputs. With the permutation fixed (`Recursion.Couple`), each check is
a value of the first part's outcome (`acceptsAt`, `pi1At`, `collisionAt`), and **a break is one of three events of
these values** (`break_cases`): π2 fails (`Pi2.Sound.Pi2Fails`); the claims of the frame's statement and of the
contract's differ, an `h40` collision of the collision adversary's; or π1, given π2's extractor's stream and the
frame's first three openings, is accepted by its recorded graph with Keccak-f[1600] as its Fiat–Shamir and π1's
extractor finds no valid execution.

**`knowledgeSoundnessReduction_of`**: π2's soundness (`Pi2.Sound.Pi2Sound`) gives the reduction.
-/

@[expose] public section

namespace Recursion.Reduce

open OracleComp Spec LeanVM.Parameters LeanVM.Semantics
open Security.Recursion Pi2.Sound Recursion.Couple

variable (cells : StreamCells) (pcsExtractor : LeanPcs.CommitmentExtractor) (pi1Extractor : Security.Pi1.Extractor)
  (deployment : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (adversary : Adversary)

/-! ## The first part, shared -/

/-- What the first part leaves: the setups, the frame, the adversary's calls. -/
abbrev Pre : Type := Option (Setup × Security.Frame.Attempt × Rpm.Log)

/-- **The first part**: the setups, then the adversary given them, its calls recorded. -/
def pre : Rpm.Comp Pre := do
  match ← Security.Recursion.setup deployment program with
  | none => pure none
  | some st => (fun p ↦ some (st, p.1, p.2)) <$> Security.Frame.recorded (adversary st)

/-- The traced check after the first part. -/
def mainSuffix : Pre → Rpm.Comp TraceOutcome
  | none => pure ⟨none, default, [], none⟩
  | some (st, a, log) => (fun reads ↦ ⟨some st, a, st.log ++ log, reads⟩) <$> acceptsT deployment st a

/-- π1's attempt `pi1Adversary` makes. -/
def pi1Attempt (st : Setup) (a : Security.Frame.Attempt) (log : Rpm.Log) : Security.Pi1.Attempt :=
  ⟨publicInputOf a.data, pi2Extractor cells pcsExtractor deployment st a (st.log ++ log), a.openings.take 3⟩

/-- π1's check after the first part. -/
def pi1Suffix : Pre → Rpm.Comp Pi1Outcome
  | none => pure default
  | some (st, a, log) =>
    (fun acc ↦ ⟨some st, pi1Attempt cells pcsExtractor deployment st a log, st.log ++ log, acc⟩) <$>
      pi1Accepts (pi1Deployment deployment program) st.pi1 (pi1Attempt cells pcsExtractor deployment st a log)

/-- π1's claims by its recorded graph at Keccak-f[1600] on π2's extractor's stream. -/
def pi1ClaimsOf (st : Setup) (a : Security.Frame.Attempt) (log : Rpm.Log) : List Bytes :=
  ((Spec.Pi1.record deployment.pi1Shape st.pi1).run (Spec.Pi1.contractIv deployment.pi1Shape programIv st.pi1)
    (publicInputOf a.data) (pi2Extractor cells pcsExtractor deployment st a (st.log ++ log))).getD []

/-- The collision adversary after the first part. -/
def collisionSuffix : Pre → Rpm.Comp (List (Bytes × Bytes × Bytes))
  | none => pure []
  | some (st, a, log) =>
    match Spec.Frame.piopInput a.data with
    | none => pure []
    | some input =>
      (fun r ↦ match r with
        | some reduced => h40Inputs (instanceAt deployment st) reduced (a.openings.map Prod.fst)
            (pi1ClaimsOf cells pcsExtractor deployment st a log)
        | none => []) <$> reduceOf deployment st input

/-- The traced experiment is the shared first part, then the traced check. -/
theorem experimentT_eq :
    experimentT deployment program adversary = pre deployment program adversary >>= mainSuffix deployment := by
  unfold experimentT pre
  simp only [bind_assoc]
  refine bind_congr fun s ↦ ?_
  rcases s with _ | st
  · rw [pure_bind]; rfl
  · rw [bind_map_left]
    refine bind_congr fun p ↦ ?_
    obtain ⟨a, log⟩ := p
    simp only [mainSuffix, map_eq_bind_pure_comp]
    rfl

theorem recorded_pi1Adversary (st : Setup) :
    Security.Frame.recorded (pi1Adversary cells pcsExtractor deployment adversary st) =
      (fun p ↦ (pi1Attempt cells pcsExtractor deployment st p.1 p.2, p.2)) <$>
        Security.Frame.recorded (adversary st) := by
  have h : pi1Adversary cells pcsExtractor deployment adversary st =
      (fun p ↦ pi1Attempt cells pcsExtractor deployment st p.1 p.2) <$> Security.Frame.recorded (adversary st) := by
    unfold pi1Adversary
    rw [map_eq_bind_pure_comp]
    rfl
  rw [h, PcsUse.recorded_map, PcsUse.recorded_recorded, Functor.map_map]

/-- π1's experiment is the shared first part, then π1's check. -/
theorem pi1Experiment_eq :
    pi1KeccakExperiment deployment program (pi1Adversary cells pcsExtractor deployment adversary) =
      pre deployment program adversary >>= pi1Suffix cells pcsExtractor deployment program := by
  unfold pi1KeccakExperiment pre
  simp only [bind_assoc]
  refine bind_congr fun s ↦ ?_
  rcases s with _ | st
  · rw [pure_bind]; rfl
  · dsimp only
    rw [recorded_pi1Adversary, bind_map_left, bind_map_left]
    refine bind_congr fun p ↦ ?_
    obtain ⟨a, log⟩ := p
    simp only [pi1Suffix, map_eq_bind_pure_comp]
    rfl

/-- The collision experiment is the shared first part, then its check. -/
theorem collisionExperiment_eq :
    collisionExperiment deployment program (collisionAdversary cells pcsExtractor deployment adversary) =
      pre deployment program adversary >>= collisionSuffix cells pcsExtractor deployment := by
  unfold collisionExperiment pre
  simp only [bind_assoc]
  refine bind_congr fun s ↦ ?_
  rcases s with _ | st
  · rw [pure_bind]; rfl
  · rw [bind_map_left]
    unfold collisionAdversary
    refine bind_congr fun p ↦ ?_
    obtain ⟨a, log⟩ := p
    rcases h : Spec.Frame.piopInput a.data with _ | input
    · simp only [h, collisionSuffix]
    · simp only [h, collisionSuffix, map_eq_bind_pure_comp]
      rfl

/-! ## The checks at a fixed permutation -/

variable (σ : Equiv.Perm KeccakState)

/-- π2's verifier at `σ`. -/
def reduceAt (st : Setup) (input : Bytes) : Option Spec.Pi2.Reduced :=
  Id.run ((instanceAt deployment st).verifyWith (idPerm σ) (input.take Spec.Pi2.claimBytesLen)
    (input.drop Spec.Pi2.claimBytesLen))

theorem atPerm_reduceOf (st : Setup) (input : Bytes) :
    atPerm σ (reduceOf deployment st input) = pure (reduceAt deployment σ st input) :=
  atPerm_verifyWith σ _ _ _

/-- The traced check at `σ`. -/
def acceptsAt (st : Setup) (a : Security.Frame.Attempt) : Option Reads :=
  match Spec.Frame.piopInput a.data, Spec.Frame.statement a.data with
  | some input, some statement =>
    match reduceAt deployment σ st input with
    | none => some ⟨none, none⟩
    | some reduced =>
      if statementOf (instanceAt deployment st) reduced = statement then
        some ⟨some reduced, some (a.openings.map (verifyAt σ))⟩
      else some ⟨some reduced, none⟩
  | _, _ => none

theorem atPerm_acceptsT (st : Setup) (a : Security.Frame.Attempt) :
    atPerm σ (acceptsT deployment st a) = pure (acceptsAt deployment σ st a) := by
  unfold acceptsT acceptsAt
  rcases h1 : Spec.Frame.piopInput a.data with _ | input <;>
    rcases h2 : Spec.Frame.statement a.data with _ | statement <;> simp only
  · exact atPerm_pure σ _
  · exact atPerm_pure σ _
  · exact atPerm_pure σ _
  · rw [atPerm_bind, atPerm_reduceOf, pure_bind]
    rcases h3 : reduceAt deployment σ st input with _ | reduced
    · exact atPerm_pure σ _
    · simp only
      split_ifs
      · rw [atPerm_bind, atPerm_verdicts, pure_bind, atPerm_pure]
      · exact atPerm_pure σ _

/-- The traced check's outcome at `σ`. -/
def mainAt : Pre → TraceOutcome
  | none => ⟨none, default, [], none⟩
  | some (st, a, log) => ⟨some st, a, st.log ++ log, acceptsAt deployment σ st a⟩

/-- At a fixed `σ`, the traced check is the value `mainAt`. -/
theorem atPerm_mainSuffix (x : Pre) : atPerm σ (mainSuffix deployment x) = pure (mainAt deployment σ x) := by
  rcases x with _ | ⟨st, a, log⟩
  · exact atPerm_pure σ _
  · rw [mainSuffix, atPerm_map, atPerm_acceptsT, map_pure]
    rfl

/-- π1's check at `σ`. -/
def pi1AcceptsAt (st : Setup) (att : Security.Pi1.Attempt) : Bool :=
  match (Spec.Pi1.record deployment.pi1Shape st.pi1).run (Spec.Pi1.contractIv deployment.pi1Shape programIv st.pi1)
      att.publicInput att.stream with
  | none => false
  | some claims =>
    att.openings.map Prod.fst == claims && claims.all Spec.Frame.wellFormed && (att.openings.map (verifyAt σ)).all id

/-- π1's outcome at `σ`. -/
def pi1At : Pre → Pi1Outcome
  | none => default
  | some (st, a, log) =>
    ⟨some st, pi1Attempt cells pcsExtractor deployment st a log, st.log ++ log,
      pi1AcceptsAt deployment σ st (pi1Attempt cells pcsExtractor deployment st a log)⟩

/-- At a fixed `σ`, π1's check is the value `pi1At`. -/
theorem atPerm_pi1Suffix (x : Pre) :
    atPerm σ (pi1Suffix cells pcsExtractor deployment program x) = pure (pi1At cells pcsExtractor deployment σ x) := by
  rcases x with _ | ⟨st, a, log⟩
  · exact atPerm_pure σ _
  · rw [pi1Suffix, atPerm_map]
    unfold pi1Accepts
    simp only [pi1Deployment, Security.Pi1.Deployment.programIv]
    split
    · rw [atPerm_pure, map_pure]
      simp only [pi1At, pi1AcceptsAt, Security.Recursion.programIv, *]
    · rw [atPerm_bind, atPerm_verdicts, pure_bind, atPerm_pure, map_pure]
      simp only [pi1At, pi1AcceptsAt, Security.Recursion.programIv, *]

/-- The collision adversary's output at `σ`. -/
def collisionAt : Pre → List (Bytes × Bytes × Bytes)
  | none => []
  | some (st, a, log) =>
    match Spec.Frame.piopInput a.data with
    | none => []
    | some input =>
      match reduceAt deployment σ st input with
      | some reduced => h40Inputs (instanceAt deployment st) reduced (a.openings.map Prod.fst)
          (pi1ClaimsOf cells pcsExtractor deployment st a log)
      | none => []

/-- At a fixed `σ`, the collision check is the value `collisionAt`. -/
theorem atPerm_collisionSuffix (x : Pre) :
    atPerm σ (collisionSuffix cells pcsExtractor deployment x) =
      pure (collisionAt cells pcsExtractor deployment σ x) := by
  rcases x with _ | ⟨st, a, log⟩
  · exact atPerm_pure σ _
  · simp only [collisionSuffix, collisionAt]
    rcases h : Spec.Frame.piopInput a.data with _ | input
    · exact atPerm_pure σ _
    · simp only [atPerm_map, atPerm_reduceOf, map_pure]

end Recursion.Reduce

/-- info: 'Recursion.Reduce.pi1Experiment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Reduce.pi1Experiment_eq

/-- info: 'Recursion.Reduce.atPerm_pi1Suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Reduce.atPerm_pi1Suffix

end
