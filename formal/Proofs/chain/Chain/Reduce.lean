module

public import Chain.Trace
public import Chain.Couple
import Chain.ClaimHashes
import PcsUse.Frame

/-!
# The chain's game and the traced experiment at a fixed permutation

The chain's game and the traced experiment share their first part, the setups and the adversary with its calls
recorded (`pre`, `chainGame_eq`, `experimentT_eq`). With the permutation fixed (`Chain.Couple`), each last part
is a value of the first part's outcome (`gameAt`, `traceAt`). For π1's recorded reading this needs `RecordedPure`.
-/

@[expose] public section

namespace Chain

open OracleComp Spec LeanVM.Protocol.KeccakHash
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Parameters (keccakRC keccakRho keccakPi)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Security Security.Pi1 Chain.Couple
open Pi2.Sound (Reads TraceOutcome blockOk)

/-! ## The first part, shared -/

/-- The first part leaves the setups, the frame and the adversary's calls. -/
abbrev Pre : Type := Option (Recursion.Setup × Frame.Attempt × Rpm.Log)

section Parts

variable (d : Deployment) (fold : Spec.Pi2.Fold) (pcs : Security.LeanPcs.CommitmentExtractor)

/-- The first part runs the setups, then the adversary with its calls recorded. -/
def pre (a : FrameAdversary) : Rpm.Comp Pre := do
  let some s ← chainSetup d fold | return none
  let (attempt, calls) ← Frame.recorded (a s)
  return some (s, attempt, calls)

/-- The traced check after the first part. -/
def traceSuffix : Pre → Rpm.Comp TraceOutcome
  | none => pure ⟨none, default, [], none⟩
  | some (s, attempt, calls) => do
    let reads ← acceptsT (d.instanceAt fold s) attempt
    return ⟨some s, attempt, s.log ++ calls, reads⟩

/-- The chain's game after the first part. -/
def gameSuffix : Pre → Rpm.Comp Outcome
  | none => pure {}
  | some (s, attempt, calls) => do
    let inst := d.instanceAt fold s
    let log := s.log ++ calls
    let frame ← frameAccepts d inst attempt
    let some i := inputOf d attempt.data | return { frame }
    let stream := extractStream d fold s pcs attempt.data log
    let claims := stream.bind fun stream ↦ Id.run (d.claimsWith .recorded Spec.keccakPerm s.fixed i stream)
    let reduced ← match Spec.Frame.piopInput attempt.data with
      | some input => reduceFrame inst input
      | none => pure none
    let collisions := (reduced.map fun r ↦ Recursion.h40Inputs inst r (attempt.openings.map Prod.fst)
      ((claims.map Vector.toList).getD [])).getD []
    let some stream := stream | return { frame, collisions }
    let pi1 ← match pi1Attempt i stream attempt.openings with
      | some m => checked d.toProtocol .recorded Spec.Frame.keccakPermutation s.fixed m
      | none => pure false
    return ⟨frame, pi1, collisions⟩

theorem experimentT_eq (a : FrameAdversary) : experimentT d fold a = pre d fold a >>= traceSuffix d fold := by
  unfold experimentT pre
  simp only [bind_assoc]
  refine bind_congr fun s ↦ ?_
  rcases s with _ | s
  · rw [pure_bind]; rfl
  · dsimp only
    rw [bind_assoc]
    refine bind_congr fun p ↦ ?_
    obtain ⟨attempt, calls⟩ := p
    dsimp only
    rw [pure_bind]
    rfl

theorem chainGame_eq (a : FrameAdversary) :
    chainGame d fold pcs a = pre d fold a >>= gameSuffix d fold pcs := by
  unfold chainGame pre
  simp only [bind_assoc]
  refine bind_congr fun s ↦ ?_
  rcases s with _ | s
  · rw [pure_bind]; rfl
  · dsimp only
    rw [bind_assoc]
    refine bind_congr fun p ↦ ?_
    obtain ⟨attempt, calls⟩ := p
    dsimp only
    rw [pure_bind]
    rfl

end Parts

/-! ## The last parts at a fixed permutation -/

section At

variable (σ : Equiv.Perm KeccakState)

/-- π2's verifier at `σ`. -/
def reduceAt (inst : Spec.Pi2.Instance) (input : Bytes) : Option Spec.Pi2.Reduced :=
  Id.run (inst.verifyWith (idPerm σ) (input.take Spec.Pi2.claimBytesLen) (input.drop Spec.Pi2.claimBytesLen))

theorem atPerm_reduceFrame (inst : Spec.Pi2.Instance) (input : Bytes) :
    atPerm σ (reduceFrame inst input) = pure (reduceAt σ inst input) :=
  atPerm_verifyWith σ _ _ _

/-- The traced check at `σ`. -/
def acceptsAt (inst : Spec.Pi2.Instance) (a : Frame.Attempt) : Option Reads :=
  match Spec.Frame.piopInput a.data, Spec.Frame.statement a.data with
  | some input, some statement =>
    match reduceAt σ inst input with
    | none => some ⟨none, none⟩
    | some reduced =>
      if Recursion.statementOf inst reduced = statement then
        some ⟨some reduced, some (a.openings.map (verifyAt σ))⟩
      else some ⟨some reduced, none⟩
  | _, _ => none

theorem atPerm_acceptsT (inst : Spec.Pi2.Instance) (a : Frame.Attempt) :
    atPerm σ (acceptsT inst a) = pure (acceptsAt σ inst a) := by
  unfold acceptsT acceptsAt
  rcases h1 : Spec.Frame.piopInput a.data with _ | input <;>
    rcases h2 : Spec.Frame.statement a.data with _ | statement <;> simp only
  · exact atPerm_pure σ _
  · exact atPerm_pure σ _
  · exact atPerm_pure σ _
  · rw [atPerm_bind, atPerm_reduceFrame, pure_bind]
    rcases reduceAt σ inst input with _ | reduced
    · exact atPerm_pure σ _
    · simp only
      split_ifs
      · rw [atPerm_bind, atPerm_verdicts, pure_bind, atPerm_pure]
      · exact atPerm_pure σ _

/-- π2's frame check is its traced check followed by the verdict, as in `Pi2.Sound.accepts_eq`. -/
theorem frameAccepts_eq (inst : Spec.Pi2.Instance) (a : Frame.Attempt) :
    Frame.frameAccepts (fun input ↦ (·.map (Recursion.statementOf inst)) <$> reduceFrame inst input)
        Frame.concretePcsStatement a.data a.openings = verdict inst a <$> acceptsT inst a := by
  unfold Frame.frameAccepts acceptsT
  cases h1 : Spec.Frame.piopInput a.data with
  | none => simp only [map_pure, verdict]
  | some input =>
    cases h2 : Spec.Frame.statement a.data with
    | none => simp only [map_pure, verdict]
    | some statement =>
      simp only [bind_map_left, map_bind]
      refine bind_congr fun r ↦ ?_
      rcases r with _ | reduced
      · simp only [Option.map_none, map_pure, verdict]
      · simp only [Option.map_some]
        by_cases hr : Recursion.statementOf inst reduced = statement
        · simp only [hr, ↓reduceIte, Spec.Frame.blockProvesWith, Frame.concretePcsStatement, map_bind,
            map_pure, pure_bind, verdict, h1, h2, decide_true, Bool.true_and, blockOk]
        · simp only [hr, ↓reduceIte, map_pure, verdict]

/-- The chain's frame check at `σ`. -/
def frameAt (d : Deployment) (inst : Spec.Pi2.Instance) (a : Frame.Attempt) : Bool :=
  (inputOf d a.data).isSome && verdict inst a (acceptsAt σ inst a)

theorem atPerm_frameAccepts (d : Deployment) (inst : Spec.Pi2.Instance) (a : Frame.Attempt) :
    atPerm σ (frameAccepts d inst a) = pure (frameAt σ d inst a) := by
  unfold frameAccepts frameAt
  cases h : inputOf d a.data with
  | none => simp only [Option.isNone_none, ↓reduceIte, Option.isSome_none, Bool.false_and]; exact atPerm_pure σ _
  | some i =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, Bool.true_and]
    rw [frameAccepts_eq, atPerm_map, atPerm_acceptsT, map_pure]

/-- π1's check by its recorded reading at `σ`. -/
def checkedAt (m : Protocol) (root : Root) (att : Attempt) : Bool :=
  match Id.run (m.claimsWith .recorded Spec.keccakPerm root att.input att.stream) with
  | none => false
  | some claims =>
    !(att.openings.toList.map Prod.fst != claims.toList || !claims.toList.all Spec.Frame.wellFormed) &&
      (att.openings.toList.map (verifyAt σ)).all id

theorem atPerm_checked {m : Protocol} (h : RecordedPure m) (root : Root) (att : Attempt) :
    atPerm σ (checked m .recorded Spec.Frame.keccakPermutation root att) = pure (checkedAt σ m root att) := by
  unfold checked checkedAt
  rw [h, pure_bind]
  rcases Id.run (m.claimsWith .recorded Spec.keccakPerm root att.input att.stream) with _ | claims
  · exact atPerm_pure σ _
  · simp only
    split_ifs with hc
    · rw [atPerm_pure, hc]
      rfl
    · rw [atPerm_bind, atPerm_verdicts, pure_bind, atPerm_pure]
      simp only [Bool.not_eq_true] at hc
      rw [hc]
      rfl

variable (d : Deployment) (fold : Spec.Pi2.Fold) (pcs : Security.LeanPcs.CommitmentExtractor)

/-- The traced check's outcome at `σ`. -/
def traceAt : Pre → TraceOutcome
  | none => ⟨none, default, [], none⟩
  | some (s, attempt, calls) => ⟨some s, attempt, s.log ++ calls, acceptsAt σ (d.instanceAt fold s) attempt⟩

theorem atPerm_traceSuffix (x : Pre) : atPerm σ (traceSuffix d fold x) = pure (traceAt σ d fold x) := by
  rcases x with _ | ⟨s, attempt, calls⟩
  · exact atPerm_pure σ _
  · rw [traceSuffix, atPerm_bind, atPerm_acceptsT, pure_bind, atPerm_pure]
    rfl

/-- The chain's game outcome at `σ`. -/
def gameAt : Pre → Outcome
  | none => {}
  | some (s, attempt, calls) =>
    let inst := d.instanceAt fold s
    let log := s.log ++ calls
    let frame := frameAt σ d inst attempt
    match inputOf d attempt.data with
    | none => { frame }
    | some i =>
      let stream := extractStream d fold s pcs attempt.data log
      let claims := stream.bind fun stream ↦ Id.run (d.claimsWith .recorded Spec.keccakPerm s.fixed i stream)
      let reduced := match Spec.Frame.piopInput attempt.data with
        | some input => reduceAt σ inst input
        | none => none
      let collisions := (reduced.map fun r ↦ Recursion.h40Inputs inst r (attempt.openings.map Prod.fst)
        ((claims.map Vector.toList).getD [])).getD []
      match stream with
      | none => { frame, collisions }
      | some stream =>
        let pi1 := match pi1Attempt i stream attempt.openings with
          | some m => checkedAt σ d.toProtocol s.fixed m
          | none => false
        ⟨frame, pi1, collisions⟩

theorem atPerm_gameSuffix (h : RecordedPure d.toProtocol) (x : Pre) :
    atPerm σ (gameSuffix d fold pcs x) = pure (gameAt σ d fold pcs x) := by
  rcases x with _ | ⟨s, attempt, calls⟩
  · exact atPerm_pure σ _
  rcases hi : inputOf d attempt.data with _ | i
  · simp only [gameSuffix, gameAt, hi, atPerm_bind, atPerm_frameAccepts, pure_bind, atPerm_pure]
  rcases he : extractStream d fold s pcs attempt.data (s.log ++ calls) with _ | stream
  · rcases hp : Spec.Frame.piopInput attempt.data with _ | input <;>
      simp only [gameSuffix, gameAt, hi, he, hp, atPerm_bind, atPerm_frameAccepts, atPerm_reduceFrame, pure_bind,
        atPerm_pure]
  · rcases hm : pi1Attempt i stream attempt.openings with _ | m <;>
      rcases hp : Spec.Frame.piopInput attempt.data with _ | input <;>
      simp only [gameSuffix, gameAt, hi, he, hp, hm, atPerm_bind, atPerm_frameAccepts, atPerm_reduceFrame,
        atPerm_checked σ h, pure_bind, atPerm_pure]

end At

end Chain

end
